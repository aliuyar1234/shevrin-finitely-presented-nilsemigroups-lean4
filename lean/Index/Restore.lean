import Index.Compile
import Index.Order

namespace SQ.Clock
open Letter
variable {S : Type} {f : Letter → Rel S}

def Route (i : Option Node) : List Letter → Option Node → Prop
  | [],j => i = j
  | d::w,j => i = start d ∧ Route (stop d) w j

theorem Route.append {i j : Option Node} {u v : List Letter} :
    Route i (u ++ v) j ↔ ∃ k, Route i u k ∧ Route k v j := by
  induction u generalizing i with
  | nil => simp [Route]
  | cons d u ih =>
    simp only [List.cons_append,Route,ih]
    constructor
    · rintro ⟨he,k,h1,h2⟩; exact ⟨k,⟨he,h1⟩,h2⟩
    · rintro ⟨k,⟨he,h1⟩,h2⟩; exact ⟨he,k,h1,h2⟩

theorem route_tail (h : Valid system f) (d : Letter) (w : List Letter) (e : Letter)
    (hn : run f (d::(w ++ [e])) ≠ bot) : Route (stop d) w (start e) := by
  induction w generalizing d with
  | nil =>
    simp only [List.nil_append,run_cons,run_nil,seq_eq] at hn
    exact connect h hn
  | cons g w ih =>
    exact ⟨connect h (Laws.firstPair hn),ih _ (Laws.rightPart hn)⟩

theorem closed {w : List Letter} (hp : Repeats system w) (hne : w ≠ []) :
    ∃ i, Route i w i := by
  obtain ⟨S,f,h,hn⟩ := hp.twice
  cases w with
  | nil => contradiction
  | cons d w =>
    have hk : run f ((d::w) ++ [d]) ≠ bot := run_left (v := w)
      (by rw [List.append_assoc,List.singleton_append]; exact hn)
    exact ⟨start d,rfl,route_tail h d w d hk⟩

def credit : Option Node → Nat
  | none => 25
  | some i => i.pat.length

theorem decrease (d : Letter) (hd : stop d ≠ none) :
    credit (stop d) ≤ credit (start d) ∧ (marker d = true → credit (stop d) < credit (start d)) := by
  cases d with
  | plain | head => exact False.elim (hd rfl)
  | lock e =>
    cases hk : e.val.src with
    | none =>
      have hh := e.val.tgt.property.1
      simp only [stop,start,credit,hk,marker]
      exact ⟨Nat.le_trans hh (by decide),fun _ => Nat.lt_succ_of_le hh⟩
    | some i =>
      simp only [stop,start,credit,hk,marker]
      exact e.property.sound.drop i hk

def HasMark {A : Type} (m : A → Bool) (w : List A) : Prop := ∃ x ∈ w, m x = true

theorem lockDrop {i j : Option Node} {w : List Letter} (h : Route i w j)
    (hl : ∀ d ∈ w, stop d ≠ none) :
    credit j ≤ credit i ∧ (HasMark marker w → credit j < credit i) := by
  induction w generalizing i with
  | nil =>
    cases h
    exact ⟨Nat.le_refl _,by simp [HasMark]⟩
  | cons d w ih =>
    obtain ⟨rfl,hh⟩ := h
    obtain ⟨h1,h2⟩ := decrease d (hl d List.mem_cons_self)
    obtain ⟨h3,h4⟩ := ih hh (fun e he => hl e (List.mem_cons_of_mem _ he))
    refine ⟨Nat.le_trans h3 h1,?_⟩
    rintro ⟨e,he,hm⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact Nat.lt_of_le_of_lt h3 (h2 hm)
    · exact Nat.lt_of_lt_of_le (h4 ⟨e,he,hm⟩) h1

theorem marked_rotate {A : Type} {m : A → Bool} {v u : List A} (h : HasMark m (u ++ v)) :
    HasMark m (v ++ u) := by
  obtain ⟨a,ha,hm⟩ := h
  exact ⟨a,List.mem_append.mpr (List.mem_append.mp ha).symm,hm⟩

theorem boundary {w : List Letter} (hp : Repeats system w) (hm : HasMark marker w) :
    ∃ v, Repeats system v ∧ HasMark marker v ∧ Route none v none := by
  obtain ⟨i,hi⟩ := closed hp (by intro h; simp [h,HasMark] at hm)
  have ex : ∃ d ∈ w, stop d = none := by
    apply Classical.byContradiction; intro h
    exact Nat.lt_irrefl _ ((lockDrop hi (fun d hd he => h ⟨d,hd,he⟩)).2 hm)
  obtain ⟨d,hd,he⟩ := ex
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hd
  rw [← List.singleton_append,← List.append_assoc] at hi hp hm
  obtain ⟨k,hu,hv⟩ := Route.append.mp hi
  obtain ⟨t,_,ht⟩ := Route.append.mp hu
  have hk : stop d = k := ht.2
  rw [← hk,he] at hv hu
  exact ⟨_,hp.rotate,marked_rotate hm,Route.append.mpr ⟨_,hv,hu⟩⟩

def Recovered (f : Letter → Rel S) (i : Option Node) (b : Bool) (p q : Rel S) : Prop :=
  (i = none → p = q) ∧ ∀ e : Edge, i = some e.val.tgt → f (lock e) ⋄ p = f (head e b) ⋄ q

theorem recover_head (h : Valid system f) (e : Edge) (b : Bool) (p : Rel S) :
    Recovered f e.val.src b (f (head e b) ⋄ p) (raw f (e.pick b) ⋄ p) := by
  constructor
  · intro he; rw [← begin_head h e b he]
  · intro d hd
    unfold raw
    rw [← assoc,← advance h d e b hd,assoc]

theorem restore {i : Option Node} {w : List Letter} (hr : Route i w none) :
    ∃ b u, w.map marker = u.map mark ∧
      ∀ (S : Type) (f : Letter → Rel S), Valid system f →
        Recovered f i b (run f w) (run (raw f) u) := by
  induction w generalizing i with
  | nil =>
    cases hr
    exact ⟨false,[],rfl,fun _ _ _ => ⟨fun _ => rfl,fun e he => by cases he⟩⟩
  | cons d w ih =>
    obtain ⟨rfl,hh⟩ := hr
    obtain ⟨b,u,hm,hu⟩ := ih hh
    cases d with
    | plain d =>
      refine ⟨false,d::u,by simp [hm,marker],fun S f h => ⟨?_,?_⟩⟩
      · intro _
        rw [run_cons,(hu S f h).1 rfl]; rfl
      · intro e he; cases he
    | head e t =>
      refine ⟨t,e.pick t::u,by simp [hm,marker,Edge.marked],fun S f h => ?_⟩
      rw [run_cons,(hu S f h).1 rfl]
      exact recover_head h e t _
    | lock e =>
      refine ⟨b,e.pick b::u,by simp [hm,marker,Edge.marked],fun S f h => ?_⟩
      rw [run_cons,(hu S f h).2 e rfl]
      exact recover_head h e b _

theorem raw_repeat {w : List Letter} (hp : Repeats system w) (hm : HasMark marker w) :
    ∃ u, Repeats system (u.map plain) ∧ HasMark mark u := by
  obtain ⟨v,hv,mv,r⟩ := boundary hp hm
  obtain ⟨b,u,eq,h⟩ := restore r
  refine ⟨u,hv.replace ?_,?_⟩
  · intro S f hf
    rw [run_map]
    exact (h S f hf).1 rfl
  · obtain ⟨d,hd,ht⟩ := mv
    have mem : true ∈ u.map mark := eq ▸ List.mem_map.mpr ⟨d,hd,ht⟩
    exact List.mem_map.mp mem

end SQ.Clock
