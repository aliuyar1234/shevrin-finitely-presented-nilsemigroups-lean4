import Index.NoCycle

namespace SQ.Clock
variable {B S U : Type} {T : Rules B}

abbrev ProductLetter (B : Type) := Letter × B

def together (T : Rules B) : Table (ProductLetter B) where
  forbid a := system.forbid a.1
  equal a b := system.equal a.1 b.1 ∧ a.2 = b.2
  pair := {
    stop := fun a b => system.pair.stop a.1 b.1 ∨
      marker a.1 = false ∧ marker b.1 = false ∧ T.stop a.2 b.2
    step := fun a b c d =>
      (system.pair.step a.1 b.1 c.1 d.1 ∧ a.2 = c.2 ∧ b.2 = d.2) ∨
      (marker a.1 = false ∧ marker b.1 = false ∧ T.step a.2 b.2 c.2 d.2 ∧ a.1 = c.1 ∧ b.1 = d.1) }

def controls (f : ProductLetter B → Rel S) (d : Letter) : Rel S := fun p q => ∃ a, f (d,a) p q

def cells (f : ProductLetter B → Rel S) (a : B) : Rel S :=
  fun p q => ∃ d, marker d = false ∧ f (d,a) p q

variable {f : ProductLetter B → Rel S}

theorem control_pair (d e : Letter) (p q : S) :
    (controls f d ⋄ controls f e) p q ↔ ∃ a b, (f (d,a) ⋄ f (e,b)) p q := by
  constructor
  · rintro ⟨z,⟨a,ha⟩,b,hb⟩; exact ⟨a,b,z,ha,hb⟩
  · rintro ⟨a,b,z,ha,hb⟩; exact ⟨z,⟨a,ha⟩,b,hb⟩

theorem control_model (h : Valid (together T) f) : Valid system (controls f) where
  forbid := by
    intro d hd
    apply rel_ext; intro p q
    refine iff_of_false ?_ id
    rintro ⟨a,ha⟩
    rw [h.forbid (a := (d,a)) hd] at ha
    exact ha
  equal := by
    intro d e hd
    apply rel_ext; intro p q
    exact exists_congr fun a => by rw [h.equal (a := (d,a)) (b := (e,a)) ⟨hd,rfl⟩]
  stop := by
    intro d e hd
    apply rel_ext; intro p q
    rw [control_pair]
    refine iff_of_false ?_ id
    rintro ⟨a,b,ha⟩
    rw [h.stop (a := (d,a)) (b := (e,b)) (.inl hd)] at ha
    exact ha
  step := by
    intro d e d' e' hd
    apply rel_ext; intro p q
    rw [control_pair,control_pair]
    exact exists_congr fun a => exists_congr fun b => by
      rw [h.step (a := (d,a)) (b := (e,b)) (c := (d',a)) (d := (e',b)) (.inl ⟨hd,rfl,rfl⟩)]

theorem cell_pair (a b : B) (p q : S) :
    (cells f a ⋄ cells f b) p q ↔ ∃ d e, marker d = false ∧ marker e = false ∧
      (f (d,a) ⋄ f (e,b)) p q := by
  constructor
  · rintro ⟨z,⟨d,hd,ha⟩,e,he,hb⟩; exact ⟨d,e,hd,he,z,ha,hb⟩
  · rintro ⟨d,e,hd,he,z,ha,hb⟩; exact ⟨z,⟨d,hd,ha⟩,e,he,hb⟩

theorem cell_model (h : Valid (together T) f) : Model T (cells f) where
  stop := by
    intro a b hab
    apply rel_ext; intro p q
    rw [cell_pair]
    refine iff_of_false ?_ id
    rintro ⟨d,e,hd,he,hp⟩
    rw [h.stop (a := (d,a)) (b := (e,b)) (.inr ⟨hd,he,hab⟩)] at hp
    exact hp
  step := by
    intro a b c k hab
    apply rel_ext; intro p q
    rw [cell_pair,cell_pair]
    refine exists_congr fun d => exists_congr fun e => ?_
    by_cases hd : marker d = false
    · by_cases he : marker e = false
      · rw [h.step (a := (d,a)) (b := (e,b)) (c := (d,c)) (d := (e,k)) (.inr ⟨hd,he,hab,rfl,rfl⟩)]
      · simp [he]
    · simp [hd]

theorem proj_controls {w : List (ProductLetter B)} {p q : S} (h : run f w p q) :
    run (controls f) (w.map Prod.fst) p q := by
  induction w generalizing p with
  | nil => exact h
  | cons a w ih =>
    obtain ⟨z,hz,hv⟩ := h
    exact ⟨z,⟨a.2,hz⟩,ih hv⟩

theorem proj_cells {w : List (ProductLetter B)} {p q : S} (h : run f w p q)
    (hm : ¬ HasMark marker (w.map Prod.fst)) : run (cells f) (w.map Prod.snd) p q := by
  induction w generalizing p with
  | nil => exact h
  | cons a w ih =>
    obtain ⟨z,hz,hv⟩ := h
    have ha : marker a.1 = false := Bool.eq_false_iff.mpr (fun he => hm ⟨_,List.mem_cons_self,he⟩)
    exact ⟨z,⟨_,ha,hz⟩,ih hv (fun ⟨d,hd,he⟩ => hm ⟨d,List.mem_cons_of_mem _ hd,he⟩)⟩

theorem nil (ns : ∀ u : List B, u ≠ [] → ¬ Live T (u ++ u))
    (w : List (ProductLetter B)) (hw : w ≠ []) : ¬ Repeats (together T) w := by
  intro hp
  by_cases hm : HasMark marker (w.map Prod.fst)
  · apply no_cycle _ hm
    intro n hn
    obtain ⟨S,f,h,hf⟩ := hp n hn
    obtain ⟨p,q,hpq⟩ := nonzero_iff.mp hf
    rw [← copies_map]
    exact ⟨_,_,control_model h,nonzero_iff.mpr ⟨_,_,proj_controls hpq⟩⟩
  · obtain ⟨S,f,h,hf⟩ := hp.twice
    obtain ⟨p,q,hpq⟩ := nonzero_iff.mp hf
    have nm : ¬ HasMark marker ((w ++ w).map Prod.fst) := by
      simpa [HasMark] using hm
    have hc := proj_cells hpq nm
    rw [List.map_append] at hc
    exact ns (w.map Prod.snd) (by simpa using hw)
      ⟨_,_,cell_model h,nonzero_iff.mpr ⟨_,_,hc⟩⟩

def tensor (r : Rel S) (s : Rel U) : Rel (S × U) := fun p q => r p.1 q.1 ∧ s p.2 q.2
def reset (m : Bool) (r : Rel S) : Rel S := if m then (fun _ _ => True) else r
def joined (g : B → Rel U) (x : ProductLetter B) : Rel (Frame × U) :=
  tensor (step x.1) (reset (marker x.1) (g x.2))

@[simp] theorem tensorL (s : Rel U) : tensor (bot : Rel S) s = bot := by
  apply rel_ext; simp [tensor,bot]

@[simp] theorem tensorR (r : Rel S) : tensor r (bot : Rel U) = bot := by
  apply rel_ext; simp [tensor,bot]

theorem tensor_pair (r r' : Rel S) (s s' : Rel U) :
    tensor r s ⋄ tensor r' s' = tensor (r ⋄ r') (s ⋄ s') := by
  apply rel_ext; intro p q
  constructor
  · rintro ⟨z,⟨h1,h2⟩,h3,h4⟩
    exact ⟨⟨_,h1,h3⟩,_,h2,h4⟩
  · rintro ⟨⟨a,h1,h3⟩,b,h2,h4⟩
    exact ⟨(a,b),⟨h1,h2⟩,h3,h4⟩

theorem joined_model {g : B → Rel U} (h : Model T g) : Valid (together T) (joined g) where
  forbid := by
    intro a ha
    unfold joined
    rw [model.forbid ha,tensorL]
  equal := by
    intro a b hab
    obtain ⟨he,h3⟩ := hab
    have h1 := model.equal he
    have h2 := single_marks he
    unfold joined
    rw [h1,h2,h3]
  stop := by
    intro a b hab
    unfold joined
    rw [tensor_pair]
    rcases hab with he | ⟨ha,hb,hh⟩
    · rw [model.stop he,tensorL]
    · simp [reset,ha,hb,h.stop hh]
  step := by
    intro a b c d hab
    unfold joined
    rw [tensor_pair,tensor_pair]
    rcases hab with ⟨he,h3,h4⟩ | ⟨ha,hb,hh,h1,h2⟩
    · obtain ⟨h1,h2⟩ := double_marks he
      rw [model.step he,h1,h2,h3,h4]
    · simp only [← h1,← h2,ha,hb]
      exact congrArg (tensor _) (h.step hh)

def bodyWord (w : List B) : List (ProductLetter B) :=
  w.map fun b => (.plain .b,b)

def counter (z : B) (w : List B) : List (ProductLetter B) :=
  (.plain (.op .z),z) :: (bodyWord w ++ [(.plain .endG,z)])

theorem control_counter (z : B) (w : List B) (t : Nat) (hl : w.length = t+1) :
    (counter z w).map Prod.fst = (Row.z t).code.map Letter.plain := by
  simp [counter,bodyWord,Row.code,Row.body,Row.tag,rep,Function.comp_def,List.map_const',hl]

abbrev bottom (g : B → Rel U) (a : ProductLetter B) := reset (marker a.1) (g a.2)

theorem bottom_body (g : B → Rel U) (w : List B) :
    run (bottom g) (bodyWord w) = run g w := by
  rw [bodyWord,run_map]
  rfl

theorem reset_loop {g : B → Rel U} {p q : U} {w : List B} (h : run g w p q)
    (z : B) (k : Nat) : run (bottom g) (copies (counter z w) k) p p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copies_succ,run_app,counter,run_cons,run_app,bottom_body,run_cons,run_nil,seq_eq]
    exact ⟨p,⟨p,trivial,q,h,trivial⟩,ih⟩

theorem product_path {g : B → Rel U} {w : List (ProductLetter B)} {p q : Frame} {x y : U}
    (h : run step (w.map Prod.fst) p q) (hb : run (bottom g) w x y) :
    run (joined g) w (p,x) (q,y) := by
  induction w generalizing p x with
  | nil => cases h; cases hb; rfl
  | cons a w ih =>
    obtain ⟨z,hz,hv⟩ := h
    obtain ⟨s,hs,hu⟩ := hb
    exact ⟨(z,s),⟨hz,hs⟩,ih hv hu⟩

theorem high_power (k : Nat) (hk : 0 < k) {w : List B} (hl : k ≤ w.length) (h : Live T w) :
    ∃ v, v ≠ [] ∧ Alive (together T) (copies v k) := by
  obtain ⟨U,g,m,hg⟩ := h
  obtain ⟨p,q,hpq⟩ := nonzero_iff.mp hg
  have hw : w ≠ [] := by intro he; simp [he] at hl; omega
  let z := w.head hw
  let t := w.length-1
  have ht : w.length = t+1 := by unfold t; omega
  have hh : run step ((copies (counter z w) k).map Prod.fst)
      (Frame.ready (.outer (.free 0))) (Frame.ready (.outer (.free (0+k)))) := by
    rw [copies_map,control_counter z w t ht]
    exact ticks t k 0 (by omega)
  exact ⟨counter z w,by simp [counter],_,_,joined_model m,
    nonzero_iff.mpr ⟨_,_,product_path hh (reset_loop hpq z k)⟩⟩

end SQ.Clock
