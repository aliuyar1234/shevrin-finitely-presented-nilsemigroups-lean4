import Interface
import Square.Core

namespace SQ

variable {A S : Type}

namespace Presentation

abbrev W (A : Type) := List (Option A)
abbrev Entry (A : Type) := W A × W A

inductive Eqn (T : Rules A) : Entry A → Prop where
  | absorbL (a) : Eqn T ([none,a],[none])
  | absorbR (a) : Eqn T ([a,none],[none])
  | ban {a b} : T.stop a b → Eqn T ([some a,some b],[none])
  | swap {a b c d} : T.step a b c d → Eqn T ([some a,some b],[some c,some d])

theorem listing {T : Rules A} (fa : Full A) :
    ∃ r : List (Entry A), ∀ e, e ∈ r ↔ Eqn T e := by
  classical
  have f : Full {e // Eqn T e} := by
    obtain ⟨xs,hx⟩ := fa.opt
    obtain ⟨ps,hp⟩ := (fa.prod fa).sub (P := fun p => T.stop p.1 p.2)
    obtain ⟨qs,hq⟩ := ((fa.prod fa).prod (fa.prod fa)).sub
        (P := fun p => T.step p.1.1 p.1.2 p.2.1 p.2.2)
    refine ⟨(xs.map fun a => ⟨_,.absorbL a⟩) ++ (xs.map fun a => ⟨_,.absorbR a⟩) ++
      (ps.map fun p => ⟨_,.ban p.2⟩) ++ (qs.map fun q => ⟨_,.swap q.2⟩), ?_⟩
    rintro ⟨e,he⟩
    cases he with
    | absorbL a =>
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map.mpr ⟨a,hx a,rfl⟩)))
    | absorbR a =>
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨a,hx a,rfl⟩)))
    | @ban a b h =>
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨⟨(a,b),h⟩,hp _,rfl⟩))
    | @swap a b c d h =>
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨⟨((a,b),(c,d)),h⟩,hq _,rfl⟩)
  obtain ⟨es,he⟩ := f
  refine ⟨es.map Subtype.val, fun e => ?_⟩
  constructor
  · intro hm
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hm
    exact u.2
  · intro h
    exact List.mem_map.mpr ⟨⟨e,h⟩,he _,rfl⟩

structure Cong (T : Rules A) (r : Rel (W A)) : Prop extends Equivalence r where
  ctx : ∀ {u v} p s, r u v → r (p ++ u ++ s) (p ++ v ++ s)
  law : ∀ {e}, Eqn T e → r e.1 e.2

variable {T : Rules A} {r : Rel (W A)}

theorem Cong.zero (h : Cong T r) (u v : W A) : r (u ++ [none] ++ v) [none] := by
  have hz (w : W A) : r (none :: w) [none] := by
    induction w with
    | nil => exact h.refl _
    | cons a w ih => exact h.trans (h.ctx [] w (h.law (.absorbL a))) ih
  induction u with
  | nil => exact hz v
  | cons a u ih =>
    exact h.trans (elimAppend (h.ctx [a] [] ih)) (h.law (.absorbR a))
where
  elimAppend {x y : W A} (hxy : r (x ++ []) (y ++ [])) : r x y := by simpa using hxy

def act (r : Rel (W A)) (u : W A) : Rel (W A) :=
  fun x y => r (x ++ u) y ∧ ¬ r y [none]

theorem Cong.act_eq (h : Cong T r) {u v} (hu : r u v) : act r u = act r v := by
  have hx (x : W A) : r (x ++ u) (x ++ v) := by simpa using h.ctx x [] hu
  apply rel_ext
  intro x y
  exact ⟨fun ⟨a,b⟩ => ⟨h.trans (h.symm (hx x)) a,b⟩,
    fun ⟨a,b⟩ => ⟨h.trans (hx x) a,b⟩⟩

theorem Cong.act_zero (h : Cong T r) : act r [none] = bot := by
  apply rel_ext
  intro x y
  have hz : r (x ++ [none]) [none] := by simpa using h.zero x []
  exact iff_of_false (fun ⟨a,b⟩ => b (h.trans (h.symm a) hz)) id

theorem Cong.act_app (h : Cong T r) (u v) :
    act r (u ++ v) = act r u ⋄ act r v := by
  apply rel_ext
  intro x y
  constructor
  · rintro ⟨hy,hz⟩
    rw [← List.append_assoc] at hy
    refine ⟨x ++ u, ⟨h.refl _, ?_⟩,hy,hz⟩
    intro he
    exact hz (h.trans (h.symm hy) (h.trans (h.ctx [] v he) (h.zero [] v)))
  · rintro ⟨m,⟨ha,_⟩,hb,hz⟩
    unfold act
    rw [← List.append_assoc]
    exact ⟨h.trans (h.ctx [] v ha) hb,hz⟩

theorem Cong.model (h : Cong T r) : Model T (fun a => act r [some a]) where
  stop := by
    intro a b hb
    rw [← h.act_app]
    exact (h.act_eq (h.law (.ban hb))).trans h.act_zero
  step := by
    intro a b c d hs
    rw [← h.act_app, ← h.act_app]
    exact h.act_eq (h.law (.swap hs))

theorem Cong.run_act (h : Cong T r) (w : List A) (hw : w ≠ []) :
    run (fun a => act r [some a]) w = act r (w.map some) := by
  induction w with
  | nil => exact False.elim (hw rfl)
  | cons a u ih =>
    cases u with
    | nil => simp
    | cons b v =>
      rw [run_cons, ih (by simp), ← h.act_app]
      rfl

theorem Cong.square (h : Cong T r) (dead : ∀ u : List A, u ≠ [] → ¬ Live T (u ++ u))
    (w : W A) (hw : w ≠ []) : r (w ++ w) [none] := by
  by_cases hn : none ∈ w
  · obtain ⟨u,v,he⟩ := List.append_of_mem hn
    rw [he]
    simpa using h.zero u (v ++ (u ++ none :: v))
  have liftSome (v : W A) (h' : none ∉ v) : ∃ t : List A, v = t.map some := by
    induction v with
    | nil => exact ⟨[],rfl⟩
    | cons a v ih =>
      cases a with
      | none => exact False.elim (h' List.mem_cons_self)
      | some a =>
        obtain ⟨t,rfl⟩ := ih (fun h => h' (List.mem_cons_of_mem _ h))
        exact ⟨a :: t,rfl⟩
  obtain ⟨u,rfl⟩ := liftSome w hn
  have hu : u ≠ [] := fun he => hw (by simp [he])
  apply Classical.byContradiction
  intro hne
  apply dead u hu
  refine ⟨W A, _, h.model, ?_⟩
  rw [h.run_act _ (by simp [hu]),List.map_append]
  exact nonzero_iff.mpr ⟨[],_,h.refl _,hne⟩

def ext (f : A → Rel S) : Option A → Rel S
  | none => bot
  | some a => f a

def distinguish (f : A → Rel S) (u v : W A) : Prop :=
  run (ext f) u = run (ext f) v ∧ (run (ext f) u ≠ bot → u.length = v.length)

theorem distinguish_cong {f : A → Rel S} (h : Model T f) :
    Cong T (distinguish f) where
  refl := fun _ => ⟨rfl,fun _ => rfl⟩
  symm := by
    rintro a b ⟨he,hc⟩
    exact ⟨he.symm,fun hn => (hc (fun e => hn (he.symm.trans e))).symm⟩
  trans := by
    rintro a b c ⟨he,hb⟩ ⟨hf,hc⟩
    exact ⟨he.trans hf,fun hn => (hb hn).trans (hc (fun e => hn (he.trans e)))⟩
  ctx := by
    rintro u v p s ⟨he,ha⟩
    refine ⟨by simp [he], fun hn => ?_⟩
    simp [ha (run_factor hn)]
  law := by
    intro e he
    cases he with
    | absorbL a => simp [distinguish, ext]
    | absorbR a => simp [distinguish, ext]
    | ban h' => simp [distinguish, ext,h.stop h']
    | swap h' => simp [distinguish, ext,h.step h']

theorem conclude (fa : Full A)
    (dead : ∀ u : List A, u ≠ [] → ¬ Live T (u ++ u))
    (w : Nat → List A) (hn : ∀ i, w i ≠ []) (hl : ∀ i, Live T (w i))
    (hi : ∀ i j, (w i).length = (w j).length → i = j) : Statement := by
  obtain ⟨letters,hletters⟩ := fa.opt
  obtain ⟨R,hR⟩ := listing (T := T) fa
  refine ⟨Option A,letters,none,R,hletters,?_,?_,?_,?_⟩
  · intro e he
    cases (hR e).mp he <;> simp
  · intro a
    exact ⟨fun _ h => h.2.2 _ ((hR _).mpr (.absorbL a)),
      fun _ h => h.2.2 _ ((hR _).mpr (.absorbR a))⟩
  · intro u hu r hr
    have hc : Cong T r :=
      ⟨hr.1,fun p s h => hr.2.1 _ _ p s h,fun he => hr.2.2 _ ((hR _).mpr he)⟩
    exact hc.square dead u hu
  · refine ⟨fun i => (w i).map some,fun i => by simp [hn i],?_⟩
    intro i j hij
    obtain ⟨S,f,m,hf⟩ := hl i
    have g := distinguish_cong m
    have he := hij _ ⟨g.toEquivalence,fun _ _ p s h => g.ctx p s h,
      fun e h => g.law ((hR e).mp h)⟩
    apply hi
    have hne : run (ext f) ((w i).map some) ≠ bot := by rw [run_map]; exact hf
    simpa using he.2 hne

end Presentation
end SQ
