import Square.Proposal

namespace SQ

variable {S : Type} {M : Machine} {f : Letter → Rel S}
variable {a b c d : Letter}

theorem snocInd {A : Type} {motive : List A → Prop} (xs : List A)
    (nil : motive []) (append_singleton : ∀ u t, motive u → motive (u ++ [t])) : motive xs := by
  have H (v : List A) : motive v.reverse := by
    induction v with
    | nil => exact nil
    | cons a t ih => rw [List.reverse_cons]; exact append_singleton _ _ ih
  simpa using H xs.reverse

theorem unsnoc {A : Type} {w : List A} (hw : w ≠ []) : ∃ v a, w = v ++ [a] := by
  induction w using snocInd with
  | nil => contradiction
  | append_singleton v a _ => exact ⟨v,a,rfl⟩

theorem Model.oneR (m : Model M.rules f) (h : M.one a b)
    (w : List Letter) (hw : w ≠ []) : f a ⋄ run f w = f b ⋄ run f w := by
  cases w with
  | nil => contradiction
  | cons c v =>
    have H := m.step (show M.rules.step a c b c from .inl ⟨h,rfl⟩)
    rw [run_cons, ← assoc, H, assoc]

theorem Model.oneL (m : Model M.rules f) (h : M.one a b)
    (w : List Letter) (hw : w ≠ []) : run f w ⋄ f a = run f w ⋄ f b := by
  obtain ⟨v,c,rfl⟩ := unsnoc hw
  have H := m.step (show M.rules.step c a c b from .inr (.inl ⟨h,rfl⟩))
  simp [H]

theorem Model.banR (m : Model M.rules f) (h : M.hazard a)
    (w : List Letter) (hw : w ≠ []) : f a ⋄ run f w = bot := by
  cases w with
  | nil => contradiction
  | cons c v =>
    have H := m.stop (show M.rules.stop a c from .inr (.inr (.inr (.inl h))))
    rw [run_cons, ← assoc,H,bot_seq]

theorem Model.banL (m : Model M.rules f) (h : M.hazard a)
    (w : List Letter) (hw : w ≠ []) : run f w ⋄ f a = bot := by
  obtain ⟨v,c,rfl⟩ := unsnoc hw
  have H := m.stop (show M.rules.stop c a from .inr (.inr (.inr (.inr h))))
  simp [H]

theorem Model.pair (m : Model M.rules f) (h : M.two a b c d) :
    f a ⋄ f b = f c ⋄ f d := m.step (.inr (.inr h))

theorem kind_lt (b : Nat) : kind b < 2 := by unfold kind; split <;> decide

theorem Data.side_lt {t : Data} (h : t.ok M) (b : Nat) : t.side b < M.cap := by
  unfold side
  split
  · exact h.2.1
  · exact h.1

def fit (M : Machine) (ds : List Data) := ∀ t ∈ ds, t.ok M

@[simp] theorem fit_app (u v : List Data) : fit M (u ++ v) ↔ fit M u ∧ fit M v :=
  by simp [fit,or_imp,forall_and]

@[simp] theorem fit_cons (d : Data) (u : List Data) : fit M (d :: u) ↔ d.ok M ∧ fit M u :=
  by simp [fit]

@[simp] theorem fit_nil : fit M [] := by simp [fit]

namespace Machine
variable (M)

def wing (L : Nat → Data → Letter) : Nat → List Data → List Letter
  | _, [] => []
  | j, d :: ds => L j d :: wing L (j+1) ds

@[simp] theorem wing_len (L : Nat → Data → Letter) (i : Nat) (ds : List Data) :
    (wing L i ds).length = ds.length := by
  induction ds generalizing i <;> simp [wing, *]

theorem wing_app (L : Nat → Data → Letter) (j : Nat) (u v : List Data) :
    wing L j (u ++ v) = wing L j u ++ wing L (j+u.length) v := by
  induction u generalizing j with
  | nil => simp [wing]
  | cons a t ih =>
    rw [List.cons_append,wing,wing,ih,List.cons_append,List.length_cons]
    rw [show j+1+t.length = j+(t.length+1) by omega]

def lhs (h : Nat) (u : List Data) := wing (M.left h) 0 u
def rhs (h j : Nat) (u : List Data) := wing (M.right h) (j+1) u

@[simp] theorem lhs_len (h : Nat) (u : List Data) : (M.lhs h u).length = u.length := wing_len _ _ _
@[simp] theorem rhs_len (h j : Nat) (u : List Data) : (M.rhs h j u).length = u.length := wing_len _ _ _

theorem lhs_snoc (h : Nat) (u : List Data) (d : Data) :
    M.lhs h (u ++ [d]) = M.lhs h u ++ [M.left h u.length d] := by
  simp [lhs,wing_app,wing]

theorem rhs_cons (h j : Nat) (d : Data) (v : List Data) :
    M.rhs h j (d :: v) = M.right h (j+1) d :: M.rhs h (j+1) v := rfl

theorem lhs_ne (h : Nat) {ds : List Data} (hl : ds.length = M.last) :
    M.lhs h ds ≠ [] := by
  apply List.ne_nil_of_length_pos
  rw [lhs_len,hl]; exact M.last_pos

theorem rhs_ne (h : Nat) {ds : List Data} (hl : ds.length = M.last) :
    M.rhs h 0 ds ≠ [] := by
  apply List.ne_nil_of_length_pos
  rw [rhs_len,hl]; exact M.last_pos

variable {M} {h j b q e : Nat} {t : Data} {r : Reg}

theorem launch (hh : h < M.n) (hb : b < 3) : M.one (idle h 0 0) (M.cursor h 0 b) :=
  ⟨M.good_idle.mpr ⟨hh,M.pos,M.cap_pos⟩,M.good_a.mpr ⟨hh,Nat.zero_le _,hb⟩,
    .inr (.inl ⟨rfl,rfl⟩)⟩

theorem second_lt (hh : h < M.n) (j : Nat) : M.second h j < M.n := by
  unfold second
  split
  · exact hh
  · exact M.inc_lt _

theorem acquire (hh : h < M.n) (hb : b < 3) (hj : j < M.last) (hd : t.ok M) :
    M.two (M.cursor h j b) (M.atCell h (j+1) (t.side b))
      (M.left h j t) (M.cursor h (j+1) b) := by
  refine ⟨M.good_a.mpr ⟨hh,by omega,hb⟩,
    M.good_idle.mpr ⟨second_lt hh _,Nat.mod_lt _ M.pos,Data.side_lt hd _⟩,
    M.good_l.mpr ⟨hh,hj,hd⟩,M.good_a.mpr ⟨hh,hj,hb⟩, .inl ⟨rfl,hj,?_,rfl,?_⟩⟩
  · simp only [atCell,cursor,left,M.next_eq hj]
  · simp only [cursor,M.next_eq hj]

theorem slide (hh : h < M.n) (hb : b < 3) (hj : j < M.last) (hd : t.ok M)
    (hq : q < M.n) (he : e < 2) (hr : M.bounded r) :
    M.two (M.left h j t) (M.head h (j+1) b q e r)
      (M.head h j b q e (M.update q j t r)) (M.right h (j+1) t) := by
  refine ⟨M.good_l.mpr ⟨hh,hj,hd⟩,M.good_f.mpr ⟨hh,hj,hb,hq,he,hr⟩,
    M.good_f.mpr ⟨hh,by omega,hb,hq,he,M.update_ok hd hr⟩,
    M.good_r.mpr ⟨hh,by omega,hj,hd⟩,.inr ⟨rfl,?_,rfl,?_⟩⟩
  · simp only [left,head,M.next_eq hj]
  · simp only [left,M.next_eq hj]

theorem acquire_all (m : Model M.rules f) (hh : h < M.n) (hb : b < 3)
    {u : List Data} (hu : fit M u) (hl : u.length ≤ M.last) (hp : u ≠ []) :
    run f (M.lhs h u) ⋄ f (M.cursor h u.length b) = run f (M.clean h b u) := by
  induction u using snocInd with
  | nil => contradiction
  | append_singleton u t ih =>
    simp only [fit_app,fit_cons,fit_nil,and_true] at hu
    simp only [List.length_append,List.length_cons,List.length_nil] at hl ⊢
    rw [M.lhs_snoc,run_app,run_cons,run_nil,seq_eq,assoc,
      ← m.pair (acquire hh hb hl hu.2),← assoc,clean_snoc,run_app,run_cons,run_nil,seq_eq]
    by_cases hz : u = []
    · subst u
      rw [clean_nil,run_cons,run_nil,seq_eq]
      change (Eq ⋄ f (M.cursor h 0 b)) ⋄ f _ = _
      rw [eq_seq]
      exact (m.step (show M.rules.step _ _ _ _ from Or.inl ⟨launch hh hb,rfl⟩)).symm
    · rw [ih hu.1 (by omega) hz]

end Machine
end SQ
