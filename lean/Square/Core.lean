import Std

namespace SQ

variable {A B S : Type}

abbrev Rel (S : Type) := S → S → Prop

def seqR (f g : Rel S) : Rel S := fun x z => ∃ y, f x y ∧ g y z
infixr:75 " ⋄ " => seqR

def bot : Rel S := fun _ _ => False

theorem rel_ext {f g : Rel S} (h : ∀ x y, f x y ↔ g x y) : f = g :=
  funext fun x => funext fun y => propext (h x y)

@[simp] theorem assoc (f g h : Rel S) : (f ⋄ g) ⋄ h = f ⋄ g ⋄ h := by
  apply rel_ext
  intro x y
  constructor
  · rintro ⟨b, ⟨a, ha, hb⟩, hc⟩
    exact ⟨a, ha, b, hb, hc⟩
  · rintro ⟨a, ha, b, hb, hc⟩
    exact ⟨b, ⟨a, ha, hb⟩, hc⟩

@[simp] theorem bot_seq (f : Rel S) : bot ⋄ f = bot := by
  apply rel_ext
  simp [seqR, bot]

@[simp] theorem seq_bot (f : Rel S) : f ⋄ bot = bot := by
  apply rel_ext
  simp [seqR, bot]

@[simp] theorem eq_seq (f : Rel S) : Eq ⋄ f = f := by
  apply rel_ext
  simp [seqR]

@[simp] theorem seq_eq (f : Rel S) : f ⋄ Eq = f := by
  apply rel_ext
  simp [seqR]

def run (f : A → Rel S) : List A → Rel S
  | [] => Eq
  | a :: w => f a ⋄ run f w

@[simp] theorem run_nil (f : A → Rel S) : run f [] = Eq := rfl
@[simp] theorem run_cons (f : A → Rel S) (a : A) (w : List A) :
    run f (a :: w) = f a ⋄ run f w := rfl

@[simp] theorem run_app (f : A → Rel S) (u v : List A) :
    run f (u ++ v) = run f u ⋄ run f v := by
  induction u with
  | nil => simp
  | cons _ _ ih => simp [ih]

theorem run_flat (f : A → Rel S) (g : B → List A) (v : List B) :
    run f (v.flatMap g) = run (fun a => run f (g a)) v := by
  induction v with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem run_map (f : A → Rel S) (g : B → A) (v : List B) :
    run f (v.map g) = run (fun a => f (g a)) v := by
  induction v with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem nonzero_iff {f : Rel S} : f ≠ bot ↔ ∃ x y, f x y := by
  constructor
  · intro hn
    apply Classical.byContradiction
    intro h
    exact hn (rel_ext fun x y => iff_of_false (fun hxy => h ⟨x,y,hxy⟩) id)
  · rintro ⟨x, y, h⟩ he
    rw [he] at h
    exact h

theorem run_factor {f : A → Rel S} {u v w : List A}
    (h : run f (u ++ v ++ w) ≠ bot) : run f v ≠ bot := by
  intro hb
  apply h
  rw [run_app, run_app, hb, seq_bot, bot_seq]

theorem run_left {f : A → Rel S} {u v : List A}
    (h : run f (u ++ v) ≠ bot) : run f u ≠ bot := by
  intro hb
  apply h
  rw [run_app, hb, bot_seq]

theorem run_right {f : A → Rel S} {u v : List A}
    (h : run f (u ++ v) ≠ bot) : run f v ≠ bot := by
  intro hb
  apply h
  rw [run_app, hb, seq_bot]

structure Rules (A : Type) where
  stop : A → A → Prop
  step : A → A → A → A → Prop

structure Model (T : Rules A) (f : A → Rel S) : Prop where
  stop : ∀ {a b}, T.stop a b → f a ⋄ f b = bot
  step : ∀ {a b c d}, T.step a b c d → f a ⋄ f b = f c ⋄ f d

def Live (T : Rules A) (w : List A) : Prop :=
  ∃ (S : Type) (f : A → Rel S), Model T f ∧ run f w ≠ bot

def Full (A : Type) : Prop := ∃ xs : List A, ∀ a, a ∈ xs

theorem Full.map (g : A → B) (s : ∀ b, ∃ a, g a = b) (h : Full A) : Full B := by
  obtain ⟨xs,hx⟩ := h
  refine ⟨xs.map g, fun b => ?_⟩
  obtain ⟨a,ha⟩ := s b
  exact List.mem_map.mpr ⟨a,hx a,ha⟩

theorem Full.prod (h : Full A) (k : Full B) : Full (A × B) := by
  obtain ⟨xs,hx⟩ := h
  obtain ⟨ys,hy⟩ := k
  refine ⟨xs.flatMap fun a => ys.map fun b => (a,b), ?_⟩
  rintro ⟨a,b⟩
  exact List.mem_flatMap.mpr ⟨a,hx a,List.mem_map.mpr ⟨b,hy b,rfl⟩⟩

theorem Full.opt (h : Full A) : Full (Option A) := by
  obtain ⟨xs,hx⟩ := h
  refine ⟨none :: xs.map some, ?_⟩
  intro a
  cases a with
  | none => simp
  | some a => simp [hx]

theorem Full.fin (n : Nat) : Full (Fin n) := ⟨List.finRange n, List.mem_finRange⟩

theorem Full.sub {P : A → Prop} (h : Full A) : Full {a // P a} := by
  classical
  obtain ⟨xs,hx⟩ := h
  let ys := xs.filter (fun a => decide (P a))
  have ok : ∀ a ∈ ys, P a := by
    intro a ha
    exact of_decide_eq_true (List.mem_filter.mp ha).2
  refine ⟨ys.attach.map (fun x => ⟨x.1,ok _ x.2⟩), ?_⟩
  rintro ⟨a,ha⟩
  have am : a ∈ ys := List.mem_filter.mpr ⟨hx _, decide_eq_true ha⟩
  exact List.mem_map.mpr ⟨⟨a,am⟩,List.mem_attach _ _,rfl⟩

theorem Full.fnFin {n : Nat} (h : Full A) : Full (Fin n → A) := by
  induction n with
  | zero =>
    exact ⟨[fun i => Fin.elim0 i], fun f =>
      List.mem_singleton.mpr (funext fun i => Fin.elim0 i)⟩
  | succ n ih =>
    apply Full.map (fun p : A × (Fin n → A) => Fin.cases p.1 p.2) _ (h.prod ih)
    intro f
    refine ⟨(f 0,fun i => f i.succ), funext ?_⟩
    intro i
    exact Fin.cases (by rfl) (fun _ => by simp) i

end SQ
