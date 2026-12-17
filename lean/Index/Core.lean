import Square.Core

namespace SQ

variable {A B C S : Type}

def copies (w : List A) (k : Nat) := (List.replicate k w).flatten

@[simp] theorem copies_zero (w : List A) : copies w 0 = [] := rfl
theorem copies_succ (w : List A) (n : Nat) : copies w (n+1) = w ++ copies w n := by
  simp [copies,List.replicate_succ]

theorem copies_add (w : List A) (m n : Nat) :
    copies w (m+n) = copies w m ++ copies w n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add,copies_succ,ih,copies_succ,List.append_assoc]

theorem copies_last (w : List A) (m : Nat) :
    copies w (m+1) = copies w m ++ w := by
  rw [copies_add,copies_succ,copies_zero,List.append_nil]

@[simp] theorem copies_length (w : List A) (k : Nat) : (copies w k).length = k * w.length := by
  induction k with
  | zero => simp
  | succ k ih => rw [copies_succ,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem copies_nonempty {w : List A} {k : Nat} (h : w ≠ []) (hk : 0 < k) : copies w k ≠ [] := by
  cases k with
  | zero => omega
  | succ k => rw [copies_succ]; exact List.append_ne_nil_of_left_ne_nil h _

theorem copies_map (w : List A) (k : Nat) (f : A → B) :
    (copies w k).map f = copies (w.map f) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copies_succ,copies_succ,List.map_append,ih]

theorem copies_flatMap (w : List A) (k : Nat) (f : A → List B) :
    (copies w k).flatMap f = copies (w.flatMap f) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copies_succ,copies_succ,List.flatMap_append,ih]

theorem copies_mul (w : List A) (k n : Nat) :
    copies w (k*n) = copies (copies w n) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,copies_add,ih,copies_last]

theorem copies_rotate (u v : List A) (k : Nat) :
    copies (u ++ v) (k+1) = u ++ copies (v ++ u) k ++ v := by
  induction k with
  | zero => simp [copies_succ]
  | succ k ih => rw [copies_succ,ih,copies_succ]; simp [List.append_assoc]

theorem Full.bool : Full Bool := ⟨[true,false],fun a => by cases a <;> simp⟩

theorem Full.sum (h : Full A) (k : Full B) : Full (Sum A B) := by
  obtain ⟨xs,hx⟩ := h
  obtain ⟨ys,hy⟩ := k
  refine ⟨xs.map Sum.inl ++ ys.map Sum.inr,?_⟩
  intro t
  cases t with
  | inl a => exact List.mem_append_left _ (List.mem_map.mpr ⟨a,hx _,rfl⟩)
  | inr b => exact List.mem_append_right _ (List.mem_map.mpr ⟨b,hy _,rfl⟩)

theorem Full.image (f : A → B) (h : Full A) : ∃ xs : List B, ∀ b, b ∈ xs ↔ ∃ a, f a = b := by
  obtain ⟨as,ha⟩ := h
  refine ⟨as.map f,fun b => ?_⟩
  simp [ha]

theorem Full.of_sections (f : A → B) (g : B → A) (k : ∀ a, g (f a) = a) (h : Full B) : Full A :=
  h.map g (fun a => ⟨f a,k a⟩)

theorem Full.listLe (n : Nat) (h : Full A) : Full {v : List A // v.length ≤ n} := by
  induction n with
  | zero =>
    refine ⟨[⟨[],by simp⟩],?_⟩
    rintro ⟨v,hv⟩
    have e : v = [] := by simpa using hv
    subst v; simp
  | succ n ih =>
    let g : Option (A × {v : List A // v.length ≤ n}) → {v : List A // v.length ≤ n+1} :=
      fun x => match x with
      | none => ⟨[],by simp⟩
      | some (a,s) => ⟨a :: s.val,by simp [s.property]⟩
    apply Full.map g _ ((h.prod ih).opt)
    rintro ⟨v,hv⟩
    cases v with
    | nil => exact ⟨none,rfl⟩
    | cons a t => exact ⟨some (a,⟨t,by simpa using hv⟩),rfl⟩

structure Table (A : Type) where
  forbid : A → Prop
  equal : A → A → Prop
  pair : Rules A

structure Valid (T : Table A) (f : A → Rel S) : Prop extends Model T.pair f where
  forbid : ∀ {a}, T.forbid a → f a = bot
  equal : ∀ {a b}, T.equal a b → f a = f b

def Alive (T : Table A) (w : List A) : Prop :=
  ∃ (S : Type) (f : A → Rel S), Valid T f ∧ run f w ≠ bot

def Repeats (T : Table A) (w : List A) : Prop := ∀ n : Nat, 0 < n → Alive T (copies w n)

namespace Repeats
variable {T : Table A} {u v w : List A}

theorem rotate (h : Repeats T (u ++ v)) : Repeats T (v ++ u) := by
  intro k _
  obtain ⟨S,f,m,hf⟩ := h (k+1) (by omega)
  rw [copies_rotate] at hf
  exact ⟨S,f,m,run_factor hf⟩

theorem block (h : Repeats T w) {j : Nat} (hj : 0 < j) : Repeats T (copies w j) := by
  intro k hk
  rw [← copies_mul]
  exact h _ (Nat.mul_pos hk hj)

theorem once (h : Repeats T w) : Alive T w := by
  simpa [copies_succ] using h 1 (by decide)

theorem twice (h : Repeats T w) : Alive T (w ++ w) := by
  have H := h 2 (by decide)
  rw [copies_succ,copies_succ,copies_zero,List.append_nil] at H
  exact H

theorem replace (h : Repeats T u)
    (H : ∀ (S : Type) (f : A → Rel S), Valid T f → run f u = run f v) : Repeats T v := by
  intro n hn
  obtain ⟨S,f,m,hf⟩ := h n hn
  have eq (k : Nat) : run f (copies v k) = run f (copies u k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [copies_succ,copies_succ,run_app,run_app,ih,H S f m]
  exact ⟨_,_,m,by rw [eq]; exact hf⟩

end Repeats
end SQ
