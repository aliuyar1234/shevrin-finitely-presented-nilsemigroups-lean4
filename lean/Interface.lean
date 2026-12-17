/- An ordinary finite presentation, with words in the free semigroup.
   C is the family of congruences containing the defining equations.
   The empty word may occur as a context only. -/
def Statement : Prop :=
  ∃ (A : Type) (letters : List A) (z : A)
    (R : List (List A × List A)),
    (∀ a, a ∈ letters) ∧
    (∀ e ∈ R, e.1 ≠ [] ∧ e.2 ≠ []) ∧
    let C := fun r : List A → List A → Prop =>
      Equivalence r ∧
      (∀ u v p s, r u v → r (p ++ u ++ s) (p ++ v ++ s)) ∧
      (∀ e ∈ R, r e.1 e.2)
    let E := fun u v => ∀ r, C r → r u v
    (∀ a, E [z,a] [z] ∧ E [a,z] [z]) ∧
    (∀ w : List A, w ≠ [] → E (w ++ w) [z]) ∧
    ∃ w : Nat → List A,
      (∀ i, w i ≠ []) ∧ ∀ i j, E (w i) (w j) → i = j

/- An independent formulation. The finite equations have the universal
   property for maps from the generators to every associative operation.
   Word evaluation folds the assigned generator images from the left. -/
def UniversalStatement : Prop :=
  ∃ (S : Type) (mul : S → S → S) (z : S),
    (∀ x y t, mul (mul x y) t = mul x (mul y t)) ∧
    (∀ x, mul z x = z ∧ mul x z = z ∧ mul x x = z) ∧
    (∃ seq : Nat → S, ∀ i j, seq i = seq j → i = j) ∧
    ∃ (A : Type) (letters : List A) (base : A) (gen : A → S)
      (R : List (List A × List A)),
      (∀ a, a ∈ letters) ∧ (∀ e ∈ R, e.1 ≠ [] ∧ e.2 ≠ []) ∧
      let val : (T : Type) → (T → T → T) → (A → T) → List A → T := fun (T : Type) (op : T → T → T) (g : A → T) (w : List A) =>
        List.casesOn (motive := fun _ => T) w (g base)
          (fun a v => v.foldl (fun x b => op x (g b)) (g a))
      (∀ x, ∃ w : List A, w ≠ [] ∧ val S mul gen w = x) ∧
      (∀ e ∈ R, val S mul gen e.1 = val S mul gen e.2) ∧
      ∀ (T : Type) (op : T → T → T) (g : A → T),
        (∀ x y t, op (op x y) t = op x (op y t)) →
        (∀ e ∈ R, val T op g e.1 = val T op g e.2) →
        ∃ φ : S → T, (∀ x y, φ (mul x y) = op (φ x) (φ y)) ∧
          (∀ a, φ (gen a) = g a) ∧
          ∀ ψ : S → T, (∀ x y, ψ (mul x y) = op (ψ x) (ψ y)) →
            (∀ a, ψ (gen a) = g a) → ψ = φ

/- A single finitely presented nilsemigroup whose individual powers
   vanish, with no bound valid simultaneously for all words. -/
def IndexStatement : Prop :=
  ∃ (A : Type) (letters : List A) (z : A)
    (R : List (List A × List A)),
    (∀ a, a ∈ letters) ∧
    (∀ e ∈ R, e.1 ≠ [] ∧ e.2 ≠ []) ∧
    let C := fun r : List A → List A → Prop =>
      Equivalence r ∧
      (∀ u v p s, r u v → r (p ++ u ++ s) (p ++ v ++ s)) ∧
      (∀ e ∈ R, r e.1 e.2)
    let E := fun u v => ∀ r, C r → r u v
    let power := fun (w : List A) (k : Nat) => (List.replicate k w).flatten
    (∀ a, E [z,a] [z] ∧ E [a,z] [z]) ∧
    (∀ w : List A, w ≠ [] → ∃ k : Nat, 0 < k ∧ E (power w k) [z]) ∧
    (∀ k : Nat, 0 < k → ∃ w : List A, w ≠ [] ∧ ¬ E (power w k) [z]) ∧
    ∃ w : Nat → List A,
      (∀ i, w i ≠ []) ∧ ∀ i j, E (w i) (w j) → i = j

/- The same counterexample with explicit multiplication, positive powers
   and the universal property of a finite presentation. -/
def IndexUniversalStatement : Prop :=
  ∃ (S : Type) (mul : S → S → S) (z : S),
    (∀ x y t, mul (mul x y) t = mul x (mul y t)) ∧
    (∀ x, mul z x = z ∧ mul x z = z) ∧
    let pow := fun (x : S) (k : Nat) => Nat.rec x (fun _ y => mul y x) (k-1)
    (∀ x, ∃ k : Nat, 0 < k ∧ pow x k = z) ∧
    (∀ k : Nat, 0 < k → ∃ x, pow x k ≠ z) ∧
    (∃ seq : Nat → S, ∀ i j, seq i = seq j → i = j) ∧
    ∃ (A : Type) (letters : List A) (base : A) (gen : A → S)
      (R : List (List A × List A)),
      (∀ a, a ∈ letters) ∧ (∀ e ∈ R, e.1 ≠ [] ∧ e.2 ≠ []) ∧
      let val : (T : Type) → (T → T → T) → (A → T) → List A → T := fun (T : Type) (op : T → T → T) (g : A → T) (w : List A) =>
        List.casesOn (motive := fun _ => T) w (g base)
          (fun a v => v.foldl (fun x b => op x (g b)) (g a))
      (∀ x, ∃ w : List A, w ≠ [] ∧ val S mul gen w = x) ∧
      (∀ e ∈ R, val S mul gen e.1 = val S mul gen e.2) ∧
      ∀ (T : Type) (op : T → T → T) (g : A → T),
        (∀ x y t, op (op x y) t = op x (op y t)) →
        (∀ e ∈ R, val T op g e.1 = val T op g e.2) →
        ∃ φ : S → T, (∀ x y, φ (mul x y) = op (φ x) (φ y)) ∧
          (∀ a, φ (gen a) = g a) ∧
          ∀ ψ : S → T, (∀ x y, ψ (mul x y) = op (ψ x) (ψ y)) →
            (∀ a, ψ (gen a) = g a) → ψ = φ
