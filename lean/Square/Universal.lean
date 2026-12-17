import Interface

namespace SQ.Universal

variable {A T : Type}
abbrev Equations (A : Type) := List (List A × List A)
abbrev PWord (A : Type) := {w : List A // w ≠ []}

def contextual (R : Equations A) (r : List A → List A → Prop) : Prop :=
  Equivalence r ∧
  (∀ u v p s, r u v → r (p ++ u ++ s) (p ++ v ++ s)) ∧
  ∀ e ∈ R, r e.1 e.2

def generated (R : Equations A) (u v : List A) : Prop :=
  ∀ r, contextual R r → r u v

def rel (R : Equations A) : Setoid (PWord A) where
  r u v := generated R u.val v.val
  iseqv := by
    refine ⟨fun _ _ h => h.1.refl _,?_,?_⟩
    · intro a b hab r h
      exact h.1.symm (hab r h)
    · intro a b c hab hbc r h
      exact h.1.trans (hab r h) (hbc r h)

def cat (u v : PWord A) : PWord A :=
  ⟨u.1 ++ v.1,List.append_ne_nil_of_left_ne_nil u.2 _⟩

abbrev Carrier (R : Equations A) := Quotient (rel R)
abbrev project (R : Equations A) (w : PWord A) : Carrier R := Quotient.mk (rel R) w

def product (R : Equations A) : Carrier R → Carrier R → Carrier R :=
  Quotient.lift₂ (fun u v => project R (cat u v)) (by
    intro u v a b hu hv
    apply Quotient.sound
    intro r h
    exact h.1.trans (h.2.1 _ _ [] v.1 (hu r h))
      (by simpa [cat] using h.2.1 _ _ a.1 [] (hv r h)))

def gen (R : Equations A) (a : A) : Carrier R := project R ⟨[a],by simp⟩

theorem mul_assoc (R : Equations A) (x y z : Carrier R) :
    product R (product R x y) z = product R x (product R y z) := by
  refine Quotient.inductionOn₃ x y z ?_
  intro u v w
  change project R (cat (cat u v) w) = project R (cat u (cat v w))
  exact congrArg (project R) (Subtype.ext (List.append_assoc _ _ _))

def val (base : A) (op : T → T → T) (g : A → T) (w : List A) : T :=
  List.casesOn (motive := fun _ => T) w (g base)
    (fun a v => v.foldl (fun x b => op x (g b)) (g a))

theorem val_cat (base : A) (op : T → T → T) (g : A → T)
    (ass : ∀ x y z, op (op x y) z = op x (op y z))
    {u v : List A} (hu : u ≠ []) (hv : v ≠ []) :
    val base op g (u ++ v) = op (val base op g u) (val base op g v) := by
  let step := fun (x : T) (b : A) => op x (g b)
  have fold (w : List A) (x y : T) :
      w.foldl step (op x y) = op x (w.foldl step y) := by
    induction w generalizing y with
    | nil => rfl
    | cons a t ih =>
      change t.foldl step (op (op x y) (g a)) = op x (t.foldl step (op y (g a)))
      rw [ass,ih]
  cases u with
  | nil => contradiction
  | cons a t =>
    cases v with
    | nil => contradiction
    | cons b s =>
      change (t ++ b :: s).foldl step (g a) = op (t.foldl step (g a)) (s.foldl step (g b))
      rw [List.foldl_append,List.foldl_cons]
      exact fold s _ _

theorem canonical (R : Equations A) (base : A) {w : List A} (hw : w ≠ []) :
    val base (product R) (gen R) w = project R ⟨w,hw⟩ := by
  let step := fun (s : Carrier R) (a : A) => product R s (gen R a)
  have fold (v : List A) (u : PWord A) :
      v.foldl step (project R u) = project R ⟨u.1 ++ v, List.append_ne_nil_of_left_ne_nil u.2 _⟩ := by
    induction v generalizing u with
    | nil =>
      change project R u = _
      apply congrArg (project R)
      exact Subtype.ext (List.append_nil _).symm
    | cons a t ih =>
      change t.foldl step (project R (cat u ⟨[a],by simp⟩)) = _
      rw [ih]
      apply congrArg (project R)
      exact Subtype.ext (List.append_assoc _ _ _)
  cases w with
  | nil => contradiction
  | cons a v => exact fold v ⟨[a],by simp⟩

theorem maps (R : Equations A) (base : A) (op : T → T → T) (g : A → T)
    (ass : ∀ x y z, op (op x y) z = op x (op y z))
    (hne : ∀ e ∈ R, e.1 ≠ [] ∧ e.2 ≠ [])
    (laws : ∀ e ∈ R, val base op g e.1 = val base op g e.2) {u v : List A}
    (huv : generated R u v) : val base op g u = val base op g v := by
  let e := val base op g
  let r := fun u v : List A => (u = [] ↔ v = []) ∧ e u = e v
  have H : contextual R r := by
    refine ⟨⟨fun _ => ⟨Iff.rfl,rfl⟩,fun h => ⟨h.1.symm,h.2.symm⟩,
      fun h k => ⟨h.1.trans k.1,h.2.trans k.2⟩⟩,?_,?_⟩
    · rintro a b p s ⟨he,h⟩
      constructor
      · simp [he]
      · by_cases ha : a = []
        · have hb := he.mp ha; rw [ha,hb]
        have hb := mt he.mpr ha
        have hpre : e (p ++ a) = e (p ++ b) := by
          by_cases hp : p = []
          · simpa [hp] using h
          · exact (val_cat base op g ass hp ha).trans
              ((congrArg (op (e p)) h).trans (val_cat base op g ass hp hb).symm)
        by_cases hs : s = []
        · simpa [hs] using hpre
        · have hpa : p ++ a ≠ [] := by simp [ha]
          have hpb : p ++ b ≠ [] := by simp [hb]
          exact (val_cat base op g ass hpa hs).trans
            ((congrArg (fun z => op z (e s)) hpre).trans (val_cat base op g ass hpb hs).symm)
    · intro e' h
      exact ⟨iff_of_false (hne _ h).1 (hne _ h).2,laws _ h⟩
  exact (huv r H).2

theorem extend_unique (R : Equations A) (base : A) (op : T → T → T) (g : A → T)
    (ψ : Carrier R → T) (hψ : ∀ x y, ψ (product R x y) = op (ψ x) (ψ y))
    (onGen : ∀ a, ψ (gen R a) = g a) (w : PWord A) :
    ψ (project R w) = val base op g w.1 := by
  rw [← canonical R base w.2]
  have fold (v : List A) (x : Carrier R) :
      ψ (v.foldl (fun s a => product R s (gen R a)) x) =
        v.foldl (fun s a => op s (g a)) (ψ x) := by
    induction v generalizing x with
    | nil => rfl
    | cons a t ih => rw [List.foldl_cons,List.foldl_cons,ih,hψ,onGen]
  obtain ⟨_ | ⟨a,t⟩,hw⟩ := w
  · contradiction
  · exact (fold t (gen R a)).trans (by rw [onGen]; rfl)

theorem semantic (H : Statement) : UniversalStatement := by
  obtain ⟨A,letters,z,R,hA,hR,ha,hs,w,hw,hi⟩ := H
  have zero (u : List A) (hu : u ≠ []) :
      product R (gen R z) (project R ⟨u,hu⟩) = gen R z ∧
      product R (project R ⟨u,hu⟩) (gen R z) = gen R z := by
    have hz (v : List A) (r : List A → List A → Prop) (h : contextual R r) :
        r ([z] ++ v) [z] ∧ r (v ++ [z]) [z] := by
      induction v with
      | nil => exact ⟨h.1.refl _,h.1.refl _⟩
      | cons a v ih =>
        exact ⟨h.1.trans (h.2.1 _ _ [] v ((ha a).1 r h)) ih.1,
          h.1.trans (by simpa using h.2.1 _ _ [a] [] ih.2) ((ha a).2 r h)⟩
    exact ⟨Quotient.sound (fun r h => (hz u r h).1),Quotient.sound (fun r h => (hz u r h).2)⟩
  refine ⟨Carrier R,product R,gen R z,mul_assoc R,?_,?_,A,letters,z,gen R,R,hA,hR,?_,?_,?_⟩
  · intro x
    refine Quotient.inductionOn x ?_
    intro u
    exact ⟨(zero _ u.2).1,(zero _ u.2).2,Quotient.sound (hs _ u.2)⟩
  · exact ⟨fun i => project R ⟨w i,hw i⟩,fun i j he => hi i j (Quotient.exact he)⟩
  · intro x
    refine Quotient.inductionOn x ?_
    intro u
    exact ⟨u.1,u.2,canonical R z u.2⟩
  · intro e he
    exact (canonical R z (hR _ he).1).trans
      ((Quotient.sound (fun _ h => h.2.2 _ he)).trans (canonical R z (hR _ he).2).symm)
  · intro T op g ass laws
    let φ : Carrier R → T := Quotient.lift (fun u : PWord A => val z op g u.1)
      (fun _ _ h => maps R z op g ass hR laws h)
    refine ⟨φ,?_,fun _ => rfl,?_⟩
    · intro x y
      refine Quotient.inductionOn₂ x y ?_
      intro u v
      exact val_cat z op g ass u.2 v.2
    · intro ψ hψ hgen
      funext x
      refine Quotient.inductionOn x ?_
      exact extend_unique R z op g ψ hψ hgen

end SQ.Universal
