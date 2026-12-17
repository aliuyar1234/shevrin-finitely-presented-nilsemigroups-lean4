import Square.Universal
import Index.Core

namespace SQ.Universal
variable {A : Type}

theorem value_power (R : Equations A) (u : PWord A) (k : Nat) (hk : 0 < k) :
    Nat.rec (project R u) (fun _ y => product R y (project R u)) (k-1) =
      project R ⟨copies u.1 k,copies_nonempty u.2 hk⟩ := by
  cases k with
  | zero => omega
  | succ n =>
    induction n with
    | zero =>
      apply congrArg (project R)
      exact Subtype.ext (by simp [copies_succ])
    | succ n ih =>
      change product R (Nat.rec (project R u) (fun _ y => product R y (project R u)) n)
        (project R u) = _
      have h := ih (by omega)
      rw [Nat.add_sub_cancel] at h
      rw [h]
      change project R (cat _ _) = _
      apply congrArg (project R)
      exact Subtype.ext (copies_last _ _).symm

theorem index_semantic (H : IndexStatement) : IndexUniversalStatement := by
  obtain ⟨A,letters,z,R,hA,hR,ha,hs,hu,w,hw,hi⟩ := H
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
  refine ⟨Carrier R,product R,gen R z,mul_assoc R,?_,?_,?_,?_,A,letters,z,gen R,R,hA,hR,?_,?_,?_⟩
  · intro x
    refine Quotient.inductionOn x ?_
    intro u
    exact zero _ u.2
  · intro x
    refine Quotient.inductionOn x ?_
    intro u
    obtain ⟨k,hk,hz⟩ := hs _ u.2
    exact ⟨k,hk,(value_power R u k hk).trans (Quotient.sound hz)⟩
  · intro k hk
    obtain ⟨u,hn,hz⟩ := hu k hk
    refine ⟨project R ⟨u,hn⟩,fun he => hz ?_⟩
    exact Quotient.exact ((value_power R ⟨u,hn⟩ k hk).symm.trans he)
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
