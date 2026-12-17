import Index.Product
import Index.Presentation
import Square.Theorem

namespace SQ

theorem unbounded_from_rules {B : Type} {T : Rules B} (fb : Full B)
    (ns : ∀ u : List B, u ≠ [] → ¬ Live T (u ++ u))
    (large : ∀ k : Nat, ∃ w : List B, k ≤ w.length ∧ Live T w) : IndexStatement := by
  refine Presentation.index_result (T := Clock.together T) (Clock.letters.prod fb) (Clock.nil ns) ?_
  intro k hk
  obtain ⟨w,hl,hw⟩ := large k
  exact Clock.high_power k hk hl hw

namespace Machine
variable (M : Machine)

theorem large_live (ex : Exact M) (k : Nat) :
    ∃ w : List M.Alphabet, k ≤ w.length ∧ Live M.restricted w := by
  have H (n : Nat) : ∃ w : List Letter,
      n+1 ≤ w.length ∧ (∀ t ∈ w, M.small t) ∧ Live M.rules w := by
    induction n with
    | zero =>
      refine ⟨[idle 0 0 0],by simp,?_,single_live _ _⟩
      intro t ht
      rw [List.mem_singleton] at ht
      subst t
      exact M.good_small (M.good_idle.mpr ⟨M.pos,M.pos,M.cap_pos⟩)
    | succ n ih =>
      obtain ⟨w,hw,hs,h⟩ := ih
      refine ⟨w.flatMap M.code,?_,grow ex hs h⟩
      rw [(M.tower ex).code_len]
      have := Nat.mul_le_mul_right w.length (show 2 ≤ M.n by have := M.big; omega)
      omega
  obtain ⟨w,hw,hs,h⟩ := H k
  refine ⟨w.attachWith M.small hs,by simp; omega,?_⟩
  rw [restrict_live]
  simpa using h

theorem index (ex : Exact M) : IndexStatement := by
  refine unbounded_from_rules M.fullSmall ?_ (M.large_live ex)
  intro w hw h
  have e := (M.restrict_live _).mp h
  rw [List.map_append] at e
  exact (M.tower ex).noSquare _ (by cases w <;> simp_all) e

end Machine
end SQ
