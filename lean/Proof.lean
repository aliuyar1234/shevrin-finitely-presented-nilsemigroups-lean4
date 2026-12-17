import Square.Theorem
import Square.Universal
import Index.Theorem
import Index.Universal

theorem squareZero : Statement := by
  obtain ⟨M,hM⟩ := SQ.fixed
  exact M.solution hM

theorem infiniteSquareZeroSemigroup : UniversalStatement :=
  SQ.Universal.semantic squareZero

theorem unboundedNilIndex : IndexStatement := by
  obtain ⟨M,hM⟩ := SQ.fixed
  exact M.index hM

theorem unboundedNilSemigroup : IndexUniversalStatement :=
  SQ.Universal.index_semantic unboundedNilIndex
