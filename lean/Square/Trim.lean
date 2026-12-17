import Square.Walk

namespace SQ.Machine

variable (M : Machine)
def rank (v : Port) := if v.t = 0 ∧ v.j ≠ 0 then M.n + v.j else v.j

theorem progress (a : Letter) (ha : M.good a) :
    M.rank (src a) < 2*M.n ∧
    (Border (M.dst a) ∨ (M.rank (src a) < M.rank (M.dst a) ∧ M.rank (M.dst a) < 2*M.n)) := by
  have hn := M.big
  have en (h j) : M.rank (entry h j) = j := by
    unfold entry
    split
    · next he => subst j; rfl
    · rfl
  have le (h j) (hj : j ≤ M.last) :
      Border (M.leave h j) ∨ (j < M.rank (M.leave h j) ∧ M.rank (M.leave h j) < 2*M.n) := by
    unfold leave
    split
    · exact .inl ⟨_,rfl⟩
    · next hne =>
      right
      rw [M.next_eq (by omega)]
      change j < j+1 ∧ j+1 < 2*M.n
      unfold last at *
      omega
  apply M.casesGood ha
  · intro h j k hh hj hx
    change M.rank (external h j) < 2*M.n ∧ (Border (M.following h j) ∨
      (M.rank (external h j) < M.rank (M.following h j) ∧ M.rank (M.following h j) < 2*M.n))
    constructor
    · simp [rank,external]; split <;> omega
    · unfold following
      split
      · exact .inl ⟨_,rfl⟩
      · next hne =>
        right
        rw [M.next_eq (by unfold last; omega)]
        simp [rank,external]
        split <;> omega
  · intro h j d _ hj _
    change M.rank (entry h j) < 2*M.n ∧ (_ ∨
      (M.rank (entry h j) < M.next j ∧ M.next j < 2*M.n))
    rw [en, M.next_eq hj]
    unfold last at hj
    exact ⟨by omega,.inr ⟨by omega,by omega⟩⟩
  · intro h j d _ _ hj _
    exact ⟨show j < 2*M.n by unfold last at hj; omega,le h j hj⟩
  · intro h j b _ hj _
    change M.rank (entry h j) < 2*M.n ∧ (Border (M.after h j) ∨
      (M.rank (entry h j) < M.rank (M.after h j) ∧ M.rank (M.after h j) < 2*M.n))
    rw [en]
    constructor
    · unfold last at hj; omega
    unfold after
    split
    · exact .inl ⟨_,rfl⟩
    · next hne =>
      by_cases hz : M.inc j = 0
      · rw [hz]; exact .inl ⟨_,rfl⟩
      · right
        have hi := M.inc_lt j
        simp only [rank,external, hz, ne_eq, not_false_eq_true, and_self, ite_true]
        by_cases hlt : j+1 < M.n
        · have e : M.inc j = j+1 := Nat.mod_eq_of_lt hlt
          omega
        · have e : M.inc j = j+1-M.n := by
            unfold inc
            unfold last at hj hne
            rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
          omega
  · intro h j b q e r _ hj _ _ _ _
    change M.rank (entry h j) < 2*M.n ∧ (Border (M.leave h j) ∨
      (M.rank (entry h j) < M.rank (M.leave h j) ∧ M.rank (M.leave h j) < 2*M.n))
    rw [en]
    exact ⟨by unfold last at hj; omega,le h j hj⟩

theorem front {x y : Port} {u : List Letter} (h : M.Walk x u y)
    (hl : 2*M.n ≤ M.rank x + u.length) (hx : M.rank x < 2*M.n) :
    ∃ p a z, u = p ++ a ∧ M.Walk x p z ∧ M.Walk z a y ∧
      Border z ∧ M.rank x + p.length ≤ 2*M.n := by
  induction h with
  | nil => simp at hl; omega
  | @cons a v y ha h ih =>
    obtain ⟨_,hb | ⟨h1,h2⟩⟩ := M.progress a ha
    · exact ⟨[a],v,_,rfl,.cons ha (.nil _),h,hb,by simp; omega⟩
    · simp only [List.length_cons] at hl
      obtain ⟨p,b,z,he,hp,hb,hz,hm⟩ := ih (by omega) h2
      exact ⟨a :: p,b,z,by rw [he]; rfl,.cons ha hp,hb,hz,by simp; omega⟩

theorem splitLong {x y : Port} {u : List Letter} (h : M.Walk x u y)
    (hl : 2*M.n ≤ u.length) :
    ∃ p a z, u = p ++ a ∧ M.Walk x p z ∧ M.Walk z a y ∧
      Border z ∧ p.length ≤ 2*M.n := by
  have hx : M.rank x < 2*M.n := by
    cases h with
    | nil => have := M.big; simp at hl; omega
    | cons ha => exact (M.progress _ ha).1
  obtain ⟨p,a,z,he,hp,ha,hz,hm⟩ := M.front h (by omega) hx
  exact ⟨p,a,z,he,hp,ha,hz,by omega⟩

theorem trim (u : List Letter) (h : Live M.rules u) (hl : 6*M.n ≤ u.length) :
    ∃ p a s, u = p ++ a ++ s ∧ p.length ≤ 2*M.n ∧ s.length ≤ 2*M.n ∧
      a ≠ [] ∧ M.closed a := by
  have hn := M.big
  obtain ⟨x,y,hxy⟩ := live_walk h (by omega)
  obtain ⟨p,b,z,rfl,hp,hb,hz,hpl⟩ := M.splitLong hxy (by omega)
  simp only [List.length_append] at hl
  let k := b.length - 2*M.n
  have he := List.take_append_drop k b
  have hs : M.Walk z (b.take k ++ b.drop k) y := by rw [he]; exact hb
  obtain ⟨t,ht,hu⟩ := hs.cut
  have hu' : (b.drop k).length = 2*M.n := by rw [List.length_drop]; unfold k; omega
  obtain ⟨d,s,v,hd,hd',_,hv,_⟩ := M.splitLong hu (by omega)
  rw [hd,List.length_append] at hu'
  rw [hd] at he
  refine ⟨p,b.take k ++ d,s,?_,hpl,by omega,?_,z,v,ht.join hd',hz,hv⟩
  · simp only [List.append_assoc]; rw [he]
  · intro he'
    have hlen := congrArg List.length he'
    simp only [List.length_append,List.length_take,List.length_nil] at hlen
    unfold k at hlen
    omega

end SQ.Machine
