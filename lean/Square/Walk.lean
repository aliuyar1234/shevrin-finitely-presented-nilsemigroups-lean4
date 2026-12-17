import Square.Alphabet

namespace SQ

def Border (v : Port) : Prop := ∃ h, v = external h 0

namespace Machine
variable (M : Machine)
inductive Walk : Port → List Letter → Port → Prop
  | nil (x) : Walk x [] x
  | cons {a v y} : M.good a → Walk (M.dst a) v y → Walk (src a) (a :: v) y

def closed (u : List Letter) : Prop :=
  ∃ x y, M.Walk x u y ∧ Border x ∧ Border y

variable {M} {x y z : Port} {u v w : List Letter} {a b : Letter} {S : Type} {f : Letter → Rel S}

theorem Walk.empty (h : M.Walk x [] y) : x = y := by cases h; rfl

theorem Walk.first (h : M.Walk x (a :: u) y) : x = src a ∧ M.good a ∧ M.Walk (M.dst a) u y := by
  cases h with
  | cons ha h' => exact ⟨rfl,ha,h'⟩

theorem Walk.join (h : M.Walk x u y) (k : M.Walk y v z) : M.Walk x (u ++ v) z := by
  induction h with
  | nil => exact k
  | cons ha _ ih => exact .cons ha (ih k)

theorem Walk.cut (h : M.Walk x (u ++ v) y) : ∃ t, M.Walk x u t ∧ M.Walk t v y := by
  induction u generalizing x with
  | nil => exact ⟨x,.nil _,h⟩
  | cons a u ih =>
    obtain ⟨rfl,ha,h'⟩ := h.first
    obtain ⟨t,hu,hv⟩ := ih h'
    exact ⟨t,.cons ha hu,hv⟩

theorem Walk.unique {b' : Port} (h : M.Walk x u y) (k : M.Walk z u b') (hu : u ≠ []) :
    x = z ∧ y = b' := by
  induction h generalizing z b' with
  | nil => contradiction
  | @cons a v y ha h ih =>
    obtain ⟨rfl,_,k'⟩ := k.first
    refine ⟨rfl,?_⟩
    by_cases hv : v = []
    · subst v
      exact h.empty.symm.trans k'.empty
    · exact (ih k' hv).2

theorem pair_facts (m : Model M.rules f) (h : f a ⋄ f b ≠ bot) :
    M.good a ∧ M.good b ∧ M.dst a = src b ∧ ¬M.hazard a ∧ ¬M.hazard b := by
  have hn : ¬ M.rules.stop a b := fun he => h (m.stop he)
  simpa [rules] using hn

theorem run_walk (m : Model M.rules f) (h : run f u ≠ bot) (hl : 2 ≤ u.length) :
    ∃ x y, M.Walk x u y := by
  induction u with
  | nil => simp at hl
  | cons a v ih =>
    cases v with
    | nil => simp at hl
    | cons b w =>
      have h' : f a ⋄ f b ≠ bot := by
        intro he
        apply h
        rw [run_cons,run_cons,← assoc,he,bot_seq]
      obtain ⟨ha,hb,hc,_,_⟩ := pair_facts m h'
      by_cases hw : w = []
      · subst w
        exact ⟨_,_,.cons ha (hc.symm ▸ Walk.cons hb (.nil _))⟩
      have hv : run f (b :: w) ≠ bot := run_right (u := [a]) h
      obtain ⟨x,y,hv'⟩ := ih hv (by cases w <;> simp_all)
      have ex := hv'.first.1
      rw [ex,← hc] at hv'
      exact ⟨_,y,.cons ha hv'⟩

theorem live_walk (h : Live M.rules u) (hl : 2 ≤ u.length) :
    ∃ x y, M.Walk x u y := by
  obtain ⟨_,_,m,hr⟩ := h
  exact run_walk m hr hl

theorem gap (hc : M.closed u) (hu : u ≠ []) (h : Live M.rules (u ++ v ++ u)) :
    M.closed v := by
  have hp : 0 < u.length := by cases u <;> simp_all
  obtain ⟨x,y,hw⟩ := live_walk h (by simp only [List.length_append]; omega)
  obtain ⟨l,r,ha,hl,hr⟩ := hc
  obtain ⟨p,h1,h2⟩ := hw.cut
  obtain ⟨q,h3,h4⟩ := h1.cut
  exact ⟨q,p,h4, (h3.unique ha hu).2.symm ▸ hr, (h2.unique ha hu).1.symm ▸ hl⟩

variable (M)

def stamp (a : Port) : Nat := (a.h * M.n + a.j) % (M.n * M.n)

theorem advance (h j : Nat) :
    (M.inc h * M.n + j) % (M.n * M.n) =
      (h * M.n + (M.n + j)) % (M.n * M.n) := by
  unfold inc
  rw [← Nat.mul_mod_mul_right, Nat.mod_add_mod, Nat.succ_mul, Nat.add_assoc]

theorem mod_second {j : Nat} (h : Nat) (hj : j < M.cap) :
    (M.second h j * M.n + j % M.n) % (M.n * M.n) =
      (h * M.n + j) % (M.n * M.n) := by
  unfold second
  by_cases hn : j < M.n
  · rw [ite_eq_left hn,Nat.mod_eq_of_lt hn]
  · have hs : j % M.n = j-M.n := by
      unfold cap at hj
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_right hn,hs,M.advance,Nat.add_sub_of_le (by omega)]

theorem tick (a : Letter) (ha : M.good a) :
    M.stamp (M.dst a) = (M.stamp (src a)+1) % (M.n*M.n) := by
  have hn := M.big
  have end2 (h : Nat) :
      M.stamp (external (M.inc (M.inc h)) 0) = (h*M.n + (M.last+1)) % (M.n*M.n) := by
    change (M.inc (M.inc h)*M.n + 0) % (M.n*M.n) = _
    rw [M.advance,M.advance]
    have he : M.n+(M.n+0) = M.last+1 := by unfold last; omega
    rw [he]
  have en (h j : Nat) : M.stamp (entry h j) = (h*M.n + j) % (M.n*M.n) := by
    unfold entry
    split
    · next hj => subst j; rfl
    · rfl
  have le (h j : Nat) (hj : j ≤ M.last) :
      M.stamp (M.leave h j) = (h*M.n + (j+1)) % (M.n*M.n) := by
    unfold leave
    split
    · next e => subst j; exact end2 _
    · next ne => rw [M.next_eq (by omega)]; rfl
  apply M.casesGood ha
  · intro h j k _ hj _
    change M.stamp (M.following h j) = ((h*M.n+j)%(M.n*M.n)+1)%(M.n*M.n)
    rw [Nat.mod_add_mod,Nat.add_assoc]
    unfold following
    split
    · next e =>
      change (M.inc h*M.n + 0)%(M.n*M.n) = _
      rw [M.advance,show j+1 = M.n+0 by omega]
    · rw [M.next_eq (by unfold last; omega)]; rfl
  · intro h j d _ hj _
    change M.stamp ⟨1,h,M.next j⟩ = (M.stamp (entry h j)+1)%(M.n*M.n)
    rw [en,Nat.mod_add_mod,Nat.add_assoc,M.next_eq hj]; rfl
  · intro h j d _ _ hj _
    change M.stamp (M.leave h j) = ((h*M.n+j)%(M.n*M.n)+1)%(M.n*M.n)
    rw [le h j hj,Nat.mod_add_mod,Nat.add_assoc]
  · intro h j b _ hj _
    change M.stamp (M.after h j) = (M.stamp (entry h j)+1)%(M.n*M.n)
    rw [en,Nat.mod_add_mod,Nat.add_assoc]
    unfold after
    split
    · next e => subst j; exact end2 _
    · next ne =>
      rw [M.next_eq (by omega)]
      exact M.mod_second h (by unfold cap; unfold last at hj ne; omega)
  · intro h j b q e r _ hj _ _ _ _
    change M.stamp (M.leave h j) = (M.stamp (entry h j)+1)%(M.n*M.n)
    rw [le h j hj,en,Nat.mod_add_mod,Nat.add_assoc]

theorem Walk.clock (h : M.Walk x u y) :
    M.stamp y = (M.stamp x + u.length) % (M.n*M.n) := by
  induction h with
  | nil => simp [stamp]
  | cons ha _ ih =>
    rw [ih,M.tick _ ha,Nat.mod_add_mod,Nat.add_assoc,Nat.add_comm 1]
    rfl

theorem period (u v : List Letter) (hu : u ≠ []) (h : Live M.rules (u ++ v ++ u)) :
    8 * M.n ≤ u.length + v.length := by
  have hp : 0 < u.length := by cases u <;> simp_all
  obtain ⟨x,y,hw⟩ := live_walk h (by simp only [List.length_append]; omega)
  obtain ⟨z,h1,h2⟩ := hw.cut
  obtain ⟨_,h3,_⟩ := h1.cut
  have e := (h3.unique h2 hu).1
  subst z
  have h4 := Walk.clock M h1
  have h5 : (M.stamp x + 0) % (M.n*M.n) =
      (M.stamp x + (u.length + v.length)) % (M.n*M.n) := by
    simpa [stamp] using h4
  obtain ⟨k,l,he⟩ := Nat.mod_eq_mod_iff.mp h5
  have hm : 0 % (M.n*M.n) = (u.length + v.length) % (M.n*M.n) :=
    Nat.mod_eq_mod_iff.mpr ⟨k,l,by omega⟩
  have hd := Nat.dvd_of_mod_eq_zero (hm.symm.trans (Nat.zero_mod _))
  have hs := M.big
  exact Nat.le_trans (Nat.mul_le_mul_right M.n (by omega : 8 ≤ M.n))
    (Nat.le_of_dvd (by omega) hd)

end Machine
end SQ
