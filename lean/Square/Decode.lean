import Square.Normalize

namespace SQ.Machine
variable {M : Machine} {x y : Port} {u v w : List Letter} {a : Letter}
  {h j i b q e : Nat} {xs : List Nat} {S : Type} {f : Letter → Rel S}

def Similar (M : Machine) (a b : Letter) := a = b ∨ M.one a b

theorem similar_run (m : Model M.rules f) (hl : u.length = v.length) (hp : 2 ≤ u.length)
    (hs : ∀ i (hi : i < u.length), M.Similar u[i] (v[i]'(by omega))) :
    run f u = run f v := by
  induction u generalizing v with
  | nil => simp at hp
  | cons a t ih =>
    cases t with
    | nil => simp at hp
    | cons b t =>
      cases v with
      | nil => simp at hl
      | cons c v =>
        cases v with
        | nil => simp at hl
        | cons d v =>
          have he : f a ⋄ run f (b :: t) = f c ⋄ run f (b :: t) := by
            rcases (show M.Similar a c from hs 0 (by simp)) with rfl | ho
            · rfl
            · exact m.oneR ho _ (by simp)
          rw [run_cons,he,run_cons f c]
          simp only [List.length_cons,Nat.succ.injEq] at hl
          by_cases h : t = []
          · have hv : v = [] := by simpa [h] using hl.symm
            have hb : M.Similar b d := hs 1 (by simp)
            subst t v
            simp only [run_cons,run_nil,seq_eq]
            rcases hb with rfl | ho
            · rfl
            · exact m.step (.inr (.inl ⟨ho,rfl⟩))
          · have hh : 0 < t.length := by cases t <;> simp_all <;> omega
            exact congrArg (seqR (f c)) (ih (v := d :: v) (by simp [hl])
              (by simp only [List.length_cons]; omega) (fun i hi => hs (i+1) (by simpa using hi)))

theorem unpad (m : Model M.rules f) (hh : h < M.n) (hl : xs.length = M.n)
    (hx : ∀ t ∈ xs, t < M.cap) :
    run f (plain h 0 xs) = run f (M.code (unpack h xs)) := by
  have hn := M.big
  apply similar_run m (by simp [hl]) (by simp [hl]; omega)
  intro k hk
  have hkn : k < M.n := by simpa [hl] using hk
  unfold code
  rw [plain_at,plain_at,M.values_at _ hkn,Nat.zero_add]
  change M.Similar (idle h k _) (idle h k (payload (unpack h xs) k))
  unfold payload
  split
  · next hi =>
    left
    unfold unpack
    rw [digit_pack]
    have hi' : 1 + (k-1) = k := by omega
    simp only [hi',List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : k < xs.length),
      Option.getD_some]
  · next hi =>
    right
    exact ⟨M.good_idle.mpr ⟨hh,hkn,hx _ (List.getElem_mem _)⟩,
      M.good_idle.mpr ⟨hh,hkn,M.cap_pos⟩,.inl ⟨rfl,show k = 0 ∨ 13 < k by omega,rfl⟩⟩

theorem flat_decode (m : Model M.rules f) (hy : Border y) (hw : M.Walk (external h 0) w y)
    (hf : Flat w) :
    ∃ t : List Letter, w.length = M.n * t.length ∧ run f w = run f (t.flatMap M.code) := by
  generalize he : w.length = n
  induction n using Nat.strongRecOn generalizing h w with
  | ind n ih =>
    by_cases hz : w = []
    · subst w; exact ⟨[],by simp [← he],rfl⟩
    obtain ⟨ds,v,rfl,hl,hh,hd,hv,hf'⟩ := peel hy hw hf hz
    rw [Nat.zero_add] at hl
    rw [List.length_append,plain_len,hl] at he
    have hn := M.big
    obtain ⟨t,ht,hr⟩ := ih v.length (by omega) hv hf' rfl
    refine ⟨unpack h ds :: t,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ]; omega
    · rw [List.flatMap_cons,run_app,run_app,unpad m hh hl hd,hr]

theorem decode (m : Model M.rules f) (w : List Letter) (hc : M.closed w)
    (nz : run f w ≠ bot) :
    ∃ t : List Letter, w.length = M.n * t.length ∧ run f w = run f (t.flatMap M.code) := by
  obtain ⟨_,y,hw,⟨h,rfl⟩,hy⟩ := hc
  obtain ⟨v,hv,hf,h1,h2⟩ := flatten m hy hw nz
  obtain ⟨t,ht,hr⟩ := flat_decode m hy hv hf
  exact ⟨t,h1.trans ht,h2.trans hr⟩

end SQ.Machine
