import Square.Flight

namespace SQ.Machine

variable {M : Machine} {x y : Port} {u : List Letter} {a b c d : Letter}
  {h j : Nat} {xs : List Nat} {S : Type} {f : Letter → Rel S}

theorem Walk.all (H : M.Walk x u y) : ∀ t ∈ u, M.good t := by
  induction H with
  | nil => simp
  | cons ha _ ih => simp only [List.forall_mem_cons]; exact ⟨ha,ih⟩

theorem Walk.plain_info (H : M.Walk x (plain h 0 xs) y) (hx : xs.length = M.n) :
    x = external h 0 ∧ y = external (M.inc h) 0 ∧ h < M.n ∧ (∀ t ∈ xs, t < M.cap) := by
  have hn := M.big
  have hp : xs ≠ [] := by intro he; simp [he] at hx; omega
  have he : x = external h 0 ∧ h < M.n := by
    cases xs with
    | nil => contradiction
    | cons a t =>
      exact ⟨H.first.1,(M.good_idle.mp H.first.2.1).1⟩
  refine ⟨he.1,?_,he.2,?_⟩
  · obtain ⟨v,a,rfl⟩ := unsnoc hp
    rw [plain_app,plain,plain] at H
    obtain ⟨_,_,Ht⟩ := H.cut
    have e := Ht.first.2.2.empty.symm
    rw [e]
    change M.following h (0+v.length) = _
    simp only [List.length_append,List.length_singleton] at hx
    rw [following,ite_eq_left (by omega)]
  · intro t ht
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp ht
    obtain ⟨hk',rfl⟩ := List.getElem?_eq_some_iff.mp hk
    have hv : k < (plain h 0 xs).length := by simpa using hk'
    have hG := H.all _ (List.getElem_mem hv)
    rw [plain_at] at hG
    exact (M.good_idle.mp hG).2.2

theorem Walk.code_info (H : M.Walk x (M.code a) y) :
    x = external a.p 0 ∧ y = external (M.inc a.p) 0 ∧ M.small a := by
  have hn := M.big
  obtain ⟨ha,hb,hc,hd⟩ := Walk.plain_info (xs := M.values a) H (M.values_len _)
  refine ⟨ha,hb,hc,fun i => ?_⟩
  have hi : 1+i.val < M.n := by omega
  have e : payload a (1+i.val) ∈ M.values a :=
    List.mem_map.mpr ⟨_,List.mem_range.mpr hi,rfl⟩
  exact hd _ (by rw [payload_slot] at e; exact e)

theorem code_pair_info (m : Model M.rules f)
    (nz : run f (M.code a) ⋄ run f (M.code b) ≠ bot) :
    M.small a ∧ M.small b ∧ b.p = M.inc a.p := by
  rw [← run_app] at nz
  have hn := M.big
  obtain ⟨x,y,H⟩ := run_walk m nz (by simp; omega)
  obtain ⟨_,H1,H2⟩ := H.cut
  obtain ⟨_,he,ha⟩ := H1.code_info
  obtain ⟨hg,_,hb⟩ := H2.code_info
  exact ⟨ha,hb,congrArg Port.h (hg.symm.trans he)⟩

theorem small_one (H : M.one a c) :
    a.p = c.p ∧ (M.small a ↔ M.small c) := by
  obtain ⟨ha,hc,H⟩ := H
  refine ⟨?_,iff_of_true (M.good_small ha) (M.good_small hc)⟩
  rcases H with ⟨ht,_,he⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,_,h2⟩ | ⟨h1,_,h2⟩ | ⟨h1,h2⟩
  · have hi : a = idle a.h a.j a.d.x := by
      rcases ha.2 with g | g | g | g | g
      · exact g.2.2.2
      all_goals have := g.1; omega
    exact (congrArg Letter.p hi).trans (congrArg Letter.p he).symm
  · exact (congrArg Letter.p h1).trans ((Nat.zero_mod _).symm.trans (congrArg Letter.p h2).symm)
  all_goals exact (congrArg Letter.p h1).trans (congrArg Letter.p h2).symm

theorem small_step (H : M.rules.step a b c d) :
    a.p = c.p ∧ b.p = d.p ∧ (M.small a ↔ M.small c) ∧ (M.small b ↔ M.small d) := by
  rcases H with ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨ha,hb,hc,hd,h⟩
  · exact ⟨(small_one h).1,rfl,(small_one h).2,Iff.rfl⟩
  · exact ⟨rfl,(small_one h).1,Iff.rfl,(small_one h).2⟩
  refine ⟨?_,?_,iff_of_true (M.good_small ha) (M.good_small hc),
    iff_of_true (M.good_small hb) (M.good_small hd)⟩
  · rcases h with ⟨h1,_,_,h2,_⟩ | ⟨h1,_,h2,_⟩ <;>
      exact (congrArg Letter.p h1).trans (congrArg Letter.p h2).symm
  · rcases h with ⟨_,_,h1,_,h2⟩ | ⟨_,h1,_,h2⟩ <;>
      exact (congrArg Letter.p h1).trans (congrArg Letter.p h2).symm

theorem lower (exactM : Exact M) (m : Model M.rules f) :
    Model M.rules (fun a => run f (M.code a)) where
  stop := by
    intro a b h
    apply Classical.byContradiction
    intro hn
    obtain ⟨ha,hb,hp⟩ := code_pair_info m hn
    obtain ⟨ds,hl,hd,done,h1,_⟩ :=
      realize M exactM ha hb ha hb hp rfl hp (k := 0) (.inl ⟨rfl,h⟩)
    have hC := completed m ha.1 (b := 0) (by decide) hl hd done
    have hA := commit_ban m a.p hl
    have he : M.clean a.p 0 ds = M.clean a.p 1 ds := rfl
    rw [he,h1,run_app] at hC
    exact hn (hC.symm.trans hA)
  step := by
    intro a b c d h
    obtain ⟨p,q,u,v⟩ := small_step h
    by_cases valid : M.small a ∧ M.small b ∧ b.p = M.inc a.p
    · obtain ⟨ha,hb,hp⟩ := valid
      obtain ⟨ds,hl,hd,done,h1,h2⟩ := M.realize exactM ha hb (u.mp ha) (v.mp hb)
        hp p.symm (q.symm.trans hp) (k := 1) (.inr ⟨rfl,h⟩)
      have hA := completed m ha.1 (b := 1) (by decide) hl hd done
      have hB := completed m ha.1 (b := 2) (by decide) hl hd done
      rw [h1,run_app] at hA
      rw [h2,run_app] at hB
      exact hA.symm.trans ((commit m ha.1 hl).trans hB)
    · have h1 : run f (M.code a) ⋄ run f (M.code b) = bot :=
        Classical.byContradiction (fun h => valid (code_pair_info m h))
      have h2 : run f (M.code c) ⋄ run f (M.code d) = bot := by
        apply Classical.byContradiction
        intro hn
        obtain ⟨hc,hd,he⟩ := code_pair_info m hn
        exact valid ⟨u.mpr hc,v.mpr hd, by rw [p,q,he]⟩
      exact h1.trans h2.symm

end SQ.Machine
