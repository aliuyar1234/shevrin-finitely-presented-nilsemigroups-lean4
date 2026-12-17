import Square.Parse

namespace SQ.Machine
variable {M : Machine} {x y : Port} {u v w : List Letter} {a : Letter}
  {h j i b q e : Nat} {xs : List Nat} {S : Type} {f : Letter → Rel S}

theorem front_flat (m : Model M.rules f) (hy : Border y)
    (hw : M.Walk (external h j) (a :: w) y) (nz : run f (a :: w) ≠ bot) :
    ∃ t v g k, t ≠ [] ∧ t.length + v.length = (a :: w).length ∧
      Flat t ∧ M.Walk (external h j) t (external g k) ∧ M.Walk (external g k) v y ∧
      run f (a :: w) = run f t ⋄ run f v := by
  obtain ⟨hs,hg,hw'⟩ := hw.first
  by_cases ht : a.tag = 0
  · have hi : a = idle a.h a.j a.d.x := by
      rcases hg.2 with H | H | H | H | H
      · exact H.2.2.2
      all_goals have := H.1; omega
    have H : ∃ g k, M.dst a = external g k := by
      rw [dst,ite_eq_left ht,following]
      split <;> exact ⟨_,_,rfl⟩
    obtain ⟨g,k,he⟩ := H
    rw [he] at hw'
    exact ⟨[a],w,g,k,by simp,by simp [Nat.add_comm],
      by simp [Flat,ht],hs.symm ▸ Walk.cons hg (he.symm ▸ .nil _),hw',by simp⟩
  have he : a.h = h ∧ j = 0 := by
    unfold src at hs
    rw [ite_eq_right ht] at hs
    split at hs
    · cases hs
    · unfold entry at hs
      split at hs
      · simp only [external,Port.mk.injEq] at hs; exact ⟨hs.2.1.symm,hs.2.2⟩
      · cases hs
  have hh : h < M.n := he.1 ▸ hg.1
  obtain ⟨_,rfl⟩ := he
  have hentry : M.Walk (entry h 0) (a :: w) y := hw
  obtain ⟨p,v,hp,hd,hl,hor⟩ := parseL hy hentry (fun _ => ⟨a,w,rfl,ht⟩)
  simp only [Nat.zero_add] at hl hor
  change a :: w = M.lhs h p ++ v at hp
  rcases hor with ⟨b,t,rfl,hb,hv⟩ | ⟨b,q,e,r,z,t,rfl,hb,hq,he,hr,hz,hlen,hv⟩
  · have hex : ∃ g k, M.after h p.length = external g k := by
      rw [after]
      split <;> exact ⟨_,_,rfl⟩
    obtain ⟨g,k,hgk⟩ := hex
    have hc := clean_walk hh b hd hl
    rw [hgk] at hc hv
    refine ⟨M.clean h b p,t,g,k,?_,?_,M.clean_flat _ _ _,hc,hv,?_⟩
    · exact List.ne_nil_of_length_pos (by simp)
    · rw [hp,clean_len,List.length_append,lhs_len,List.length_cons]; omega
    · rw [hp,run_app,run_cons,← assoc]
      by_cases hp' : p = []
      · subst p
        have hne : t ≠ [] := by
          intro h
          subst t
          obtain ⟨l,rfl⟩ := hy
          have h1 := hgk.trans hv.empty
          rw [List.length_nil,after_eq _ M.last_pos] at h1
          have hi : 1 % M.n = 1 := Nat.mod_eq_of_lt (by have := M.big; omega)
          simp [external,hi] at h1
        rw [clean_nil,run_cons,run_nil,seq_eq]
        change (Eq ⋄ f (M.cursor h 0 b)) ⋄ run f t = _
        rw [eq_seq]
        exact (m.oneR (launch hh hb) t hne).symm
      · rw [acquire_all m hh hb hd hl hp']
  · let block := M.clean h b (p ++ z)
    have hlen' : (p ++ z).length = M.last := by rw [List.length_append,hlen]
    have hfit : fit M (p ++ z) := (SQ.fit_app _ _).mpr ⟨hd,hz⟩
    have hc := clean_walk hh b hfit (Nat.le_of_eq hlen')
    rw [hlen',after,ite_eq_left rfl] at hc
    have hrun : run f (a :: w) = M.frame f h b q e p z r ⋄ run f t := by
      rw [hp,frame]; simp
    have hne : M.frame f h b q e p z r ≠ bot := by
      intro hx
      exact nz (by rw [hrun,hx,bot_seq])
    refine ⟨block,t,_,_,List.ne_nil_of_length_pos (by simp [block]),?_,
      M.clean_flat _ _ _,hc,hv,?_⟩
    · rw [hp]; simp only [block,clean_len,List.length_append,lhs_len,List.length_cons,rhs_len]; omega
    · rw [hrun,release m hh hb hq he hr hlen' hfit hne]

theorem flatten (m : Model M.rules f) (hy : Border y) (hw : M.Walk (external h j) w y)
    (nz : run f w ≠ bot) :
    ∃ v, M.Walk (external h j) v y ∧ Flat v ∧ w.length = v.length ∧ run f w = run f v := by
  generalize he : w.length = n
  induction n using Nat.strongRecOn generalizing h j w with
  | ind n ih =>
    cases w with
    | nil => exact ⟨[],hw,by simp [Flat],he.symm,rfl⟩
    | cons a w =>
      obtain ⟨t,v,g,k,ht,hl,hf,h1,h2,hr⟩ := front_flat m hy hw nz
      have hpos : 0 < t.length := by cases t <;> simp_all
      have hv : run f v ≠ bot := fun h => nz (by rw [hr,h,seq_bot])
      obtain ⟨v',h3,h4,h5,h6⟩ := ih v.length (by omega) h2 hv rfl
      refine ⟨t ++ v',h1.join h3,(flat_app _ _).mpr ⟨hf,h4⟩,?_,?_⟩
      · rw [List.length_append]; omega
      · rw [run_app,hr,h6]

theorem peel (hy : Border y) (hw : M.Walk (external h j) w y) (hf : Flat w) (hn : w ≠ []) :
    ∃ xs : List Nat, ∃ t, w = plain h j xs ++ t ∧ j+xs.length = M.n ∧ h < M.n ∧
      (∀ a ∈ xs, a < M.cap) ∧ M.Walk (external (M.inc h) 0) t y ∧ Flat t := by
  induction w generalizing j with
  | nil => contradiction
  | cons a w ih =>
    obtain ⟨hs,hg,hw'⟩ := hw.first
    have ht := hf a List.mem_cons_self
    have hi : a = idle a.h a.j a.d.x := by
      rcases hg.2 with H | H | H | H | H
      · exact H.2.2.2
      all_goals have := H.1; omega
    rw [src,ite_eq_left ht] at hs
    have hh := congrArg Port.h hs
    have hj := congrArg Port.j hs
    change h = a.h at hh
    change j = a.j at hj
    subst h j
    have ha := M.good_idle.mp (hi ▸ hg)
    have hfw : Flat w := fun b hb => hf b (List.mem_cons_of_mem _ hb)
    rw [dst,ite_eq_left ht,following] at hw'
    by_cases hz : a.j = M.n-1
    · rw [ite_eq_left hz] at hw'
      refine ⟨[a.d.x],w,?_,by simp; have := M.big; omega,ha.1,
        List.forall_mem_cons.mpr ⟨ha.2.2,by simp⟩,hw',hfw⟩
      exact congrArg (fun x => x :: w) hi
    · have hlt : a.j < M.last := by have := ha.2.1;unfold last; omega
      rw [ite_eq_right hz,M.next_eq hlt] at hw'
      have hne : w ≠ [] := by
        intro he
        subst w
        obtain ⟨l,rfl⟩ := hy
        have e := hw'.empty
        cases e
      obtain ⟨xs,t,he,hl,hh,hx,hv,hft⟩ := ih hw' hfw hne
      refine ⟨a.d.x :: xs,t,?_,?_,hh,List.forall_mem_cons.mpr ⟨ha.2.2,hx⟩,hv,hft⟩
      · rw [plain,List.cons_append]
        rw [he]; exact congrArg (fun x => x :: _) hi
      · rw [List.length_cons]; omega

end SQ.Machine
