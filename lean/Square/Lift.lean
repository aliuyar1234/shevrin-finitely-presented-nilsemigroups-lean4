import Square.Realize

namespace SQ.Machine
open State

variable {S : Type} {M : Machine} {f : Letter → Rel S}
  {h j i b q e : Nat} {xs : List Nat} {ds u v : List Data} {x y : State S}
  {r : Reg} {a a' c d : Letter}

theorem safe (exactM : Exact M) (m : Model M.rules f)
    (H : M.inspect f h j b q e r x y) :
    ¬ M.hazard (M.head h j b q e r) := by
  obtain ⟨s,t,u,v,hu,hv,_,_,hr,hd,ht⟩ := H
  have hn := M.big
  change ¬ (4 = 4 ∧ ((j = M.last ∧ r ≠ M.initial h (kind b) q) ∨
    (j = 0 ∧ e = 1 ∧ ¬M.test r) ∨ (j = M.last ∧ e = 1 ∧ q = M.n-1 ∧ b = 0)))
  rintro ⟨_,⟨he,hne⟩ | ⟨rfl,rfl,hne⟩ | ⟨hj,rfl,hq,rfl⟩⟩
  · have hh : v.length = 0 := by omega
    have h0 : v = [] := by simpa using hh
    subst v
    exact hne hr
  · have h0 : u = [] := by simpa using hu
    subst u
    rw [hr] at hne
    exact hne ((M.done_succ _ _ _ _).mp hd).2
  · have he : (u ++ v).length = M.last := by rw [List.length_append]; omega
    rw [show q+1 = M.n by omega] at hd
    rcases M.accept_sound exactM h 0 _ he hd with ⟨_,hstop⟩ | ⟨hei,_⟩
    · have hban : M.value f h 0 (u ++ v) = bot := m.stop hstop
      rw [hban] at ht
      exact ht
    · contradiction

theorem admissible (exactM : Exact M) (m : Model M.rules f) (H : M.liftR f a x y) :
    M.good a ∧ M.port x = src a ∧ M.port y = M.dst a ∧ ¬M.hazard a := by
  have hg : M.good a := by
    apply Classical.byContradiction
    intro hn
    rw [liftR,ite_eq_right hn] at H
    exact H
  refine ⟨hg,?_⟩
  revert H
  apply M.casesGood hg
  · intro l k g hh hj hk H
    rw [M.lift_idle f (M.good_idle.mpr ⟨hh,hj,hk⟩)] at H
    have he := M.store_good_ports f hj H
    exact ⟨he.1,he.2,fun hx => nomatch hx.1⟩
  · intro l k g hh hj hd H
    rw [M.lift_l f (M.good_l.mpr ⟨hh,hj,hd⟩)] at H
    obtain ⟨s,u,rfl,rfl,rfl⟩ := H
    refine ⟨M.port_ls _ _ _,?_,fun hx => nomatch hx.1⟩
    rw [M.port_ls,List.length_append,List.length_singleton]
    change entry _ _ = ⟨1,l,M.next u.length⟩
    rw [entry,ite_eq_right (by omega),M.next_eq hj]
  · intro l k g hh hp hj hd H
    rw [M.lift_r f (M.good_r.mpr ⟨hh,hp,hj,hd⟩)] at H
    obtain ⟨s,v,hl,rfl,rfl⟩ := H
    refine ⟨?_,M.port_rs _ _ hl,fun hx => nomatch hx.1⟩
    change Port.mk 2 l (M.cap-(g :: v).length) = ⟨2,l,k⟩
    rw [List.length_cons]; unfold last at hl; unfold cap; congr 1; omega
  · intro l k b hh hj hb H
    rw [M.lift_c f (M.good_a.mpr ⟨hh,hj,hb⟩)] at H
    obtain ⟨s,u,rfl,rfl,ht,_⟩ := H
    exact ⟨M.port_ls _ _ _,ht,fun hx => nomatch hx.1⟩
  · intro l k b q e r hh hj hb hq he hr H
    rw [M.lift_f f (M.good_f.mpr ⟨hh,hj,hb,hq,he,hr⟩)] at H
    have hne := safe exactM m H
    obtain ⟨s,t,u,v,rfl,hl,rfl,rfl,_⟩ := H
    exact ⟨M.port_ls _ _ _,M.port_rs _ _ hl,hne⟩

theorem valid_one (exactM : Exact M) (m : Model M.rules f) (H : M.one a c) :
    M.liftR f a = M.liftR f c := by
  obtain ⟨ha,hc,H⟩ := H
  rcases H with ⟨ht,hp,he⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,hp,h2⟩ | ⟨h1,hp,h2⟩ | ⟨h1,h2⟩
  · have hi : a = idle a.h a.j a.d.x := by
      rcases ha.2 with g | g | g | g | g
      · exact g.2.2.2
      all_goals have := g.1; omega
    rw [hi] at ha
    rw [he] at hc
    exact (congrArg (M.liftR f) hi).trans ((M.lift_idle f ha).trans
      ((M.store_pad f _ _ hp).trans ((M.lift_idle f hc).symm.trans (congrArg (M.liftR f) he).symm)))
  all_goals
    rw [h1] at ha
    rw [h2] at hc
    refine (congrArg (M.liftR f) h1).trans (Eq.trans ?_ (congrArg (M.liftR f) h2).symm)
  · rw [M.lift_idle f ha,M.lift_c f hc,M.put]
  · rw [M.lift_c f ha,M.lift_f f hc,M.ready]
  · rw [M.lift_f f ha,M.lift_f f hc,M.bounce f _ _ _ _ hp]
  · rw [M.lift_f f ha,M.lift_f f hc,M.next_eq (j := a.q) (by unfold last; omega)]
    exact M.continue_scan _ _ _ _
  · rw [M.lift_f f ha,M.lift_f f hc]
    exact M.flip f exactM m _

theorem valid_two (f : Letter → Rel S) (H : M.two a a' c d) :
    M.liftR f a ⋄ M.liftR f a' = M.liftR f c ⋄ M.liftR f d := by
  obtain ⟨ha,hb,hc,hd,H⟩ := H
  rcases H with ⟨h1,hp,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  all_goals
    rw [h1] at ha
    rw [h2] at hb
    rw [h3] at hc
    rw [h4] at hd
    refine (congr (congrArg seqR (congrArg (M.liftR f) h1)) (congrArg (M.liftR f) h2)).trans
      (Eq.trans ?_ (congr (congrArg seqR (congrArg (M.liftR f) h3)) (congrArg (M.liftR f) h4)).symm)
  · rw [M.lift_c f ha,M.lift_idle f hb,M.lift_l f hc,M.lift_c f hd,M.next_eq hp]
    exact M.put_more f _ _ hp _
  · rw [M.lift_l f ha,M.lift_f f hb,M.lift_f f hc,M.lift_r f hd,M.next_eq (M.good_l.mp ha).2.1]
    exact M.sweep f _ _ _ _ _ _ _

theorem lift_model (exactM : Exact M) (m : Model M.rules f) :
    Model M.rules (M.liftR f) where
  stop := by
    intro a b hb
    apply rel_ext
    intro x y
    refine iff_of_false ?_ id
    rintro ⟨z,hx,hy⟩
    obtain ⟨ha,_,he,h1⟩ := admissible exactM m hx
    obtain ⟨hg,hk,_,h2⟩ := admissible exactM m hy
    rcases hb with g | g | g | g | g
    · exact g ha
    · exact g hg
    · exact g (he.symm.trans hk)
    · exact h1 g
    · exact h2 g
  step := by
    intro a b c d h
    rcases h with ⟨h,rfl⟩ | ⟨h,rfl⟩ | h
    · rw [valid_one exactM m h]
    · rw [valid_one exactM m h]
    · exact valid_two _ h

end SQ.Machine
