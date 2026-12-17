import Square.Lower

namespace SQ

def Flat (v : List Letter) : Prop := ∀ a ∈ v, a.tag = 0

@[simp] theorem flat_app (u v : List Letter) : Flat (u ++ v) ↔ Flat u ∧ Flat v := by
  simp [Flat,or_imp,forall_and]

namespace Machine
variable {M : Machine} {x y : Port} {u v w : List Letter} {a : Letter}
  {h j i b q e : Nat} {xs : List Nat} {S : Type} {f : Letter → Rel S}
  {ds : List Data}

theorem after_eq (h : Nat) (hj : j < M.last) :
    M.after h j = external (M.second h (j+1)) ((j+1) % M.n) := by
  rw [after,ite_eq_right (by omega),M.next_eq hj]; rfl

theorem dst_cell (h t : Nat) (hj : j ≤ M.last) :
    M.dst (M.atCell h j t) = M.after h j := by
  have hn := M.big
  change M.following (M.second h j) (j % M.n) = _
  unfold following second
  by_cases hlt : j < M.n
  · rw [ite_eq_left hlt,Nat.mod_eq_of_lt hlt,after_eq h (by unfold last; omega)]
    by_cases hz : j = M.n-1
    · have he : j+1 = M.n := by omega
      rw [ite_eq_left hz,he,Nat.mod_self,second,ite_eq_right (by omega)]
    · rw [ite_eq_right hz,M.next_eq (by unfold last; omega),
        Nat.mod_eq_of_lt (by omega),second,ite_eq_left (by omega)]
  · have e : j % M.n = j-M.n := by
      unfold last at hj
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_right hlt,e]
    by_cases hz : j = M.last
    · have he : j-M.n = M.n-1 := by unfold last at hz; omega
      rw [he,ite_eq_left rfl,after,ite_eq_left hz]
    · have hf : j-M.n ≠ M.n-1 := by unfold last at hz hj; omega
      have hh : (j+1) % M.n = j-M.n+1 := by
        unfold last at hz hj
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
        omega
      rw [ite_eq_right hf,M.next_eq (by unfold last at *; omega),
        after_eq h (by omega),hh,second,ite_eq_right (by omega)]

theorem clean_walk (hh : h < M.n) (b : Nat) (hd : fit M ds) (hl : ds.length ≤ M.last) :
    M.Walk (external h 0) (M.clean h b ds) (M.after h ds.length) := by
  induction ds using snocInd with
  | nil =>
    rw [clean_nil]
    have he : M.dst (idle h 0 0) = M.after h 0 := by
      simpa [atCell,second,M.pos] using M.dst_cell h 0 (Nat.zero_le _)
    exact .cons (M.good_idle.mpr ⟨hh,M.pos,M.cap_pos⟩) (he.symm ▸ Walk.nil _)
  | append_singleton ds t ih =>
    simp only [fit_app,fit_cons,fit_nil,and_true] at hd
    simp only [List.length_append,List.length_singleton] at hl ⊢
    rw [clean_snoc]
    apply (ih hd.1 (by omega)).join
    rw [after_eq h (show ds.length < M.last from hl)]
    have ht := dst_cell (M := M) h (t.side b) hl
    exact .cons (M.good_idle.mpr ⟨second_lt hh _,Nat.mod_lt _ M.pos,Data.side_lt hd.2 _⟩)
      (ht.symm ▸ Walk.nil _)

theorem clean_flat (M : Machine) (h b : Nat) (ds : List Data) : Flat (M.clean h b ds) := by
  have H (i : Nat) (x : List Nat) : Flat (M.line h i x) := by
    induction x generalizing i with
    | nil => simp [line,Flat]
    | cons a t ih => exact List.forall_mem_cons.mpr ⟨rfl,ih _⟩
  exact H _ _

theorem fromRight (hg : M.good a) (hs : src a = ⟨2,h,j⟩) :
    ∃ d, a = M.right h j d ∧ d.ok M := by
  have H : ∀ l k, entry l k ≠ (⟨2,h,j⟩ : Port) := by
    intro l k
    unfold entry
    split <;> simp [external]
  revert hs
  apply M.casesGood hg
  · intro l k a _ _ _ e; cases e
  · intro l k d _ _ _ e; exact False.elim (H _ _ e)
  · intro l k d _ _ _ hd e
    change Port.mk 2 l k = Port.mk 2 h j at e
    cases e
    exact ⟨d,rfl,hd⟩
  · intro l k d _ _ _ e; exact False.elim (H _ _ e)
  · intro l k b q e r _ _ _ _ _ _ he; exact False.elim (H _ _ he)

theorem parseR (hy : Border y) (hj : j ≤ M.last) (hw : M.Walk (M.leave h j) w y) :
    ∃ t v, w = M.rhs h j t ++ v ∧ fit M t ∧ j+t.length = M.last ∧
      M.Walk (external (M.inc (M.inc h)) 0) v y := by
  induction w generalizing j with
  | nil =>
    have he := hw.empty
    have hj' : j = M.last := by
      obtain ⟨z,rfl⟩ := hy
      unfold leave at he
      split at he
      · assumption
      · cases he
    rw [leave,ite_eq_left hj'] at hw
    exact ⟨[],[],rfl,fit_nil,by simpa using hj',hw⟩
  | cons a w ih =>
    by_cases hj' : j = M.last
    · rw [leave,ite_eq_left hj'] at hw
      exact ⟨[],_,rfl,fit_nil,by simpa using hj',hw⟩
    obtain ⟨hs,hg,ht⟩ := hw.first
    rw [leave,ite_eq_right hj',M.next_eq (by omega)] at hs
    obtain ⟨d,rfl,hd⟩ := fromRight hg hs.symm
    obtain ⟨t,v,rfl,hf,hl,hv⟩ := ih (j := j+1) (by omega) ht
    exact ⟨d :: t,v,by rw [rhs_cons]; rfl, (fit_cons _ _).mpr ⟨hd,hf⟩,
      by simp only [List.length_cons]; omega,hv⟩

theorem entry_eq (hs : entry h i = entry j b) : h = j ∧ i = b := by
  unfold entry at hs
  split at hs <;> split at hs <;> simp_all [external]

theorem fromLeft (hg : M.good a) (hs : src a = entry h j) (ht : a.tag ≠ 0) :
    (∃ d, a = M.left h j d ∧ d.ok M ∧ j < M.last) ∨
    (∃ b, a = M.cursor h j b ∧ b < 3) ∨
    (∃ b q e r, a = M.head h j b q e r ∧ b < 3 ∧ q < M.n ∧ e < 2 ∧ M.bounded r) := by
  revert hs ht
  apply M.casesGood hg
  · intro _ _ _ _ _ _ _ ht; exact False.elim (ht rfl)
  · intro l k d _ hj hd he _
    obtain ⟨rfl,rfl⟩ := entry_eq (h := l) (i := k) he
    exact .inl ⟨d,rfl,hd,hj⟩
  · intro l k d _ _ _ _ he _
    change (⟨2,l,k⟩ : Port) = entry h j at he
    unfold entry at he
    split at he <;> cases he
  · intro l k b _ _ hb he _
    obtain ⟨rfl,rfl⟩ := entry_eq (h := l) (i := k) he
    exact .inr (.inl ⟨b,rfl,hb⟩)
  · intro l k b q e r _ _ hb hq he hr hs _
    obtain ⟨rfl,rfl⟩ := entry_eq (h := l) (i := k) hs
    exact .inr (.inr ⟨b,q,e,r,rfl,hb,hq,he,hr⟩)

theorem parseL (hy : Border y) (hw : M.Walk (entry h j) w y)
    (hn : j = 0 → ∃ a v, w = a :: v ∧ a.tag ≠ 0) :
    ∃ u v, w = wing (M.left h) j u ++ v ∧ fit M u ∧ j+u.length ≤ M.last ∧
      ((∃ b t, v = M.cursor h (j+u.length) b :: t ∧ b < 3 ∧ M.Walk (M.after h (j+u.length)) t y) ∨
       (∃ b q e r z t, v = M.head h (j+u.length) b q e r :: (M.rhs h (j+u.length) z ++ t) ∧
         b < 3 ∧ q < M.n ∧ e < 2 ∧ M.bounded r ∧ fit M z ∧ j+u.length+z.length = M.last ∧
         M.Walk (external (M.inc (M.inc h)) 0) t y)) := by
  induction w generalizing j with
  | nil =>
    obtain ⟨l,rfl⟩ := hy
    have he := hw.empty
    unfold entry at he
    split at he
    · next hz => obtain ⟨a,v,he',_⟩ := hn hz; cases he'
    · cases he
  | cons a w ih =>
    obtain ⟨hs,hg,hw'⟩ := hw.first
    have ht : a.tag ≠ 0 := by
      by_cases hz : j = 0
      · obtain ⟨u,v,e,ht⟩ := hn hz
        cases e
        exact ht
      · rw [entry,ite_eq_right hz] at hs
        intro he
        rw [src,ite_eq_left he] at hs
        cases hs
    rcases fromLeft hg hs.symm ht with ⟨d,rfl,hd,hj⟩ | ⟨b,rfl,hb⟩ | ⟨b,q,e,r,rfl,hb,hq,he,hr⟩
    · change M.Walk ⟨1,h,M.next j⟩ w y at hw'
      have hn' : M.Walk (entry h (j+1)) w y := by
        rw [entry,ite_eq_right (by omega),← M.next_eq hj]
        exact hw'
      obtain ⟨u,v,rfl,hf,hl,hor⟩ := ih hn' (by intro h; omega)
      refine ⟨d :: u,v,rfl,(fit_cons _ _).mpr ⟨hd,hf⟩,?_,?_⟩
      · simp only [List.length_cons]; omega
      · rw [List.length_cons,show j+(u.length+1) = j+1+u.length by omega]; exact hor
    · exact ⟨[],_,rfl,fit_nil,(M.good_a.mp hg).2.1,.inl ⟨b,w,rfl,hb,hw'⟩⟩
    · have hj := (M.good_f.mp hg).2.1
      obtain ⟨z,t,rfl,hz,hl,hw''⟩ := parseR (h := h) hy hj hw'
      exact ⟨[],_,rfl,fit_nil,hj,.inr ⟨b,q,e,r,z,t,rfl,hb,hq,he,hr,hz,hl,hw''⟩⟩

end Machine
end SQ
