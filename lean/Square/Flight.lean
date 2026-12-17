import Square.Wings

namespace SQ.Machine
variable {S : Type} {M : Machine} {f : Letter → Rel S}
variable {h j b q e : Nat} {t : Data} {r : Reg} {u v ds : List Data}

def endpoint (M : Machine) (f : Letter → Rel S) (h b q e : Nat) (ds : List Data) : Rel S :=
  run f (M.lhs h ds) ⋄ f (M.head h M.last b q e (M.initial h (kind b) q))

def frame (M : Machine) (f : Letter → Rel S) (h b q e : Nat)
    (u v : List Data) (r : Reg) : Rel S :=
  run f (M.lhs h u) ⋄ f (M.head h u.length b q e r) ⋄ run f (M.rhs h u.length v)

theorem shift (m : Model M.rules f) (hh : h < M.n) (hb : b < 3)
    (hq : q < M.n) (he : e < 2) (hr : M.bounded r)
    (ht : t.ok M) (hj : u.length < M.last) :
    M.frame f h b q e u (t :: v) r =
      M.frame f h b q e (u ++ [t]) v (M.update q u.length t r) := by
  have H := m.pair (slide hh hb hj ht hq he
    (M.update_ok (q := q) (i := u.length) ht hr))
  rw [undo] at H
  unfold frame
  rw [rhs_cons,run_cons,lhs_snoc,run_app,run_cons,run_nil,seq_eq,List.length_append]
  simp only [List.length_cons,List.length_nil,assoc]
  rw [← assoc (f (M.left _ _ _)) _ _,H,assoc]

theorem fly (m : Model M.rules f) (hh : h < M.n) (hb : b < 3)
    (hq : q < M.n) (he : e < 2) (hr : M.bounded r)
    (hl : (u ++ v).length = M.last) (hv : fit M v) :
    (r = M.scan h (kind b) q u.length v →
      M.frame f h b q e u v r = M.endpoint f h b q e (u ++ v)) ∧
    (r ≠ M.scan h (kind b) q u.length v → M.frame f h b q e u v r = bot) := by
  induction v generalizing u r with
  | nil =>
    rw [List.append_nil] at hl ⊢
    simp only [frame,rhs,wing,run_nil,seq_eq,hl,scan,endpoint]
    constructor
    · intro he; rw [he]
    · intro hne
      exact m.banL ⟨rfl,.inl ⟨rfl,hne⟩⟩ _ (M.lhs_ne h hl)
  | cons t v ih =>
    obtain ⟨ht,hv'⟩ := (fit_cons _ _).mp hv
    have hj : u.length < M.last := by simp only [List.length_append,List.length_cons] at hl; omega
    have ht' : (u ++ [t] ++ v).length = M.last := by simpa using hl
    have H := ih (M.update_ok (q := q) (i := u.length) ht hr) ht' hv'
    rw [shift m hh hb hq he hr ht hj,scan]
    rw [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append] at H
    constructor
    · intro h
      apply H.1
      rw [h,undo]
    · intro h
      apply H.2
      intro h'
      apply h
      rw [← h',undo]

theorem finish_left (m : Model M.rules f) (hh : h < M.n) (hb : b < 3)
    (hq : q < M.n) (he : e < 2) (hl : ds.length = M.last) (hd : fit M ds) :
    f (M.head h 0 b q e (M.scan h (kind b) q 0 ds)) ⋄ run f (M.rhs h 0 ds) =
      M.endpoint f h b q e ds := by
  have H := (fly m hh hb hq he (M.scan_ok hh (kind_lt b) q 0 ds hd)
    (u := []) hl hd).1 rfl
  simpa [frame,lhs,wing] using H

theorem turn_check (m : Model M.rules f) (hh : h < M.n) (hb : b < 3)
    (hq : q < M.n) (hl : ds.length = M.last) (hd : fit M ds)
    (hp : M.passes h (kind b) ds q) :
    M.endpoint f h b q 1 ds = M.endpoint f h b q 0 ds := by
  rw [← finish_left m hh hb hq (by decide : 1 < 2) hl hd,
    ← finish_left m hh hb hq (by decide : 0 < 2) hl hd]
  symm
  have hr := M.scan_ok hh (kind_lt b) q 0 ds hd
  exact m.oneR ⟨M.good_f.mpr ⟨hh,Nat.zero_le _,hb,hq,by decide,hr⟩,
    M.good_f.mpr ⟨hh,Nat.zero_le _,hb,hq,by decide,hr⟩,
    .inr (.inr (.inr (.inl ⟨rfl,hp,rfl⟩)))⟩ _ (M.rhs_ne h hl)

theorem turn_bad (m : Model M.rules f) (hh : h < M.n) (hb : b < 3)
    (hq : q < M.n) (hl : ds.length = M.last) (hd : fit M ds)
    (hp : ¬ M.passes h (kind b) ds q) :
    M.endpoint f h b q 1 ds = bot := by
  rw [← finish_left m hh hb hq (by decide : 1 < 2) hl hd]
  exact m.banR (a := M.head h 0 b q 1 (M.scan h (kind b) q 0 ds)) ⟨rfl,.inr (.inl ⟨rfl,rfl,hp⟩)⟩ _ (M.rhs_ne h hl)

theorem first_gate (m : Model M.rules f) (hh : h < M.n) (hb : b < 3)
    (hl : ds.length = M.last) (hd : fit M ds) :
    M.endpoint f h b 0 0 ds = run f (M.clean h b ds) := by
  have hn : ds ≠ [] := List.ne_nil_of_length_pos (hl.symm ▸ M.last_pos)
  rw [← acquire_all m hh hb hd (Nat.le_of_eq hl) hn,hl,endpoint]
  symm
  exact m.oneL ⟨M.good_a.mpr ⟨hh,Nat.le_refl _,hb⟩,
    M.good_f.mpr ⟨hh,Nat.le_refl _,hb,M.pos,by decide,M.initial_ok hh (kind_lt b) 0⟩,
    .inr (.inr (.inl ⟨rfl,rfl⟩))⟩ _ (M.lhs_ne h hl)

theorem next_gate (m : Model M.rules f) (hh : h < M.n) (hb : b < 3)
    (hl : ds.length = M.last) (hq : q+1 < M.n) :
    M.endpoint f h b (q+1) 0 ds = M.endpoint f h b q 1 ds := by
  have he : M.next q = q+1 := M.next_eq (by unfold last; omega)
  symm
  unfold endpoint
  apply m.oneL _ _ (M.lhs_ne h hl)
  refine ⟨M.good_f.mpr ⟨hh,Nat.le_refl _,hb,by omega,by decide,M.initial_ok hh (kind_lt b) _⟩,
    M.good_f.mpr ⟨hh,Nat.le_refl _,hb,hq,by decide,M.initial_ok hh (kind_lt b) _⟩,
    .inr (.inr (.inr (.inr (.inl ⟨rfl,?_,?_⟩))))⟩
  · change q < M.n-1; omega
  · simp only [head,he]

theorem commit (m : Model M.rules f) (hh : h < M.n) (hl : ds.length = M.last) :
    M.endpoint f h 1 (M.n-1) 1 ds = M.endpoint f h 2 (M.n-1) 1 ds := by
  have hn := M.big
  unfold endpoint
  exact m.oneL ⟨M.good_f.mpr ⟨hh,Nat.le_refl _,by decide,by omega,by decide,
    M.initial_ok hh (kind_lt 1) _⟩,
    M.good_f.mpr ⟨hh,Nat.le_refl _,by decide,by omega,by decide,M.initial_ok hh (kind_lt 2) _⟩,
    .inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))⟩ _ (M.lhs_ne h hl)

theorem commit_ban (m : Model M.rules f) (h : Nat) (hl : ds.length = M.last) :
    M.endpoint f h 0 (M.n-1) 1 ds = bot := by
  unfold endpoint
  exact m.banL ⟨rfl,.inr (.inr ⟨rfl,rfl,rfl,rfl⟩)⟩ _ (M.lhs_ne h hl)

theorem arrived (m : Model M.rules f) (hh : h < M.n) (hb : b < 3)
    (hl : ds.length = M.last) (hd : fit M ds) (hq : q < M.n) :
    (M.done h (kind b) ds q → M.endpoint f h b q 0 ds = run f (M.clean h b ds)) ∧
    (¬ M.done h (kind b) ds q → M.endpoint f h b q 0 ds = bot) := by
  classical
  induction q with
  | zero =>
    exact ⟨fun _ => first_gate m hh hb hl hd,fun e => False.elim (e (fun _ hx => by omega))⟩
  | succ q ih =>
    have hq' : q < M.n := by omega
    rw [next_gate m hh hb hl hq,done_succ]
    by_cases hp : M.passes h (kind b) ds q
    · rw [turn_check m hh hb hq' hl hd hp]
      simpa only [hp,and_true] using ih hq'
    · exact ⟨fun h => False.elim (hp h.2),fun _ => turn_bad m hh hb hq' hl hd hp⟩

theorem completed (m : Model M.rules f) (hh : h < M.n) (hb : b < 3)
    (hl : ds.length = M.last) (hd : fit M ds)
    (all : M.done h (kind b) ds M.n) :
    M.endpoint f h b (M.n-1) 1 ds = run f (M.clean h b ds) := by
  have hq : M.n-1 < M.n := by have := M.big; omega
  rw [turn_check m hh hb hq hl hd (all _ hq)]
  exact (arrived m hh hb hl hd hq).1 (fun i hi => all i (by omega))

theorem release (m : Model M.rules f) (hh : h < M.n) (hb : b < 3)
    (hq : q < M.n) (he : e < 2) (hr : M.bounded r)
    (hl : (u ++ v).length = M.last) (hd : fit M (u ++ v))
    (nz : M.frame f h b q e u v r ≠ bot) :
    M.frame f h b q e u v r = run f (M.clean h b (u ++ v)) := by
  have H := fly m hh hb hq he hr hl ((fit_app u v).mp hd).2
  have hr' := Classical.byContradiction (fun h => nz (H.2 h))
  have hs : M.endpoint f h b q e (u ++ v) = M.endpoint f h b q 0 (u ++ v) := by
    by_cases h0 : e = 0
    · rw [h0]
    · have h1 : e = 1 := by omega
      subst e
      apply turn_check m hh hb hq hl hd
      exact Classical.byContradiction (fun hp => nz ((H.1 hr').trans (turn_bad m hh hb hq hl hd hp)))
  have ha := arrived m hh hb hl hd hq
  have hdone := Classical.byContradiction (fun h => nz ((H.1 hr').trans (hs.trans (ha.2 h))))
  exact (H.1 hr').trans (hs.trans (ha.1 hdone))

end SQ.Machine
