import Square.Store

namespace SQ.Machine
open State

variable {S : Type} (M : Machine) (f : Letter → Rel S)
  {h j i b q e : Nat} {xs : List Nat} {ds u v : List Data} {x y : State S}

def holdL (h j : Nat) (d : Data) : Rel (State S) := fun X Y =>
  ∃ (s : S) (u : List Data), u.length = j ∧ X = ls h u s ∧ Y = ls h (u ++ [d]) s

def holdR (h j : Nat) (d : Data) : Rel (State S) := fun X Y =>
  ∃ (s : S) (v : List Data), j+v.length = M.last ∧ X = M.rs h (d :: v) s ∧ Y = M.rs h v s

def collect (h j b : Nat) : Rel (State S) := fun X Y =>
  ∃ (s : S) (u : List Data), u.length = j ∧ X = ls h u s ∧ M.port Y = M.after h j ∧
    run (M.memory f) (M.clean h b u) (.base h [] s) Y

def inspect (h j b q e : Nat) (r : Reg) : Rel (State S) := fun X Y =>
  ∃ (s t : S) (u v : List Data), u.length = j ∧ j+v.length = M.last ∧
    X = ls h u s ∧ Y = M.rs h v t ∧
    r = M.scan h (kind b) q j v ∧ M.done h (kind b) (u ++ v) (q+e) ∧
    M.value f h b (u ++ v) s t

noncomputable def liftR (a : Letter) : Rel (State S) := by
  classical
  exact if M.good a then
      if a.tag = 0 then M.store f a.h a.j a.d.x
      else if a.tag = 1 then holdL a.h a.j a.d
      else if a.tag = 2 then M.holdR a.h a.j a.d
      else if a.tag = 3 then M.collect f a.h a.j a.b
      else M.inspect f a.h a.j a.b a.q a.dir a.r
    else bot

theorem lift_idle {k : Nat} (H : M.good (idle h j k)) :
    M.liftR f (idle h j k) = M.store f h j k := by
  unfold liftR; rw [ite_eq_left H]; rfl

theorem lift_l {d : Data} (H : M.good (M.left h j d)) :
    M.liftR f (M.left h j d) = holdL h j d := by
  unfold liftR; rw [ite_eq_left H]; rfl

theorem lift_r {d : Data} (H : M.good (M.right h j d)) :
    M.liftR f (M.right h j d) = M.holdR h j d := by
  unfold liftR; rw [ite_eq_left H]; rfl

theorem lift_c (H : M.good (M.cursor h j b)) :
    M.liftR f (M.cursor h j b) = M.collect f h j b := by
  unfold liftR; rw [ite_eq_left H]; rfl

theorem lift_f {r : Reg} (H : M.good (M.head h j b q e r)) :
    M.liftR f (M.head h j b q e r) = M.inspect f h j b q e r := by
  unfold liftR; rw [ite_eq_left H]; rfl

theorem put (h b : Nat) : M.store f h 0 0 = M.collect f h 0 b := by
  apply rel_ext
  intro X Y
  rw [M.store_begin f]
  constructor
  · rintro ⟨s,rfl,ht⟩
    refine ⟨s,[],rfl,rfl,?_,?_⟩
    · have hp := (M.store_good_ports f M.pos ht).2
      have hh := M.dst_cell h 0 (Nat.zero_le _)
      rw [atCell,second,ite_eq_left M.pos,Nat.zero_mod] at hh
      exact hp.trans hh
    · rw [clean_nil,run_cons,run_nil,seq_eq]
      exact ht
  · rintro ⟨s,u,hu,rfl,_,ht⟩
    have he : u = [] := by simpa using hu
    subst u
    rw [clean_nil,run_cons,run_nil,seq_eq] at ht
    exact ⟨s,rfl,ht⟩

theorem put_more (h b : Nat) (hj : j < M.last) (d : Data) :
    M.collect f h j b ⋄ M.store f (M.second h (j+1)) ((j+1)%M.n) (d.side b) =
      holdL h j d ⋄ M.collect f h (j+1) b := by
  apply rel_ext
  intro X Y
  constructor
  · rintro ⟨p,⟨s,u,hl,rfl,_,hr⟩,hp⟩
    have H := M.store_step f h _ p Y hj hp
    refine ⟨_,⟨s,u,hl,rfl,rfl⟩,s,u ++ [d],by simp [hl],rfl,H.2,?_⟩
    rw [clean_snoc,hl,run_app,run_cons,run_nil,seq_eq]
    exact ⟨p,hr,hp⟩
  · rintro ⟨_,⟨s,u,hl,rfl,rfl⟩,a,v,_,he,_,hr⟩
    obtain ⟨rfl,rfl⟩ := ls_eq.mp he
    rw [clean_snoc,hl,run_app,run_cons,run_nil,seq_eq] at hr
    obtain ⟨p,hp,ht⟩ := hr
    exact ⟨p,⟨_,_,hl,rfl,(M.store_step f h (d.side b) p Y hj ht).1,hp⟩,ht⟩

theorem sweep (h b q e : Nat) (j : Nat) (d : Data) (r : Reg) :
    holdL h j d ⋄ M.inspect f h (j+1) b q e r =
     M.inspect f h j b q e (M.update q j d r) ⋄ M.holdR h (j+1) d := by
  apply rel_ext
  intro X Y
  constructor
  · rintro ⟨_,⟨s,u,hl,rfl,rfl⟩,s',t,u',v,_,hv,hx,rfl,hg,hd,ha⟩
    obtain ⟨rfl,rfl⟩ := ls_eq.mp hx
    rw [List.append_assoc,List.singleton_append] at hd ha
    refine ⟨_,⟨_,_,u,d :: v,hl,by rw [List.length_cons]; omega,rfl,rfl,?_,hd,ha⟩,
      _,v,hv,rfl,rfl⟩
    rw [scan,hg]
  · rintro ⟨_,⟨s,t,u,v,hu,hv,rfl,rfl,hg,hd,ha⟩,t',v',hv',he,rfl⟩
    obtain ⟨rfl,rfl⟩ := (M.rs_eq).mp he
    rw [scan] at hg
    have hr := congrArg (M.update q j d) hg
    rw [undo,undo] at hr
    refine ⟨_,⟨s,u,hu,rfl,rfl⟩,s,_,u ++ [d],v',by simp [hu],hv',rfl,rfl,hr,?_,?_⟩
    · simpa only [List.append_assoc,List.singleton_append] using hd
    · simpa only [List.append_assoc,List.singleton_append] using ha

theorem ready (h b : Nat) :
    M.collect f h M.last b = M.inspect f h M.last b 0 0 (M.initial h (kind b) 0) := by
  apply rel_ext
  intro X Y
  constructor
  · rintro ⟨s,u,hl,rfl,_,hr⟩
    obtain ⟨t,ht,rfl⟩ := (M.clean_full f h b s Y hl).mp hr
    exact ⟨s,t,u,[],hl,rfl,rfl,rfl,rfl,fun _ h => by omega,by simpa using ht⟩
  · rintro ⟨s,t,u,v,hl,hv,rfl,rfl,_,_,hp⟩
    have he : v = [] := by
      have h : v.length = 0 := by omega
      simpa using h
    subst v
    rw [List.append_nil] at hp
    refine ⟨s,u,hl,rfl,by rw [after,ite_eq_left rfl]; rfl,?_⟩
    exact (M.clean_full f h b s _ hl).mpr ⟨t,hp,rfl⟩

theorem bounce (h b q : Nat) (r : Reg) (hr : M.test r) :
    M.inspect f h 0 b q 0 r = M.inspect f h 0 b q 1 r := by
  apply rel_ext
  intro X Y
  constructor
  · rintro ⟨s,t,u,v,hu,hv,hx,hy,hg,hd,ht⟩
    have he : u = [] := by simpa using hu
    subst u
    rw [hg] at hr
    exact ⟨_,_,_,_,rfl,hv,hx,hy,hg,(M.done_succ _ _ _ _).mpr ⟨hd,hr⟩,ht⟩
  · rintro ⟨s,t,u,v,hu,hv,hx,hy,hg,hd,ht⟩
    exact ⟨_,_,_,_,hu,hv,hx,hy,hg,((M.done_succ _ _ _ _).mp hd).1,ht⟩

theorem end_iff (h b q e : Nat) (X Y : State S) :
    M.inspect f h M.last b q e (M.initial h (kind b) q) X Y ↔
      ∃ (s t : S) (u : List Data), u.length = M.last ∧ X = ls h u s ∧
        Y = .base (M.inc (M.inc h)) [] t ∧ M.done h (kind b) u (q+e) ∧
        M.value f h b u s t := by
  constructor
  · rintro ⟨s,t,u,v,hu,hv,hx,hy,_,hd,ht⟩
    have he : v = [] := by
      have h : v.length = 0 := by omega
      simpa using h
    subst v
    rw [List.append_nil] at hd ht
    exact ⟨s,t,u,hu,hx,hy,hd,ht⟩
  · rintro ⟨s,t,u,hu,hx,hy,hd,ht⟩
    exact ⟨s,t,u,[],hu,rfl,hx,hy,rfl,by simpa using hd,by simpa using ht⟩

theorem continue_scan (h b q : Nat) :
    M.inspect f h M.last b q 1 (M.initial h (kind b) q) =
      M.inspect f h M.last b (q+1) 0 (M.initial h (kind b) (q+1)) := by
  apply rel_ext
  intro X Y
  rw [M.end_iff,M.end_iff]

theorem flip (exactM : Exact M) (m : Model M.rules f) (h : Nat) :
    M.inspect f h M.last 1 (M.n-1) 1 (M.initial h 1 (M.n-1)) =
      M.inspect f h M.last 2 (M.n-1) 1 (M.initial h 1 (M.n-1)) := by
  have hn := M.big
  have valve (u : List Data) (hl : u.length = M.last) (hd : M.done h 1 u (M.n-1+1)) :
      M.value f h 1 u = M.value f h 2 u := by
    rw [show M.n-1+1 = M.n by omega] at hd
    rcases M.accept_sound exactM h 1 u hl hd with ⟨he,_⟩ | ⟨_,he⟩
    · contradiction
    · exact m.step he
  apply rel_ext
  intro X Y
  change M.inspect f h M.last 1 (M.n-1) 1 (M.initial h (kind 1) (M.n-1)) X Y ↔
    M.inspect f h M.last 2 (M.n-1) 1 (M.initial h (kind 2) (M.n-1)) X Y
  rw [M.end_iff f h 1,M.end_iff f h 2]
  constructor
  · rintro ⟨s,t,u,hl,hx,hy,hd,ht⟩
    exact ⟨s,t,u,hl,hx,hy,hd,(valve u hl hd) ▸ ht⟩
  · rintro ⟨s,t,u,hl,hx,hy,hd,ht⟩
    exact ⟨s,t,u,hl,hx,hy,hd,(valve u hl hd).symm ▸ ht⟩

end SQ.Machine
