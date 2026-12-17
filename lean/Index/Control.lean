import Index.Edges

namespace SQ.Clock

structure Frame where
  live : Store
  place : Option Node
  old : Rel Store
  new : Rel Store
  legal : History place old new

namespace Frame

def ready (x : Store) : Frame := ⟨x,none,Eq,Eq,rfl,rfl⟩

theorem done {x : Frame} (h : x.place = none) : x = ready x.live := by
  obtain ⟨s,a,r,t,hist⟩ := x
  change a = none at h
  subst a
  obtain ⟨rfl,rfl⟩ := hist
  rfl

def push (x : Frame) (e : Edge) (h : x.place = e.val.src) : Frame :=
  ⟨x.live,some e.val.tgt,x.old ⋄ read e.val.left,x.new ⋄ read e.val.right,
    e.property.sound.preserve _ _ (by rw [← h]; exact x.legal)⟩

def take (x : Frame) (b : Bool) : Rel Store := if b then x.new else x.old

@[simp] theorem ready_take (s : Store) (b : Bool) : (ready s).take b = Eq := by
  cases b <;> rfl

@[simp] theorem push_take (x : Frame) (e : Edge) (h : x.place = e.val.src) (b : Bool) :
    (x.push e h).take b = x.take b ⋄ read (e.pick b) := by cases b <;> rfl

end Frame

inductive Letter
  | plain (d : Glyph)
  | lock (e : Edge)
  | head (e : Edge) (side : Bool)

open Letter

theorem letters : Full Letter := by
  let pack : Sum Glyph (Sum Edge (Edge × Bool)) → Letter
    | .inl d => plain d
    | .inr (.inl e) => lock e
    | .inr (.inr (e,b)) => head e b
  apply Full.map pack _ (glyphs.sum (edges.sum (edges.prod Full.bool)))
  intro d
  cases d with
  | plain d => exact ⟨.inl d,rfl⟩
  | lock e => exact ⟨.inr (.inl e),rfl⟩
  | head e b => exact ⟨.inr (.inr (e,b)),rfl⟩

def marker : Letter → Bool
  | plain d => mark d
  | lock e | head e _ => mark e.val.left

def start : Letter → Option Node
  | plain _ => none
  | lock e | head e _ => e.val.src

def stop : Letter → Option Node
  | lock e => some e.val.tgt
  | _ => none

def step : Letter → Rel Frame
  | plain d => fun x y => x.place = none ∧ y.place = none ∧ read d x.live y.live
  | lock e => fun x y => ∃ h : x.place = e.val.src, y = x.push e h
  | head e b => fun x y => x.place = e.val.src ∧ y.place = none ∧
      (x.take b ⋄ read (e.pick b)) x.live y.live

theorem ports {a : Letter} {x y : Frame} (h : step a x y) :
    x.place = start a ∧ y.place = stop a := by
  cases a with
  | lock e => obtain ⟨he,rfl⟩ := h; exact ⟨he,rfl⟩
  | _ => exact ⟨h.1,h.2.1⟩

theorem start_step (e : Edge) (b : Bool) (he : e.val.src = none) :
    step (plain (e.pick b)) = step (head e b) := by
  apply rel_ext; intro x y
  by_cases hx : x.place = none
  · rw [Frame.done hx]; simp only [step,he,Frame.ready_take,eq_seq]
  · simp [step,he,hx]

theorem grow_step (e f : Edge) (b : Bool) (he : f.val.src = some e.val.tgt) :
    step (head e b) ⋄ step (plain (f.pick b)) = step (lock e) ⋄ step (head f b) := by
  apply rel_ext; intro x y
  constructor
  · rintro ⟨z,⟨hx,_,hz⟩,_,hy,h⟩
    refine ⟨x.push e hx,⟨hx,rfl⟩,he.symm,hy,?_⟩
    rw [Frame.push_take]
    exact ⟨z.live,hz,h⟩
  · rintro ⟨_,⟨hx,rfl⟩,_,hy,h⟩
    rw [Frame.push_take] at h
    obtain ⟨z,hz,h⟩ := h
    exact ⟨Frame.ready z,⟨hx,rfl,hz⟩,rfl,hy,h⟩

theorem final_step (e : Edge) (h : Fits e.val.tgt.pat [] []) :
    Claim e.val.tgt.flag (step (head e false)) (step (head e true)) := by
  have H (x : Frame) (hx : x.place = e.val.src) :
      Claim e.val.tgt.flag (x.take false ⋄ read (e.pick false))
        (x.take true ⋄ read (e.pick true)) := by
    have hh := e.property.sound.preserve _ _ (hx ▸ x.legal)
    have z := hh _ _ h
    simp only [run_nil,seq_eq] at z
    exact z
  unfold Claim
  split
  next hk =>
    apply rel_ext; intro x y
    refine iff_of_false ?_ id
    rintro ⟨hx,_,hh⟩
    have eq := H x hx
    simp only [Claim,hk,ite_true] at eq
    rw [eq] at hh
    exact hh
  next hk =>
    apply rel_ext; intro x y
    by_cases hx : x.place = e.val.src
    · have eq := H x hx
      simp [Claim,hk] at eq
      simp only [step,eq]
    · simp [step,hx]

inductive BanOne : Letter → Prop
  | finish {e : Edge} : Done e.val.tgt.pat → e.val.tgt.flag = true → BanOne (head e false)

inductive Single : Letter → Letter → Prop
  | start {e : Edge} {b : Bool} : e.val.src = none → Single (plain (e.pick b)) (head e b)
  | flip {e : Edge} : Done e.val.tgt.pat → e.val.tgt.flag = false → Single (head e false) (head e true)

inductive BanTwo : Letter → Letter → Prop
  | port {d g : Letter} : stop d ≠ start g → BanTwo d g
  | syntaxBan {d g : Glyph} : ¬ Good d g → BanTwo (plain d) (plain g)

inductive Double : Letter → Letter → Letter → Letter → Prop
  | slide {e g : Edge} {b : Bool} : g.val.src = some e.val.tgt →
      Double (head e b) (plain (g.pick b)) (lock e) (head g b)

def system : Table Letter where
  forbid := BanOne
  equal := Single
  pair := { stop := BanTwo, step := Double }

theorem single_marks {x y : Letter} (h : Single x y) : marker x = marker y := by
  cases h with
  | start _ => exact Edge.marked ..
  | flip => rfl

theorem double_marks {x y z w : Letter} (h : Double x y z w) :
    marker x = marker z ∧ marker y = marker w := by
  cases h with
  | slide _ => exact ⟨rfl,Edge.marked ..⟩

theorem model : Valid system step where
  forbid := by
    intro d hd
    cases hd with
    | @finish e h hk =>
      have hh := final_step e ((done_iff _).mp h)
      simpa [Claim,hk] using hh
  equal := by
    intro d g he
    cases he with
    | start hs => exact start_step _ _ hs
    | @flip e h hk =>
      have hh := final_step e ((done_iff _).mp h)
      simpa [Claim,hk] using hh
  stop := by
    intro d g he
    apply rel_ext; intro x y
    cases he with
    | port hk =>
      exact iff_of_false (fun ⟨_,ha,hb⟩ => hk ((ports ha).2.symm.trans (ports hb).1)) id
    | @syntaxBan d g hk =>
      refine iff_of_false ?_ id
      rintro ⟨z,⟨_,_,hd⟩,_,_,hg⟩
      have hh : (read d ⋄ read g) x.live y.live := ⟨_,hd,hg⟩
      rw [read_stop hk] at hh
      exact hh
  step := by
    intro d g x y he
    cases he with
    | slide hs => exact grow_step _ _ _ hs

variable {S : Type} {f : Letter → Rel S}

theorem connect (h : Valid system f) {a b : Letter} (hne : f a ⋄ f b ≠ bot) :
    stop a = start b :=
  Classical.byContradiction (fun he => hne (h.stop (BanTwo.port he)))

theorem begin_head (h : Valid system f) (e : Edge) (b : Bool) (he : e.val.src = none) :
    f (plain (e.pick b)) = f (head e b) :=
  h.equal (Single.start he)

theorem advance (h : Valid system f) (e g : Edge) (b : Bool) (he : g.val.src = some e.val.tgt) :
    f (head e b) ⋄ f (plain (g.pick b)) = f (lock e) ⋄ f (head g b) :=
  h.step (Double.slide he)

theorem end_head (h : Valid system f) (e : Edge) (he : Fits e.val.tgt.pat [] []) :
    Claim e.val.tgt.flag (f (head e false)) (f (head e true)) := by
  have hd := (done_iff _).mpr he
  cases hk : e.val.tgt.flag
  · exact h.equal (Single.flip hd hk)
  · exact h.forbid (BanOne.finish hd hk)

end SQ.Clock
