import Square.Alphabet

namespace SQ

def Machine.named (M : Machine) (e : Pin → Nat) (s t : Bool) : Letter :=
  pack (if s then M.inc (e .start) else e .start) (fun i => e (.field s t i))

def Machine.spec (M : Machine) (e : Pin → Nat) : Prop :=
  (e .mode = 0 ∧ M.rules.stop (M.named e false false) (M.named e true false)) ∨
  (e .mode = 1 ∧ M.rules.step (M.named e false false) (M.named e true false)
     (M.named e false true) (M.named e true true))

namespace Syntax

structure World where
  m : Machine
  e : Pin → Nat

abbrev X (A : Type) := World → A
def V (f : X Nat) : Prop := ∃ t : Term, ∀ w : World, t.eval w.m w.e = f w
def P (f : X Prop) : Prop := ∃ t : Term, ∀ w : World, t.eval w.m w.e = 1 ↔ f w

variable {a b c : X Nat} {s t : X Prop}

theorem V.num (n : Nat) (h : n < 64) : V (fun _ => n) :=
  ⟨.k ⟨n,h⟩,fun _ => rfl⟩

theorem V.pin (i : Pin) : V (fun w => w.e i) := ⟨.pin i,fun _ => rfl⟩

theorem V.op (h : V a) (k : V b) (l : V c) : V (fun w => w.m.op (a w) (b w) (c w)) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  obtain ⟨z,hz⟩ := l
  exact ⟨.app x y z, fun w => by simp only [Term.eval,hx,hy,hz]⟩

theorem V.gate (i : Nat) (hi : i < 64) (h : V a) (k : V b) :
    V (fun w => w.m.op i (a w) (b w)) := (V.num i hi).op h k

theorem V.truth {f : X Nat} (h : V f) (p : ∀ w, f w = 1 ↔ s w) : P s := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x, fun w => by rw [hx]; exact p w⟩

theorem V.eq (h : V a) (k : V b) : P (fun w => a w = b w) :=
  (V.gate 0 (by decide) h k).truth (by simp [Machine.op])

theorem V.lt (h : V a) (k : V b) : P (fun w => a w < b w) :=
  (V.gate 1 (by decide) h k).truth (by simp [Machine.op])

theorem P.iff {p q : X Prop} (h : P p) (e : ∀ w, p w ↔ q w) : P q := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,fun w => (hx w).trans (e w)⟩

theorem P.and (h : P s) (k : P t) : P (fun w => s w ∧ t w) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  exact ⟨.app (.k 2) x y, fun w => by
    change w.m.op 2 (x.eval w.m w.e) (y.eval w.m w.e) = 1 ↔ _
    simp [Machine.op,hx,hy]⟩

theorem P.or (h : P s) (k : P t) : P (fun w => s w ∨ t w) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  exact ⟨.app (.k 3) x y, fun w => by
    change w.m.op 3 (x.eval w.m w.e) (y.eval w.m w.e) = 1 ↔ _
    by_cases hh : s w <;> simp [Machine.op,hx,hy,hh]⟩

theorem P.neg (h : P s) : P (fun w => ¬ s w) := by
  obtain ⟨x,hx⟩ := h
  refine ⟨.app (.k 5) x (.k 1), fun w => ?_⟩
  change w.m.op 5 (x.eval w.m w.e) 1 = 1 ↔ _
  simp [Machine.op,hx]

theorem V.le (h : V a) (k : V b) : P (fun w => a w ≤ b w) :=
  (k.lt h).neg.iff (by simp)

theorem P.sel [d : ∀ w, Decidable (s w)] (h : P s) (h1 : V a) (h2 : V b) :
    V (fun w => if s w then a w else b w) := by
  obtain ⟨x,hx⟩ := h
  have v : V (fun w => x.eval w.m w.e) := ⟨x,fun _ => rfl⟩
  obtain ⟨t,ht⟩ := V.gate 6 (by decide) (V.gate 4 (by decide) v h1)
    (V.gate 5 (by decide) v h2)
  refine ⟨t, fun w => ?_⟩
  rw [ht]
  by_cases hh : s w
  · have hh' := (hx w).mpr hh
    simp [Machine.op,hh,hh']; omega
  · have hh' := mt (hx w).mp hh
    simp [Machine.op,hh,hh']

theorem V.n : V (fun w => w.m.n) :=
  V.gate 7 (by decide) (num 0 (by decide)) (num 0 (by decide))
theorem V.last : V (fun w => w.m.last) :=
  V.gate 8 (by decide) (num 0 (by decide)) (num 0 (by decide))
theorem V.endQ : V (fun w => w.m.n-1) :=
  V.gate 9 (by decide) (num 0 (by decide)) (num 0 (by decide))
theorem V.rem (h : V a) : V (fun w => a w % w.m.n) :=
  V.gate 10 (by decide) h (num 0 (by decide))
theorem V.inc (h : V a) : V (fun w => w.m.inc (a w)) :=
  V.gate 11 (by decide) h (num 0 (by decide))
theorem V.next (h : V a) : V (fun w => w.m.next (a w)) :=
  V.gate 12 (by decide) h (num 0 (by decide))
theorem V.under (h : V a) : P (fun w => a w < w.m.cap) :=
  (h.le V.last).iff (by
    intro w
    have := w.m.big
    unfold Machine.cap Machine.last
    omega)

theorem V.second (h : V a) (k : V b) : V (fun w => w.m.second (a w) (b w)) :=
  (k.lt V.n).sel h h.inc

theorem V.kind (h : V a) : V (fun w => SQ.kind (a w)) :=
  (h.eq (num 0 (by decide))).sel (num 0 (by decide)) (num 1 (by decide))

theorem V.exchange (h : V a) (k : V b) : V (fun w => SQ.exchange (a w) (b w)) :=
  (k.eq (num 0 (by decide))).sel h ((k.eq h).sel (num 0 (by decide)) k)

structure D (f : X Data) : Prop where
  x : V (fun w => (f w).x)
  y : V (fun w => (f w).y)
  z : V (fun w => (f w).z)

def R (f : X Reg) := ∀ i, V (fun w => f w i)

structure L (f : X Letter) : Prop where
  p : V (fun w => (f w).p)
  tag : V (fun w => (f w).tag)
  h : V (fun w => (f w).h)
  j : V (fun w => (f w).j)
  d : D (fun w => (f w).d)
  b : V (fun w => (f w).b)
  q : V (fun w => (f w).q)
  dir : V (fun w => (f w).dir)
  r : R (fun w => (f w).r)

structure U (f : X Port) : Prop where
  t : V (fun w => (f w).t)
  h : V (fun w => (f w).h)
  j : V (fun w => (f w).j)

variable {u v : X Data} {x y : X Reg} {z z' : X Port} {i j : X Letter}

theorem D.eq (h : D u) (k : D v) : P (fun w => u w = v w) := by
  apply ((h.x.eq k.x).and ((h.y.eq k.y).and (h.z.eq k.z))).iff
  intro w
  cases u w; cases v w
  simp

theorem D.ok (h : D u) : P (fun w => (u w).ok w.m) :=
  h.x.under.and (h.y.under.and h.z.under)

theorem D.side (h : D u) (k : V b) : V (fun w => (u w).side (b w)) :=
  (k.eq (V.num 2 (by decide))).sel h.y h.x

theorem D.read (h : D u) (k : V b) : V (fun w => (u w).read (b w)) :=
  (k.eq (V.num 3 (by decide))).sel h.x ((k.eq (V.num 4 (by decide))).sel h.y h.z)

theorem R.eq (h : R x) (k : R y) : P (fun w => x w = y w) := by
  apply (((h 0).eq (k 0)).and (((h 1).eq (k 1)).and
    (((h 2).eq (k 2)).and ((h 3).eq (k 3))))).iff
  intro w
  constructor
  · rintro ⟨h0,h1,h2,h3⟩
    rw [← reg_eta (x w),h0,h1,h2,h3,reg_eta]
  · intro he; simp [he]

theorem R.bounded (h : R x) : P (fun w => w.m.bounded (x w)) := by
  apply ((h 0).under.and ((h 1).under.and ((h 2).under.and (h 3).under))).iff
  intro w
  simp only [Machine.bounded, Fin.forall_fin_succ]
  simp

theorem R.test (h : R x) : P (fun w => w.m.test (x w)) :=
  ((h 0).op (h 1) (h 2)).eq (h 3)

theorem L.eq (h : L i) (k : L j) : P (fun w => i w = j w) := by
  apply ((h.p.eq k.p).and ((h.tag.eq k.tag).and ((h.h.eq k.h).and ((h.j.eq k.j).and
    ((h.d.eq k.d).and ((h.b.eq k.b).and ((h.q.eq k.q).and ((h.dir.eq k.dir).and
      (h.r.eq k.r))))))))).iff
  intro w
  cases i w; cases j w
  simp

theorem U.eq (h : U z) (k : U z') : P (fun w => z w = z' w) := by
  apply ((h.t.eq k.t).and ((h.h.eq k.h).and (h.j.eq k.j))).iff
  intro w
  cases z w; cases z' w
  simp

theorem U.sel [d : ∀ w, Decidable (s w)] (h : P s) (k : U z) (l : U z') :
    U (fun w => if s w then z w else z' w) := by
  constructor
  · simpa only [apply_ite Port.t] using h.sel k.t l.t
  · simpa only [apply_ite Port.h] using h.sel k.h l.h
  · simpa only [apply_ite Port.j] using h.sel k.j l.j

theorem V.port (h : V a) (k : V b) (l : V c) : U (fun w => ⟨a w,b w,c w⟩) := ⟨h,k,l⟩

theorem L.named (s t : Bool) : L (fun w => w.m.named w.e s t) := by
  have f (i : Fin 13) := V.pin (.field s t i)
  have he := V.pin .start
  have hp : V (fun w => if s then w.m.inc (w.e .start) else w.e .start) := by
    cases s
    · exact he
    · exact he.inc
  exact ⟨hp,f 0,f 1,f 2,⟨f 3,f 4,f 5⟩,f 6,f 7,f 8,fun l => by
    revert l
    simp only [Fin.forall_fin_succ]
    exact ⟨f 9,f 10,f 11,f 12,fun a => Fin.elim0 a⟩⟩

end Syntax
end SQ
