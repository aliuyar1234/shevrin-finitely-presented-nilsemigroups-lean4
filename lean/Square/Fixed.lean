import Square.Reflect

namespace SQ.Syntax

variable {a b c d e : X Nat} {u : X Data} {x : X Reg}
variable {i j k l : X Letter}

theorem v0 : V (fun _ => 0) := V.num _ (by decide)
theorem v1 : V (fun _ => 1) := V.num _ (by decide)
theorem v2 : V (fun _ => 2) := V.num _ (by decide)
theorem v3 : V (fun _ => 3) := V.num _ (by decide)
theorem v4 : V (fun _ => 4) := V.num _ (by decide)

theorem V.col (h : V a) (t : Fin 4) :
    V (fun w => (w.m.table (a w) t).col) := by
  have H := V.gate 14 (by decide) h (V.num t.val (by omega))
  simpa only [Machine.op, Machine.fetch,Nat.mod_eq_of_lt t.isLt] using H

theorem V.addr (h : V a) (t : Fin 4) :
    V (fun w => (w.m.table (a w) t).addr w.m.n) := by
  have H := V.gate 15 (by decide) h (V.num t.val (by omega))
  simpa only [Machine.op, Machine.fetch,Nat.mod_eq_of_lt t.isLt] using H

theorem V.imm (h : V a) (t : Fin 4) :
    V (fun w => (w.m.table (a w) t).imm) := by
  have H := V.gate 16 (by decide) h (V.num t.val (by omega))
  simpa only [Machine.op, Machine.fetch,Nat.mod_eq_of_lt t.isLt] using H

theorem V.init (h : V a) (g : V b) (q : V c) :
    R (fun w => w.m.initial (a w) (b w) (c w)) :=
  fun i => ((q.col i).eq v1).sel h (((q.col i).eq v2).sel g (q.imm i))

theorem V.update (q : V a) (p : V b) (g : D u) (r : R x) :
    R (fun w => w.m.update (a w) (b w) (u w) (x w)) :=
  fun t => ((v3.le (q.col t)).and ((q.addr t).eq p)).sel
    ((g.read (q.col t)).exchange (r t)) (r t)

theorem r0 : R (fun _ => zeros) := fun _ => v0
theorem d0 : D (fun _ => blank) := ⟨v0,v0,v0⟩

theorem V.idle (h : V a) (p : V b) (z : V c) :
    L (fun w => SQ.idle (a w) (b w) (c w)) :=
  ⟨p,v0,h,p,⟨z,v0,v0⟩,v0,v0,v0,r0⟩

theorem V.left (h : V a) (p : V b) (g : D u) :
    L (fun w => w.m.left (a w) (b w) (u w)) :=
  ⟨p.rem,v1,h,p,g,v0,v0,v0,r0⟩

theorem V.right (h : V a) (p : V b) (g : D u) :
    L (fun w => w.m.right (a w) (b w) (u w)) :=
  ⟨p.rem,v2,h,p,g,v0,v0,v0,r0⟩

theorem V.cursor (h : V a) (p : V b) (z : V c) :
    L (fun w => w.m.cursor (a w) (b w) (c w)) :=
  ⟨p.rem,v3,h,p,d0,z,v0,v0,r0⟩

theorem V.head (h : V a) (p : V b) (z : V c) (q : V d) (y : V e) (g : R x) :
    L (fun w => w.m.head (a w) (b w) (c w) (d w) (e w) (x w)) :=
  ⟨p.rem,v4,h,p,d0,z,q,y,g⟩

infixr:38 " &&&ₚ " => P.and
infixr:37 " |||ₚ " => P.or

theorem L.good (H : L i) : P (fun w => w.m.good (i w)) :=
  H.h.lt V.n &&&ₚ
   ((H.tag.eq v0 &&&ₚ H.j.lt V.n &&&ₚ H.d.x.under &&&ₚ H.eq (H.h.idle H.j H.d.x)) |||ₚ
    (H.tag.eq v1 &&&ₚ H.j.lt V.last &&&ₚ H.d.ok &&&ₚ H.eq (H.h.left H.j H.d)) |||ₚ
    (H.tag.eq v2 &&&ₚ v0.lt H.j &&&ₚ H.j.le V.last &&&ₚ H.d.ok &&&ₚ H.eq (H.h.right H.j H.d)) |||ₚ
    (H.tag.eq v3 &&&ₚ H.j.le V.last &&&ₚ H.b.lt v3 &&&ₚ H.eq (H.h.cursor H.j H.b)) |||ₚ
    (H.tag.eq v4 &&&ₚ H.j.le V.last &&&ₚ H.b.lt v3 &&&ₚ H.q.lt V.n &&&ₚ H.dir.lt v2 &&&ₚ
      H.r.bounded &&&ₚ H.eq (H.h.head H.j H.b H.q H.dir H.r)))

theorem L.src (H : L i) : U (fun w => Machine.src (i w)) :=
  U.sel (H.tag.eq v0) (v0.port H.h H.j)
    (U.sel (H.tag.eq v2) (v2.port H.h H.j)
      (U.sel (H.j.eq v0) (v0.port H.h v0) (v1.port H.h H.j)))

theorem L.dst (H : L i) : U (fun w => w.m.dst (i w)) :=
  U.sel (H.tag.eq v0)
    (U.sel (H.j.eq V.endQ) (v0.port H.h.inc v0) (v0.port H.h H.j.next))
    (U.sel (H.tag.eq v1) (v1.port H.h H.j.next)
      (U.sel (H.tag.eq v3)
        (U.sel (H.j.eq V.last) (v0.port H.h.inc.inc v0)
          (v0.port (H.h.second H.j.next) H.j.inc))
        (U.sel (H.j.eq V.last) (v0.port H.h.inc.inc v0) (v2.port H.h H.j.next))))

theorem L.hazard (H : L i) : P (fun w => w.m.hazard (i w)) :=
  H.tag.eq v4 &&&ₚ
    ((H.j.eq V.last &&&ₚ (H.r.eq (H.h.init H.b.kind H.q)).neg) |||ₚ
     (H.j.eq v0 &&&ₚ H.dir.eq v1 &&&ₚ H.r.test.neg) |||ₚ
     (H.j.eq V.last &&&ₚ H.dir.eq v1 &&&ₚ H.q.eq V.endQ &&&ₚ H.b.eq v0))

theorem L.one (A : L i) (C : L k) : P (fun w => w.m.one (i w) (k w)) :=
  A.good &&&ₚ C.good &&&ₚ
  ((A.tag.eq v0 &&&ₚ (A.j.eq v0 |||ₚ (V.num 13 (by decide)).lt A.j) &&&ₚ
    C.eq (A.h.idle A.j v0)) |||ₚ
   (A.eq (A.h.idle v0 v0) &&&ₚ C.eq (A.h.cursor v0 C.b)) |||ₚ
   (A.eq (A.h.cursor V.last A.b) &&&ₚ
     C.eq (A.h.head V.last A.b v0 v0 (A.h.init A.b.kind v0))) |||ₚ
   (A.eq (A.h.head v0 A.b A.q v0 A.r) &&&ₚ A.r.test &&&ₚ
     C.eq (A.h.head v0 A.b A.q v1 A.r)) |||ₚ
   (A.eq (A.h.head V.last A.b A.q v1 (A.h.init A.b.kind A.q)) &&&ₚ
     A.q.lt V.endQ &&&ₚ C.eq (A.h.head V.last A.b A.q.next v0
       (A.h.init A.b.kind A.q.next))) |||ₚ
   (A.eq (A.h.head V.last v1 V.endQ v1 (A.h.init v1 V.endQ)) &&&ₚ
     C.eq (A.h.head V.last v2 V.endQ v1 (A.h.init v1 V.endQ))))

theorem L.two (A : L i) (B : L j) (C : L k) (D' : L l) :
    P (fun w => w.m.two (i w) (j w) (k w) (l w)) :=
  A.good &&&ₚ B.good &&&ₚ C.good &&&ₚ D'.good &&&ₚ
  ((A.eq (A.h.cursor A.j A.b) &&&ₚ A.j.lt V.last &&&ₚ
     B.eq ((A.h.second A.j.next).idle A.j.next.rem (C.d.side A.b)) &&&ₚ
     C.eq (A.h.left A.j C.d) &&&ₚ D'.eq (A.h.cursor A.j.next A.b)) |||ₚ
   (A.eq (A.h.left A.j A.d) &&&ₚ
     B.eq (A.h.head A.j.next B.b B.q B.dir B.r) &&&ₚ
     C.eq (A.h.head A.j B.b B.q B.dir (B.q.update A.j A.d B.r)) &&&ₚ
     D'.eq (A.h.right A.j.next A.d)))

theorem L.stop (A : L i) (B : L j) : P (fun w => w.m.rules.stop (i w) (j w)) :=
  A.good.neg |||ₚ B.good.neg |||ₚ (A.dst.eq B.src).neg |||ₚ A.hazard |||ₚ B.hazard

theorem L.step (A : L i) (B : L j) (C : L k) (D' : L l) :
    P (fun w => w.m.rules.step (i w) (j w) (k w) (l w)) :=
  (A.one C &&&ₚ B.eq D') |||ₚ (B.one D' &&&ₚ A.eq C) |||ₚ A.two B C D'

theorem represented : P (fun w => w.m.spec w.e) :=
  let A := L.named false false
  let B := L.named true false
  let C := L.named false true
  let D' := L.named true true
  (((V.pin .mode).eq v0) &&&ₚ A.stop B) |||ₚ
   (((V.pin .mode).eq v1) &&&ₚ A.step B C D')

end SQ.Syntax

namespace SQ

def Exact (M : Machine) : Prop :=
  (∀ e m, M.checks e m → M.spec e) ∧
  ∀ e, (∀ x, e x < M.cap) → M.spec e → ∃ m, (∀ i, m i < M.cap) ∧ M.checks e m

theorem fixed : ∃ M : Machine, Exact M := by
  obtain ⟨t,ht⟩ := Syntax.represented
  refine ⟨t.machine,?_,?_⟩
  · intro e m h
    exact (ht ⟨t.machine,e⟩).mp (Term.sound h)
  · intro e he hs
    exact ⟨t.memo e, t.memo_bound he, Term.complete ((ht ⟨t.machine,e⟩).mpr hs)⟩

end SQ
