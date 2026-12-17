import Square.Scan

namespace SQ

def zeros : Reg := fun _ => 0
def blank : Data := ⟨0,0,0⟩

structure Letter where
  p : Nat
  tag : Nat
  h : Nat
  j : Nat
  d : Data
  b : Nat
  q : Nat
  dir : Nat
  r : Reg

def Letter.digit (a : Letter) (i : Fin 13) : Nat :=
  match i.val with
  | 0 => a.tag
  | 1 => a.h
  | 2 => a.j
  | 3 => a.d.x
  | 4 => a.d.y
  | 5 => a.d.z
  | 6 => a.b
  | 7 => a.q
  | 8 => a.dir
  | 9 => a.r 0
  | 10 => a.r 1
  | 11 => a.r 2
  | _ => a.r 3

def pack (p : Nat) (v : Digits) : Letter :=
  ⟨p,v 0,v 1,v 2,⟨v 3,v 4,v 5⟩,v 6,v 7,v 8,quad (v 9) (v 10) (v 11) (v 12)⟩

theorem reg_eta (r : Reg) : quad (r 0) (r 1) (r 2) (r 3) = r := by
  funext i
  revert i
  simp only [Fin.forall_fin_succ]
  exact ⟨rfl,rfl,rfl,rfl,fun x => Fin.elim0 x⟩

@[simp] theorem pack_digit (a : Letter) : pack a.p a.digit = a := by
  change Letter.mk a.p a.tag a.h a.j a.d a.b a.q a.dir
    (quad (a.r 0) (a.r 1) (a.r 2) (a.r 3)) = a
  rw [reg_eta]

@[simp] theorem digit_pack (p : Nat) (v : Digits) : (pack p v).digit = v := by
  funext i
  revert i
  simp only [Fin.forall_fin_succ]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun x => Fin.elim0 x⟩

def idle (h i x : Nat) : Letter := ⟨i,0,h,i,⟨x,0,0⟩,0,0,0,zeros⟩

structure Port where
  t : Nat
  h : Nat
  j : Nat
  deriving DecidableEq

def external (h j : Nat) : Port := ⟨0,h,j⟩
def entry (h j : Nat) : Port := if j = 0 then external h 0 else ⟨1,h,j⟩

namespace Machine
variable (M : Machine)

def next (j : Nat) := (j+1) % M.cap
theorem next_eq {j : Nat} (h : j < M.last) : M.next j = j+1 := by
  unfold next cap
  apply Nat.mod_eq_of_lt
  unfold last at h
  omega

def inc (h : Nat) := (h+1) % M.n
theorem inc_lt (h : Nat) : M.inc h < M.n := Nat.mod_lt _ M.pos

def second (h j : Nat) : Nat := if j < M.n then h else M.inc h

def leave (h j : Nat) : Port :=
  if j = M.last then external (M.inc (M.inc h)) 0 else ⟨2,h,M.next j⟩

def after (h j : Nat) : Port :=
  if j = M.last then external (M.inc (M.inc h)) 0
  else external (M.second h (M.next j)) (M.inc j)

def following (h j : Nat) : Port :=
  if j = M.n-1 then external (M.inc h) 0 else external h (M.next j)

def left (h j : Nat) (d : Data) : Letter :=
  ⟨j % M.n,1,h,j,d,0,0,0,zeros⟩
def right (h j : Nat) (d : Data) : Letter :=
  ⟨j % M.n,2,h,j,d,0,0,0,zeros⟩
def cursor (h j b : Nat) : Letter :=
  ⟨j % M.n,3,h,j,blank,b,0,0,zeros⟩
def head (h j b q dir : Nat) (r : Reg) : Letter :=
  ⟨j % M.n,4,h,j,blank,b,q,dir,r⟩

def small (a : Letter) := a.p < M.n ∧ ∀ i, a.digit i < M.cap

theorem fullSmall : Full {a // M.small a} := by
  have H := (Full.fin M.n).prod ((Full.fin M.cap).fnFin (n := 13))
  let g : (Fin M.n × (Fin 13 → Fin M.cap)) → {a // M.small a} :=
    fun p => ⟨pack p.1.val (fun i => (p.2 i).val),p.1.isLt,
      fun i => by rw [digit_pack]; exact (p.2 i).isLt⟩
  apply Full.map g _ H
  rintro ⟨a,h⟩
  refine ⟨(⟨a.p,h.1⟩,fun i => ⟨a.digit i,h.2 i⟩),Subtype.ext ?_⟩
  exact pack_digit a

theorem cap_pos : 0 < M.cap := by have := M.big; unfold cap; omega
theorem last_pos : 0 < M.last := by have := M.big; unfold last; omega

def good (a : Letter) : Prop :=
  a.h < M.n ∧
   ((a.tag = 0 ∧ a.j < M.n ∧ a.d.x < M.cap ∧ a = idle a.h a.j a.d.x) ∨
    (a.tag = 1 ∧ a.j < M.last ∧ a.d.ok M ∧ a = M.left a.h a.j a.d) ∨
    (a.tag = 2 ∧ 0 < a.j ∧ a.j ≤ M.last ∧ a.d.ok M ∧ a = M.right a.h a.j a.d) ∨
    (a.tag = 3 ∧ a.j ≤ M.last ∧ a.b < 3 ∧ a = M.cursor a.h a.j a.b) ∨
    (a.tag = 4 ∧ a.j ≤ M.last ∧ a.b < 3 ∧ a.q < M.n ∧ a.dir < 2 ∧
      M.bounded a.r ∧ a = M.head a.h a.j a.b a.q a.dir a.r))

def src (a : Letter) : Port :=
  if a.tag = 0 then external a.h a.j
  else if a.tag = 2 then ⟨2,a.h,a.j⟩ else entry a.h a.j

def dst (a : Letter) : Port :=
  if a.tag = 0 then M.following a.h a.j
  else if a.tag = 1 then ⟨1,a.h,M.next a.j⟩
  else if a.tag = 3 then M.after a.h a.j else M.leave a.h a.j

def hazard (a : Letter) : Prop :=
  a.tag = 4 ∧
    ((a.j = M.last ∧ a.r ≠ M.initial a.h (kind a.b) a.q) ∨
     (a.j = 0 ∧ a.dir = 1 ∧ ¬ M.test a.r) ∨
     (a.j = M.last ∧ a.dir = 1 ∧ a.q = M.n-1 ∧ a.b = 0))

def one (a c : Letter) : Prop :=
  M.good a ∧ M.good c ∧
  ((a.tag = 0 ∧ (a.j = 0 ∨ 13 < a.j) ∧ c = idle a.h a.j 0) ∨
   (a = idle a.h 0 0 ∧ c = M.cursor a.h 0 c.b) ∨
   (a = M.cursor a.h M.last a.b ∧
     c = M.head a.h M.last a.b 0 0 (M.initial a.h (kind a.b) 0)) ∨
   (a = M.head a.h 0 a.b a.q 0 a.r ∧ M.test a.r ∧
     c = M.head a.h 0 a.b a.q 1 a.r) ∨
   (a = M.head a.h M.last a.b a.q 1 (M.initial a.h (kind a.b) a.q) ∧
     a.q < M.n-1 ∧ c = M.head a.h M.last a.b (M.next a.q) 0
       (M.initial a.h (kind a.b) (M.next a.q))) ∨
   (a = M.head a.h M.last 1 (M.n-1) 1 (M.initial a.h 1 (M.n-1)) ∧
     c = M.head a.h M.last 2 (M.n-1) 1 (M.initial a.h 1 (M.n-1))))

def two (a b c d : Letter) : Prop :=
  M.good a ∧ M.good b ∧ M.good c ∧ M.good d ∧
  ((a = M.cursor a.h a.j a.b ∧ a.j < M.last ∧
    b = idle (M.second a.h (M.next a.j)) ((M.next a.j) % M.n) (c.d.side a.b) ∧
    c = M.left a.h a.j c.d ∧ d = M.cursor a.h (M.next a.j) a.b) ∨
   (a = M.left a.h a.j a.d ∧
    b = M.head a.h (M.next a.j) b.b b.q b.dir b.r ∧
    c = M.head a.h a.j b.b b.q b.dir (M.update b.q a.j a.d b.r) ∧
    d = M.right a.h (M.next a.j) a.d))

def rules : Rules Letter where
  stop a b := ¬ M.good a ∨ ¬ M.good b ∨ M.dst a ≠ src b ∨ M.hazard a ∨ M.hazard b
  step a b c d := (M.one a c ∧ b = d) ∨ (M.one b d ∧ a = c) ∨ M.two a b c d

@[simp] theorem good_idle {h j x} :
    M.good (idle h j x) ↔ h < M.n ∧ j < M.n ∧ x < M.cap := by
  simp [good,idle]

@[simp] theorem good_l {h j d} :
    M.good (M.left h j d) ↔ h < M.n ∧ j < M.last ∧ d.ok M := by
  simp [good,left]

@[simp] theorem good_r {h j d} :
    M.good (M.right h j d) ↔ h < M.n ∧ 0 < j ∧ j ≤ M.last ∧ d.ok M := by
  simp [good,right]

@[simp] theorem good_a {h j b} :
    M.good (M.cursor h j b) ↔ h < M.n ∧ j ≤ M.last ∧ b < 3 := by
  simp [good,cursor]

@[simp] theorem good_f {h j b q e r} :
    M.good (M.head h j b q e r) ↔ h < M.n ∧ j ≤ M.last ∧ b < 3 ∧ q < M.n ∧
    e < 2 ∧ M.bounded r := by
  simp [good,head]

theorem casesGood {a : Letter} (ha : M.good a) {P : Letter → Prop}
    (i : ∀ h j x, h < M.n → j < M.n → x < M.cap → P (idle h j x))
    (l : ∀ h j d, h < M.n → j < M.last → d.ok M → P (M.left h j d))
    (r : ∀ h j d, h < M.n → 0 < j → j ≤ M.last → d.ok M → P (M.right h j d))
    (c : ∀ h j b, h < M.n → j ≤ M.last → b < 3 → P (M.cursor h j b))
    (f : ∀ h j b q e reg, h < M.n → j ≤ M.last → b < 3 → q < M.n → e < 2 →
        M.bounded reg → P (M.head h j b q e reg)) : P a := by
  rcases ha with ⟨hh, ⟨_,hj,hx,he⟩ | ⟨_,hj,hd,he⟩ | ⟨_,hp,hj,hd,he⟩ |
    ⟨_,hj,hb,he⟩ | ⟨_,hj,hb,hq,hr,hg,he⟩⟩
  · exact he.symm ▸ i _ _ _ hh hj hx
  · exact he.symm ▸ l _ _ _ hh hj hd
  · exact he.symm ▸ r _ _ _ hh hp hj hd
  · exact he.symm ▸ c _ _ _ hh hj hb
  · exact he.symm ▸ f _ _ _ _ _ _ hh hj hb hq hr hg

theorem good_small {a : Letter} (ha : M.good a) : M.small a := by
  have hn := M.big
  have hm (j : Nat) := Nat.mod_lt j M.pos
  apply M.casesGood ha
  · intro h j x hh hj hx
    refine ⟨hj,fun i => ?_⟩
    simp only [Letter.digit,idle,zeros,cap] at *
    split <;> omega
  · intro h j d hh hj hd
    refine ⟨hm _,fun i => ?_⟩
    obtain ⟨hx,hy,hz⟩ := hd
    simp only [Letter.digit,left,zeros,cap,last] at *
    split <;> omega
  · intro h j d hh _ hj hd
    refine ⟨hm _,fun i => ?_⟩
    obtain ⟨hx,hy,hz⟩ := hd
    simp only [Letter.digit,right,zeros,cap,last] at *
    split <;> omega
  · intro h j b hh hj hb
    refine ⟨hm _,fun i => ?_⟩
    simp only [Letter.digit,cursor,zeros,blank,cap,last] at *
    split <;> omega
  · intro h j b q e reg hh hj hb hq he hr
    refine ⟨hm _,fun i => ?_⟩
    simp only [Letter.digit,head,blank,cap,last] at *
    split <;> first | exact hr _ | omega

end Machine
end SQ
