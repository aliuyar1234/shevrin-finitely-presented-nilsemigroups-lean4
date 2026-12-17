import Square.Circuit

namespace SQ

structure Data where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq

def Data.ok (M : Machine) (d : Data) : Prop :=
  d.x < M.cap ∧ d.y < M.cap ∧ d.z < M.cap

def Data.read (d : Data) (k : Nat) := if k = 3 then d.x else if k = 4 then d.y else d.z
def Data.side (b : Nat) (d : Data) := if b = 2 then d.y else d.x

def kind (b : Nat) := if b = 0 then 0 else 1

def exchange (x y : Nat) := if y = 0 then x else if y = x then 0 else y

@[simp] theorem exchange_twice (x y : Nat) : exchange x (exchange x y) = y := by
  unfold exchange
  split <;> split <;> simp_all <;> split <;> simp_all

@[simp] theorem exchange_zero (x : Nat) : exchange x 0 = x := rfl

def Wire.seed (h k : Nat) (w : Wire) :=
  if w.col = 1 then h else if w.col = 2 then k else w.imm

def Wire.move (n i : Nat) (d : Data) (w : Wire) (u : Nat) : Nat :=
  if 3 ≤ w.col ∧ w.addr n = i then exchange (d.read w.col) u else u

@[simp] theorem Wire.twice (n i : Nat) (d : Data) (w : Wire) (u : Nat) :
    w.move n i d (w.move n i d u) = u := by
  unfold move
  split <;> simp

namespace Machine
variable (M : Machine)

def initial (h k q : Nat) : Reg := fun t => (M.table q t).seed h k
def update (q i : Nat) (d : Data) (r : Reg) : Reg :=
  fun t => (M.table q t).move M.n i d (r t)

@[simp] theorem undo (q i : Nat) (d : Data) (r : Reg) :
    M.update q i d (M.update q i d r) = r := by
  funext t
  simp [update]

def bounded (r : Reg) : Prop := ∀ t, r t < M.cap

theorem initial_ok {h k : Nat} (hh : h < M.n) (hk : k < 2) (q : Nat) :
    M.bounded (M.initial h k q) := by
  have hn := M.big
  intro t
  have hi : (M.table q t).imm < 64 := by
    unfold Wire.imm
    split
    · exact Fin.isLt _
    · decide
  unfold initial Wire.seed cap
  split <;> first | omega | (split <;> omega)

theorem update_ok {q i : Nat} {d : Data} {r : Reg} (hd : d.ok M) (hr : M.bounded r) :
    M.bounded (M.update q i d r) := by
  intro t
  have ht := hr t
  obtain ⟨hx,hy,hz⟩ := hd
  unfold update Wire.move exchange Data.read
  repeat' first | assumption | omega | split

def scan (h k q : Nat) : Nat → List Data → Reg
  | _, [] => M.initial h k q
  | i, d :: ds => M.update q i d (scan h k q (i+1) ds)

theorem scan_ok {h k : Nat} (hh : h < M.n) (hk : k < 2) (q j : Nat) (ds : List Data)
    (hd : ∀ d ∈ ds, d.ok M) : M.bounded (M.scan h k q j ds) := by
  induction ds generalizing j with
  | nil => exact M.initial_ok hh hk q
  | cons a t ih =>
    exact M.update_ok (hd a List.mem_cons_self)
      (ih (j+1) fun d h => hd d (List.mem_cons_of_mem _ h))

theorem untouched (h k q j : Nat) (ds : List Data) (i : Fin 4)
    (skip : (M.table q i).col < 3 ∨ (M.table q i).addr M.n < j) :
    M.scan h k q j ds i = M.initial h k q i := by
  induction ds generalizing j with
  | nil => rfl
  | cons a t ih =>
    have off : ¬ (3 ≤ (M.table q i).col ∧ (M.table q i).addr M.n = j) := by omega
    simp only [scan, update, Wire.move, ite_eq_right off, ih (j+1) (by omega)]

theorem sampled (h k q j : Nat) (ds : List Data) (i : Fin 4) (m : Nat) (a : Data)
    (col : 3 ≤ (M.table q i).col) (zero : M.initial h k q i = 0)
    (atPos : (M.table q i).addr M.n = j+m) (get : ds[m]? = some a) :
    M.scan h k q j ds i = a.read (M.table q i).col := by
  induction ds generalizing j m with
  | nil => simp at get
  | cons d t ih =>
    cases m with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at get
      subst a
      have ha := M.untouched h k q (j+1) t i (Or.inr (by omega))
      simp only [scan,update,Wire.move, ha, zero, Nat.add_zero] at *
      rw [ite_eq_left ⟨col,atPos⟩, exchange_zero]
    | succ m =>
      have off : ¬ (3 ≤ (M.table q i).col ∧ (M.table q i).addr M.n = j) := by omega
      simp only [scan,update,Wire.move,ite_eq_right off]
      exact ih (j+1) m (by omega) get

def input (h k : Nat) (ds : List Data) : Pin → Nat
  | .start => h
  | .mode => k
  | .field b c i =>
    let d := ds.getD ((if b then M.n else 0)+i.val) ⟨0,0,0⟩
    if c then d.y else d.x

def scratch (ds : List Data) (i : Nat) : Nat := (ds.getD i ⟨0,0,0⟩).z

theorem read_all (h k q : Nat) {ds : List Data} (hlen : ds.length = M.last) (i : Fin 4) :
    M.scan h k q 0 ds i = (M.table q i).eval (M.input h k ds) (scratch ds) := by
  have ha := M.fits q i
  have get : (M.table q i).addr M.n < ds.length := by rw [hlen]; exact ha
  have hg := List.getElem?_eq_getElem get
  generalize he : M.table q i = w at ha get hg ⊢
  have low (hc : w.col < 3) : M.scan h k q 0 ds i = w.seed h k := by
    rw [M.untouched _ _ _ _ _ _ (Or.inl (he.symm ▸ hc))]
    simp only [initial,he]
  have high (hc : 3 ≤ w.col) (hz : w.seed h k = 0) :
      M.scan h k q 0 ds i = (ds.getD (w.addr M.n) ⟨0,0,0⟩).read w.col := by
    rw [List.getD_eq_getElem?_getD,hg,Option.getD_some]
    rw [← he] at hc hz
    have e := M.sampled h k q 0 ds i _ _ hc hz (by rw [he, Nat.zero_add]) hg
    simpa only [he] using e
  cases w with
  | lit a => exact low (by simp [Wire.col])
  | mem j => exact high (by simp [Wire.col]) (by rfl)
  | pin p =>
    cases p with
    | start | mode => exact low (by simp [Wire.col])
    | field b c j =>
      cases b <;> cases c <;>
        simpa [Wire.eval, input, Wire.col, Wire.addr,Data.read] using
          high (by simp [Wire.col]) (by rfl)

def passes (h k : Nat) (ds : List Data) (q : Nat) : Prop :=
  M.test (M.scan h k q 0 ds)

def done (h k : Nat) (ds : List Data) (j : Nat) : Prop :=
  ∀ q, q < j → M.passes h k ds q

theorem done_succ (h k : Nat) (ds : List Data) (j : Nat) :
    M.done h k ds (j+1) ↔ M.done h k ds j ∧ M.passes h k ds j := by
  constructor
  · intro H
    exact ⟨fun q hq => H q (by omega), H j (by omega)⟩
  · rintro ⟨hp,hq⟩ q hq'
    by_cases h : q = j
    · exact h.symm ▸ hq
    · exact hp q (by omega)

theorem done_iff (h k : Nat) {ds : List Data} (hlen : ds.length = M.last) :
    M.done h k ds M.n ↔ M.checks (M.input h k ds) (scratch ds) := by
  unfold done passes checks
  have e (q : Nat) : M.scan h k q 0 ds =
      fun i => (M.table q i).eval (M.input h k ds) (scratch ds) :=
    funext (M.read_all _ _ _ hlen)
  simp only [e]

end Machine
end SQ
