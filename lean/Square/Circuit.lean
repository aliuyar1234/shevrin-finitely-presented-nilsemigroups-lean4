import Square.Core

namespace SQ

abbrev Digits := Fin 13 → Nat
abbrev Reg := Fin 4 → Nat

def quad {A : Type} (a b c d : A) (i : Fin 4) : A :=
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

inductive Pin where
  | start
  | mode
  | field (second target : Bool) (slot : Fin 13)
  deriving DecidableEq

inductive Wire where
  | lit (v : Fin 64)
  | pin (i : Pin)
  | mem (j : Nat)
  deriving DecidableEq

abbrev Gate := Fin 4 → Wire

def Wire.eval (env : Pin → Nat) (m : Nat → Nat) : Wire → Nat
  | .lit v => v.val
  | .pin i => env i
  | .mem j => m j

def Wire.col : Wire → Nat
  | .lit _ => 0
  | .pin .start => 1
  | .pin .mode => 2
  | .pin (.field _ false _) => 3
  | .pin (.field _ true _) => 4
  | .mem _ => 5

def Wire.addr (n : Nat) : Wire → Nat
  | .pin (.field false _ i) => i.val
  | .pin (.field true _ i) => n + i.val
  | .mem j => j
  | _ => 0

def Wire.imm : Wire → Nat
  | .lit k => k.val
  | _ => 0

structure Machine where
  n : Nat
  big : 64 ≤ n
  table : Nat → Gate
  fits : ∀ q i, (table q i).addr n < 2*n-1

namespace Machine
variable (M : Machine)
abbrev last := 2*M.n-1
abbrev cap := 2*M.n
theorem pos : 0 < M.n := Nat.lt_of_lt_of_le (by decide : 0 < 64) M.big

def fetch (q i : Nat) : Wire := M.table q ⟨i % 4, Nat.mod_lt _ (by decide)⟩

/- All operations of the verifier, including access to the four
   instruction ports, belong to the same finite operation table. -/
def op (t x y : Nat) : Nat :=
  match t with
  | 0 => if x = y then 1 else 0
  | 1 => if x < y then 1 else 0
  | 2 => if x = 1 ∧ y = 1 then 1 else 0
  | 3 => if x = 1 ∨ y = 1 then 1 else 0
  | 4 => if x = 1 then y else 0
  | 5 => if x = 1 then 0 else y
  | 6 => if x = 0 then y else x
  | 7 => M.n
  | 8 => M.last
  | 9 => M.n-1
  | 10 => x % M.n
  | 11 => (x+1) % M.n
  | 12 => (x+1) % M.cap
  | 13 => x-1
  | 14 => (M.fetch x y).col
  | 15 => (M.fetch x y).addr M.n
  | 16 => (M.fetch x y).imm
  | _ => 0

theorem op_bound {x y : Nat} (hx : x < M.cap) (hy : y < M.cap) (t : Nat) :
    M.op t x y < M.cap := by
  have hn := M.big
  have ha := M.fits x ⟨y % 4, Nat.mod_lt _ (by decide)⟩
  have hc : (M.fetch x y).col ≤ 5 := by
    unfold Wire.col
    split <;> decide
  have hi : (M.fetch x y).imm < 64 := by
    unfold Wire.imm
    split
    · exact Fin.isLt _
    · decide
  change (M.fetch x y).addr M.n < 2*M.n-1 at ha
  have hm := Nat.mod_lt x M.pos
  have hs := Nat.mod_lt (x+1) M.pos
  have ht := Nat.mod_lt (x+1) (show 0 < M.cap by unfold cap; omega)
  unfold op
  unfold cap at *
  split <;> first | omega | (unfold last; omega) | (split <;> omega)

def test (r : Reg) : Prop := M.op (r 0) (r 1) (r 2) = r 3

def checks (env : Pin → Nat) (m : Nat → Nat) : Prop :=
  ∀ q, q < M.n → M.test (fun i => (M.table q i).eval env m)

end Machine

inductive Term where
  | k (v : Fin 64)
  | pin (x : Pin)
  | app (a b c : Term)
  deriving DecidableEq

namespace Term

def eval (M : Machine) (env : Pin → Nat) : Term → Nat
  | .k v => v.val
  | .pin i => env i
  | .app a b c => M.op (a.eval M env) (b.eval M env) (c.eval M env)

theorem eval_bound (t : Term) (M : Machine) {e : Pin → Nat} (h : ∀ i, e i < M.cap) :
    t.eval M e < M.cap := by
  induction t with
  | k v =>
    have := M.big
    simp only [eval,Machine.cap]
    omega
  | pin i => exact h i
  | app a b c _ hb hc => exact M.op_bound hb hc _

def tree : Term → List Term
  | .app a b c => .app a b c :: (a.tree ++ b.tree ++ c.tree)
  | t => [t]

theorem self_tree (t : Term) : t ∈ t.tree := by cases t <;> simp [tree]

def wire (ts : List Term) : Term → Wire
  | .k v => .lit v
  | .pin i => .pin i
  | .app a b c => .mem (ts.idxOf (.app a b c))

def gate (ts : List Term) : Term → Gate
  | .app a b c => quad (a.wire ts) (b.wire ts) (c.wire ts) ((.app a b c : Term).wire ts)
  | _ => quad (.lit 0) (.lit 0) (.lit 0) (.lit 1)

def program (root : Term) (q : Nat) : Gate :=
  match root.tree[q]? with
  | some t => t.gate root.tree
  | none => quad (.lit 0) (root.wire root.tree) (.lit 1) (.lit 1)

theorem wire_fits (t : Term) {ts : List Term} {n : Nat} (big : 64 ≤ n)
    (len : ts.length < n) : (t.wire ts).addr n < 2*n-1 := by
  cases t with
  | k i => simp only [wire, Wire.addr]; omega
  | pin i =>
    cases i with
    | start | mode => simp only [wire,Wire.addr]; omega
    | field s g i => cases s <;> simp only [wire,Wire.addr] <;> omega
  | app a b c =>
    simp only [wire,Wire.addr]
    have := List.idxOf_le_length (a := Term.app a b c) (l := ts)
    omega

def machine (root : Term) : Machine where
  n := 64 + root.tree.length
  big := by omega
  table := root.program
  fits := by
    intro q i
    have h (s : Term) := s.wire_fits (ts := root.tree)
      (n := 64 + root.tree.length) (by omega) (by omega)
    have h0 : 0 < 2*(64+root.tree.length)-1 := by omega
    unfold program
    cases root.tree[q]? with
    | some t =>
      cases t <;> simp only [gate, quad] <;>
        repeat' first | exact h _ | exact h0 | split
    | none =>
      simp only [quad]
      repeat' first | exact h _ | exact h0 | split

theorem check_gate (M : Machine) (e m) (ts : List Term) (a b c : Term) :
    M.test (fun i => ((app a b c).gate ts i).eval e m) ↔
      M.op ((a.wire ts).eval e m) ((b.wire ts).eval e m)
        ((c.wire ts).eval e m) = ((app a b c).wire ts).eval e m := Iff.rfl

theorem check_end (M : Machine) (e m) (w : Wire) :
    M.test (fun i => (quad (.lit 0 : Wire) w (.lit 1) (.lit 1) i).eval e m) ↔
      w.eval e m = 1 := by
  change M.op 0 (w.eval e m) 1 = 1 ↔ _
  simp [Machine.op]

theorem check_tree {root : Term} {e m} (h : root.machine.checks e m) (s : Term)
    (hs : s ∈ root.tree) : root.machine.test (fun i => (s.gate root.tree i).eval e m) := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hs
  have hi' := (List.getElem?_eq_some_iff.mp hi).choose
  have z := h i (by change i < 64 + root.tree.length; omega)
  change root.machine.test (fun j => (root.program i j).eval e m) at z
  simpa only [program,hi] using z

theorem sound_wire {root : Term} {e m} (h : root.machine.checks e m) (t : Term)
    (ht : ∀ x ∈ t.tree, x ∈ root.tree) :
    (t.wire root.tree).eval e m = t.eval root.machine e := by
  induction t with
  | k _ | pin _ => rfl
  | app a b c ha hb hc =>
    have g := (check_gate _ _ _ _ _ _ _).mp (check_tree h _ (ht _ (self_tree _)))
    rw [← g,eval]
    rw [ha (fun x hx => ht x (by simp [tree,hx])),
        hb (fun x hx => ht x (by simp [tree,hx])),
        hc (fun x hx => ht x (by simp [tree,hx]))]

theorem sound {root : Term} {e m} (h : root.machine.checks e m) :
    root.eval root.machine e = 1 := by
  have z := h root.tree.length (by change _ < 64 + root.tree.length; omega)
  change root.machine.test (fun j => (root.program root.tree.length j).eval e m) at z
  rw [← sound_wire h root (fun _ hx => hx)]
  apply (check_end _ _ _ _).mp
  simpa only [program,List.getElem?_eq_none (Nat.le_refl _)] using z

def memo (root : Term) (e : Pin → Nat) (i : Nat) : Nat :=
  match root.tree[i]? with
  | none => 0
  | some t => t.eval root.machine e

theorem memo_bound (root : Term) {e : Pin → Nat} (h : ∀ i, e i < root.machine.cap)
    (i : Nat) : root.memo e i < root.machine.cap := by
  unfold memo
  split
  · have := root.machine.big; unfold Machine.cap; omega
  · exact eval_bound _ _ h

theorem memo_wire (root : Term) (e : Pin → Nat) (t : Term) (h : t ∈ root.tree) :
    (t.wire root.tree).eval e (root.memo e) = t.eval root.machine e := by
  cases t with
  | k _ | pin _ => rfl
  | app a b c =>
    have hl := List.idxOf_lt_length_of_mem h
    simp only [wire, Wire.eval, memo, List.getElem?_eq_getElem hl, List.getElem_idxOf hl]

theorem tree_sub (t x y : Term) (hx : x ∈ t.tree) (hy : y ∈ x.tree) : y ∈ t.tree := by
  induction t with
  | k v =>
    simp only [tree,List.mem_singleton] at hx
    subst x; exact hy
  | pin v =>
    simp only [tree,List.mem_singleton] at hx
    subst x; exact hy
  | app a b c ha hb hc =>
    simp only [tree,List.mem_cons,List.mem_append] at hx
    rcases hx with rfl | ((hx | hx) | hx)
    · exact hy
    · simp [tree,ha hx]
    · simp [tree,hb hx]
    · simp [tree,hc hx]

theorem complete {root : Term} {e : Pin → Nat} (he : root.eval root.machine e = 1) :
    root.machine.checks e (root.memo e) := by
  intro i _
  change root.machine.test (fun j => (root.program i j).eval e (root.memo e))
  unfold program
  cases h : root.tree[i]? with
  | none => exact (check_end _ _ _ _).mpr ((memo_wire _ _ _ (self_tree root)).trans he)
  | some t =>
    have ht := List.mem_of_getElem? h
    cases t with
    | k _ | pin _ => rfl
    | app a b c =>
      apply (check_gate _ _ _ _ _ _ _).mpr
      have sub (x : Term) (hx : x ∈ (app a b c).tree) : x ∈ root.tree := by
        exact tree_sub root _ _ ht hx
      rw [memo_wire root e a (sub _ (by simp [tree,self_tree])),
          memo_wire root e b (sub _ (by simp [tree,self_tree])),
          memo_wire root e c (sub _ (by simp [tree,self_tree])),
          memo_wire root e _ ht]
      rfl

end Term
end SQ
