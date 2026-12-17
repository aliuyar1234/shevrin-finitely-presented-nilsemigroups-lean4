import Index.Core

namespace SQ.Clock

inductive Tag
  | z
  | act (l : Bool)
  | temp (l : Bool)
  | last (l : Bool)
  deriving DecidableEq, Repr

inductive Row
  | z (t : Nat)
  | act (l : Bool) (i t : Nat)
  | temp (l : Bool) (r s t : Nat)
  | last (l : Bool) (k u : Nat)
  deriving DecidableEq, Repr

namespace Row

def cap : Row → Nat
  | z t => t
  | act _ i t => i+t
  | temp _ r s t => r+s+t
  | last _ k u => k+1+u

def tag : Row → Tag
  | z _ => .z
  | act l .. => .act l
  | temp l .. => .temp l
  | last l .. => .last l

end Row

def tagIn : Tag → Option Bool
  | .last l => some l
  | _ => none

def tagOut : Tag → Option Bool
  | .temp l => some l
  | _ => none

inductive State
  | free (time : Nat)
  | active (time i : Nat)
  | mid (l : Bool) (time i r : Nat)
  deriving DecidableEq

def input (v i : Nat) : State :=
  if i = 0 then .free v else .active v i

def output (l : Bool) (v i : Nat) : State :=
  if l then .active (v+1) (i+1) else .free (v+1)

def clock : Row → Rel State
  | .z t => fun x y => ∃ v, x = .free v ∧ y = .free (v+1) ∧ v ≤ t
  | .act l i t => fun x y => ∃ v, x = input v i ∧ y = output l v i ∧ i ≤ v ∧ v ≤ i+t
  | .temp l r s t => fun x y => ∃ v, x = input v (r+s) ∧ y = .mid l (v+1) (r+s) r ∧
                        r+s ≤ v ∧ v ≤ r+s+t
  | .last l k u => fun x y => ∃ v i, x = .mid l v i k ∧ y = output l v (i+1) ∧
                        i+1 ≤ v ∧ v ≤ k+1+u

def port : State → Option Bool
  | .mid l .. => some l
  | _ => none

@[simp] theorem port_input (v i : Nat) : port (input v i) = none := by
  simp [input]; split <;> rfl
@[simp] theorem port_output (l : Bool) (v i : Nat) : port (output l v i) = none := by
  cases l <;> rfl

theorem clock_port {a : Row} {x y : State} (h : clock a x y) :
    port x = tagIn a.tag ∧ port y = tagOut a.tag := by
  cases a with
  | z t => obtain ⟨v,rfl,rfl,_⟩ := h; exact ⟨rfl,rfl⟩
  | act l i t => obtain ⟨v,rfl,rfl,_⟩ := h; exact ⟨port_input _ _,port_output ..⟩
  | temp l r s t => obtain ⟨v,rfl,rfl,_⟩ := h; exact ⟨port_input _ _,rfl⟩
  | last l k u => obtain ⟨v,i,rfl,rfl,_⟩ := h; exact ⟨rfl,port_output ..⟩

theorem clock_pair (l : Bool) (r s t k u : Nat) (x y : State) :
    (clock (.temp l r s t) ⋄ clock (.last l k u)) x y ↔
    r = k ∧ ∃ v, x = input v (r+s) ∧ y = output l (v+1) (r+s+1) ∧
      r+s ≤ v ∧ v ≤ r+s+t ∧ v ≤ k+u := by
  constructor
  · rintro ⟨_,⟨v,hx,rfl,h1,h2⟩,w,i,he,hy,_,h3⟩
    cases he
    exact ⟨rfl,v,hx,hy,h1,h2,by omega⟩
  · rintro ⟨rfl,v,hx,hy,h1,h2,h3⟩
    exact ⟨_,⟨v,hx,rfl,h1,h2⟩,_,_,rfl,hy,by omega,by omega⟩

structure Laws {S : Type} (g : Row → Rel S) : Prop where
  shape : ∀ a b, tagOut a.tag ≠ tagIn b.tag → g a ⋄ g b = bot
  start : ∀ t, g (.z t) = g (.act false 0 t)
  noZero : ∀ l i t u, g (.act true i t) ⋄ g (.act l 0 u) = bot
  noSucc : ∀ l i t j u, g (.act false i t) ⋄ g (.act l (j+1) u) = bot
  thin : ∀ i t, g (.act false i t) ⋄ g (.z 0) = bot
  take : ∀ i t u, g (.act false i t) ⋄ g (.z (u+1)) =
    g (.temp false 0 i t) ⋄ g (.last false 0 u)
  move : ∀ l r s t k u, g (.temp l r (s+1) t) ⋄ g (.last l k (u+1)) =
    g (.temp l (r+1) s t) ⋄ g (.last l (k+1) u)
  left0 : ∀ l s t k u, g (.temp l 0 s t) ⋄ g (.last l (k+1) u) = bot
  right0 : ∀ l r s t u, g (.temp l (r+1) s t) ⋄ g (.last l 0 u) = bot
  full : ∀ l r s t k, g (.temp l r (s+1) t) ⋄ g (.last l k 0) = bot
  give : ∀ l i t k u, g (.temp l i 0 t) ⋄ g (.last l k u) =
    g (.act true i t) ⋄ g (.act l (k+1) u)

theorem sound : Laws clock where
  shape := by
    intro a b h
    apply rel_ext
    intro x y
    exact iff_of_false (fun ⟨_,ha,hb⟩ =>
      h ((clock_port ha).2.symm.trans (clock_port hb).1)) id
  start := by
    intro t; apply rel_ext
    simp [clock,input,output]
  noZero := by
    intro l i t u; apply rel_ext
    intro x y
    refine iff_of_false ?_ id
    rintro ⟨_,⟨v,_,rfl,_⟩,w,he,_⟩
    simp [output,input] at he
  noSucc := by
    intro l i t j u; apply rel_ext
    intro x y
    refine iff_of_false ?_ id
    rintro ⟨_,⟨v,_,rfl,_⟩,w,he,_⟩
    simp [output,input] at he
  thin := by
    intro i t; apply rel_ext
    intro x y
    refine iff_of_false ?_ id
    rintro ⟨_,⟨v,_,rfl,_⟩,w,he,_,hw⟩
    simp [output] at he
    omega
  take := by
    intro i t u; apply rel_ext
    intro x y
    rw [clock_pair]
    simp only [Nat.zero_add,true_and]
    constructor
    · rintro ⟨_,⟨v,hx,rfl,h1,h2⟩,w,he,hy,h3⟩
      simp [output] at he
      subst w
      exact ⟨v,hx,hy,h1,h2,by omega⟩
    · rintro ⟨v,hx,hy,h1,h2,h3⟩
      exact ⟨_,⟨v,hx,rfl,h1,h2⟩,v+1,rfl,hy,by omega⟩
  move := by
    intro l r s t k u; apply rel_ext
    intro x y
    rw [clock_pair,clock_pair,show r+1+s = r+(s+1) by omega,show k+1+u = k+(u+1) by omega]
    simp
  left0 := by
    intro l s t k u; apply rel_ext
    simp [clock_pair,bot]
  right0 := by
    intro l r s t u; apply rel_ext
    simp [clock_pair,bot]
  full := by
    intro l r s t k; apply rel_ext
    intro x y
    rw [clock_pair]
    exact iff_of_false (fun ⟨e,_,_,_,h1,_,h2⟩ => by omega) id
  give := by
    intro l i t k u; apply rel_ext
    intro x y
    rw [clock_pair]
    constructor
    · rintro ⟨rfl,v,hx,hy,h1,h2,h3⟩
      exact ⟨_,⟨v,hx,rfl,h1,h2⟩,v+1,rfl,hy,by omega,by omega⟩
    · rintro ⟨_,⟨v,hx,rfl,h1,h2⟩,w,he,hy,_,h3⟩
      simp [output,input] at he
      obtain ⟨rfl,rfl⟩ := he
      exact ⟨rfl,v,hx,hy,h1,h2,by omega⟩

theorem survives (t k v : Nat) (h : v+k ≤ t+1) :
    run clock (List.replicate k (.z t)) (.free v) (.free (v+k)) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,run_cons,show v+k.succ = v+1+k by omega]
    exact ⟨_,⟨v,rfl,rfl,by omega⟩,ih _ (by omega)⟩

end SQ.Clock
