import Index.Read

namespace SQ.Clock

abbrev Piece := Bool × Glyph × Glyph
abbrev one (d e : Glyph) : Piece := (false,d,e)
abbrev many (d e : Glyph) : Piece := (true,d,e)
abbrev lit (d : Glyph) := one d d
abbrev anyN (d : Glyph) := many d d

inductive Fits : List Piece → List Glyph → List Glyph → Prop
  | nil : Fits [] [] []
  | first {d e p u v} : Fits p u v → Fits (one d e :: p) (d :: u) (e :: v)
  | skip {d e p u v} : Fits p u v → Fits (many d e :: p) u v
  | more {d e p u v} : Fits (many d e :: p) u v → Fits (many d e :: p) (d::u) (e::v)

def All (p : List Piece) (P : List Glyph → List Glyph → Prop) : Prop :=
  ∀ u v, Fits p u v → P u v

theorem all_nil (P : List Glyph → List Glyph → Prop) : All [] P ↔ P [] [] := by
  constructor
  · intro h; exact h _ _ .nil
  · intro h u v f; cases f; exact h

theorem all_one (P : List Glyph → List Glyph → Prop) (d e : Glyph) (p : List Piece) :
    All (one d e :: p) P ↔ All p (fun u v => P (d::u) (e::v)) := by
  constructor
  · intro h u v f; exact h _ _ (.first f)
  · intro h u v f; cases f with | first t => exact h _ _ t

theorem Fits.stars {p : List Piece} {u v : List Glyph} (f : Fits p u v)
    (d e : Glyph) (n : Nat) :
    Fits (many d e :: p) (rep n d ++ u) (rep n e ++ v) := by
  induction n with
  | zero => exact .skip f
  | succ n ih =>
    simp only [rep,List.replicate_succ,List.cons_append]
    exact .more ih

theorem Fits.split {p : List Piece} {u v : List Glyph} {d e : Glyph}
    (f : Fits (many d e :: p) u v) :
    ∃ n u' v', Fits p u' v' ∧ u = rep n d ++ u' ∧ v = rep n e ++ v' := by
  induction u generalizing v with
  | nil =>
    cases f with
    | skip h => exact ⟨0,_,_,h,rfl,rfl⟩
  | cons g u ih =>
    cases f with
    | skip h => exact ⟨0,_,_,h,rfl,rfl⟩
    | more h =>
      obtain ⟨n,u',v',t,rfl,rfl⟩ := ih h
      exact ⟨n+1,u',v',t,by simp [rep,List.replicate_succ],by simp [rep,List.replicate_succ]⟩

theorem all_many (P : List Glyph → List Glyph → Prop) (d e : Glyph) (p : List Piece) :
    All (many d e :: p) P ↔
      ∀ n, All p (fun u v => P (rep n d ++ u) (rep n e ++ v)) := by
  constructor
  · intro h n u v f; exact h _ _ (f.stars _ _ _)
  · intro h u v f
    obtain ⟨n,u',v',t,rfl,rfl⟩ := f.split
    exact h n _ _ t

def Shape (p : List Piece) : Prop :=
  ∀ x ∈ p, mark x.2.1 = mark x.2.2 ∧ (x.1 = true → mark x.2.1 = false)

theorem shape_cons (d e : Glyph) (m : Bool) (p : List Piece) :
    Shape ((m,d,e) :: p) ↔
    (mark d = mark e ∧ (m = true → mark d = false)) ∧ Shape p := by simp [Shape]

def Node := {n : Bool × List Piece // n.2.length ≤ 24 ∧ Shape n.2}
abbrev Node.flag (n : Node) := n.val.1
abbrev Node.pat (n : Node) := n.val.2
theorem nodes : Full Node := by
  have hf := (Full.bool.prod (Full.listLe 24 (Full.bool.prod (glyphs.prod glyphs))))
  let pack := fun v : Bool × {p : List Piece // p.length ≤ 24} => (v.1,v.2.val)
  obtain ⟨ys,hy⟩ := Full.image pack hf
  let ok : Bool × List Piece → Prop := fun v => v.2.length ≤ 24 ∧ Shape v.2
  classical
  let xs := ys.filter fun v => decide (ok v)
  have legal : ∀ v ∈ xs, ok v :=
    fun v h => of_decide_eq_true (List.mem_filter.mp h).2
  refine ⟨xs.attach.map (fun v => ⟨v.val,legal _ v.property⟩),?_⟩
  rintro ⟨⟨b,p⟩,hp⟩
  have hm : (b,p) ∈ xs := List.mem_filter.mpr
    ⟨(hy _).mpr ⟨(b,⟨p,hp.1⟩),rfl⟩,decide_eq_true hp⟩
  exact List.mem_map.mpr ⟨⟨_,hm⟩,List.mem_attach _ _,rfl⟩

variable {S : Type}

def Claim (kill : Bool) (r s : Rel S) : Prop := r = if kill then bot else s

theorem Claim.left {kill : Bool} {r s : Rel S} (h : Claim kill r s) (p : Rel S) :
    Claim kill (p ⋄ r) (p ⋄ s) := by
  cases kill <;> simp [Claim] at h ⊢ <;> simp [h]

def History : Option Node → Rel Store → Rel Store → Prop
  | none => fun r s => r = Eq ∧ s = Eq
  | some n => fun r s => All n.pat (fun u v =>
      Claim n.flag (r ⋄ run read u) (s ⋄ run read v))

structure Arrow where
  src : Option Node
  tgt : Node
  left : Glyph
  right : Glyph

structure Safe (e : Arrow) : Prop where
  labels : mark e.left = mark e.right
  drop : ∀ n, e.src = some n → e.tgt.pat.length ≤ n.pat.length ∧
    (mark e.left = true → e.tgt.pat.length < n.pat.length)
  preserve : ∀ r s, History e.src r s →
    History (some e.tgt) (r ⋄ read e.left) (s ⋄ read e.right)

end SQ.Clock
