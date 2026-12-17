import Index.Plans

namespace SQ.Clock

/- A step can pass over any number of unused stars. A literal is
   consumed. A star stays in place for possible further repetitions. -/
inductive Eat : List Piece → Glyph → Glyph → List Piece → Prop
  | first {d g p} : Eat (one d g :: p) d g p
  | more {d g p} : Eat (many d g :: p) d g (many d g :: p)
  | skip {l y d g p q} : Eat p d g q → Eat (many l y :: p) d g q

namespace Eat
variable {d g : Glyph} {p q : List Piece}

theorem prepend (he : Eat p d g q) {u v : List Glyph} (h : Fits q u v) : Fits p (d::u) (g::v) := by
  induction he with
  | first => exact .first h
  | more => exact .more h
  | skip _ ih => exact .skip (ih h)

theorem legal (he : Eat p d g q) (hs : Shape p) :
    mark d = mark g ∧ Shape q ∧ q.length ≤ p.length ∧ (mark d = true → q.length < p.length) := by
  induction he with
  | first =>
    obtain ⟨⟨h,_⟩,hp⟩ := (shape_cons ..).mp hs
    exact ⟨h,hp,by simp,by simp⟩
  | more =>
    have h := ((shape_cons ..).mp hs).1
    exact ⟨h.1,hs,Nat.le_refl _,fun he => False.elim (Bool.noConfusion (he.symm.trans (h.2 rfl)))⟩
  | skip _ ih =>
    obtain ⟨hm,hq,hl,_⟩ := ih ((shape_cons ..).mp hs).2
    exact ⟨hm,hq,Nat.le.step hl,fun _ => Nat.lt_succ_of_le hl⟩

end Eat

def Allowed (e : Arrow) : Prop :=
  match e.src with
  | none => Plan e.tgt.flag e.left e.right e.tgt.pat
  | some n => e.tgt.flag = n.flag ∧ Eat n.pat e.left e.right e.tgt.pat

theorem Allowed.sound {e : Arrow} (h : Allowed e) : Safe e := by
  obtain ⟨i,t,d,g⟩ := e
  cases i with
  | none =>
    change Plan t.flag d g t.pat at h
    refine ⟨h.marked,(fun _ he => by cases he),?_⟩
    intro r s hh
    obtain ⟨rfl,rfl⟩ := hh
    simp only [eq_seq]
    exact h.correct
  | some n =>
    change t.flag = n.flag ∧ Eat n.pat d g t.pat at h
    obtain ⟨hk,he⟩ := h
    have hh := he.legal n.property.2
    refine ⟨hh.1,?_,?_⟩
    · intro p hp
      cases hp; exact hh.2.2
    · intro r s hist u v hfit
      change Claim t.flag ((r ⋄ read d) ⋄ run read u) ((s ⋄ read g) ⋄ run read v)
      rw [hk,assoc,assoc]
      exact hist _ _ (he.prepend hfit)

abbrev Edge := {e : Arrow // Allowed e}

theorem edges : Full Edge := by
  have ha : Full Arrow := by
    apply Full.map (fun p : Option Node × Node × Glyph × Glyph => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩)
      _ (nodes.opt.prod (nodes.prod (glyphs.prod glyphs)))
    intro e; exact ⟨(e.src,e.tgt,e.left,e.right),rfl⟩
  exact ha.sub

abbrev Edge.pick (e : Edge) (b : Bool) : Glyph := if b then e.val.right else e.val.left

theorem Edge.marked (e : Edge) (b : Bool) : mark (e.pick b) = mark e.val.left := by
  cases b
  · rfl
  · exact e.property.sound.labels.symm

def Done (p : List Piece) : Prop := ∀ t ∈ p, t.1 = true

theorem done_iff (p : List Piece) : Done p ↔ Fits p [] [] := by
  induction p with
  | nil => exact ⟨fun _ => .nil,fun _ => by simp [Done]⟩
  | cons t p ih =>
    obtain ⟨b,d,g⟩ := t
    cases b with
    | false =>
      constructor
      · intro h; cases h _ List.mem_cons_self
      · intro h; cases h
    | true =>
      constructor
      · intro h; exact .skip (ih.mp (fun _ ht => h _ (List.mem_cons_of_mem _ ht)))
      · intro h
        cases h with
        | skip k => simpa [Done] using ih.mpr k

end SQ.Clock
