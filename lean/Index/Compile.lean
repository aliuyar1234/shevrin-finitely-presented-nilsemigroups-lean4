import Index.Control

namespace SQ.Clock
open Letter
variable {S : Type} {f : Letter → Rel S}

abbrev raw (f : Letter → Rel S) (d : Glyph) := f (.plain d)

theorem shift (h : Valid system f) (e : Edge) {d g : Glyph} {p : List Piece} {u v : List Glyph}
    (walk : Eat e.val.tgt.pat d g p)
    (ih : ∀ z : Edge, z.val.tgt.pat = p →
      Claim z.val.tgt.flag (f (head z false) ⋄ run (raw f) u)
        (f (head z true) ⋄ run (raw f) v)) :
    Claim e.val.tgt.flag (f (head e false) ⋄ run (raw f) (d::u))
      (f (head e true) ⋄ run (raw f) (g::v)) := by
  obtain ⟨_,hs,hlen,_⟩ := walk.legal e.val.tgt.property.2
  let t : Node := ⟨(e.val.tgt.flag,p),Nat.le_trans hlen e.val.tgt.property.1,hs⟩
  let z : Edge := ⟨⟨some e.val.tgt,t,d,g⟩,rfl,walk⟩
  have ih' := (ih z rfl).left (f (lock e))
  rw [← assoc,← assoc,← advance h e z false rfl,← advance h e z true rfl,assoc,assoc] at ih'
  exact ih'

def Residue (p q : List Piece) : Prop :=
  (Fits p [] [] → Fits q [] []) ∧ ∀ d g r, Eat p d g r → Eat q d g r

theorem Residue.refl (p : List Piece) : Residue p p :=
  ⟨id,fun _ _ _ h => h⟩

theorem finish (h : Valid system f) {p : List Piece} {u v : List Glyph} (k : Fits p u v)
    (e : Edge) (sub : Residue p e.val.tgt.pat) :
    Claim e.val.tgt.flag (f (head e false) ⋄ run (raw f) u)
      (f (head e true) ⋄ run (raw f) v) := by
  induction k generalizing e with
  | nil =>
    rw [run_nil,seq_eq,seq_eq]
    exact end_head h e (sub.1 .nil)
  | first _ ih =>
    refine shift h e (sub.2 _ _ _ .first) ?_
    intro z hz
    exact ih z (by rw [hz]; exact Residue.refl _)
  | skip _ ih =>
    exact ih e ⟨fun hf => sub.1 (.skip hf),fun _ _ _ hf => sub.2 _ _ _ (.skip hf)⟩
  | more _ ih =>
    refine shift h e (sub.2 _ _ _ .more) ?_
    intro z hz
    exact ih z (by rw [hz]; exact Residue.refl _)

theorem compile (h : Valid system f) {kill : Bool} {d g : Glyph} {p : List Piece}
    (plan : Plan kill d g p) :
    All p (fun u v =>
      Claim kill (run (raw f) (d::u)) (run (raw f) (g::v))) := by
  let t : Node := ⟨(kill,p),plan.bounded⟩
  let e : Edge := ⟨⟨none,t,d,g⟩,plan⟩
  intro u v hh
  have hh' := finish h hh e (Residue.refl _)
  rw [← begin_head h e false rfl,← begin_head h e true rfl] at hh'
  exact hh'

end SQ.Clock
