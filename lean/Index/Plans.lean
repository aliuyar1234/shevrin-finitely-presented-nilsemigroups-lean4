import Index.Pattern

namespace SQ.Clock
open Glyph
variable {S : Type}

abbrev atRow (g : Glyph → Rel S) (p : Row) := run g p.code

theorem read_laws : Laws (atRow read) where
  shape := by intro d e h; simp [atRow,sound.shape d e h]
  start := by intro t; simp [atRow,sound.start]
  noZero := by intro l i t u; simp [atRow,sound.noZero]
  noSucc := by intro l i t j u; simp [atRow,sound.noSucc]
  thin := by intro i t; simp [atRow,sound.thin]
  take := by intro i t u; simp [atRow,sound.take]
  move := by intro l r s t k u; simp [atRow,sound.move]
  left0 := by intro l s t k u; simp [atRow,sound.left0]
  right0 := by intro l r s t u; simp [atRow,sound.right0]
  full := by intro l r s t k; simp [atRow,sound.full]
  give := by intro l i t k u; simp [atRow,sound.give]

theorem rep_push (n : Nat) (d : Glyph) (u : List Glyph) :
    rep n d ++ d::u = d::(rep n d ++ u) := by
  calc
    _ = (rep n d ++ [d]) ++ u := by simp
    _ = d::(rep n d ++ u) := by rw [← List.replicate_succ',List.replicate_succ,List.cons_append]

def block (t : Tag) (r s i j : Nat) : List Glyph :=
  op t :: (rep r x ++ (rep s c ++ (rep i a ++ (rep j b ++ [endG]))))

theorem onBlock (p : Row) : ∃ r s i j, p.code = block p.tag r s i j := by
  cases p with
  | z t => exact ⟨0,0,0,t+1,rfl⟩
  | act l i t => exact ⟨0,0,i+1,t,by simp [Row.code,Row.body,block,rep]⟩
  | temp l r s t => exact ⟨0,r,s+1,t,by simp [Row.code,Row.body,block,rep]⟩
  | last l k u => exact ⟨1,0,k+1,u,by simp [Row.code,Row.body,block,rep]⟩

theorem readBlock {t : Tag} {r s i j : Nat} {y z : Store} (h : run read (block t r s i j) y z) :
    ∃ p : Row, p.tag = t ∧ embed (clock p) y z := by
  let w := rep r x ++ (rep s c ++ (rep i a ++ rep j b))
  have wh : ∀ d ∈ w, mark d = false := by
    simp [w,rep,List.mem_replicate]; grind [mark]
  have hw : block t r s i j = op t :: (w ++ [endG]) := by simp [block,w]
  have hh := read_feed h
  rw [hw,run_cons,run_app,run_cons,run_nil,seq_eq] at hh
  obtain ⟨_,⟨q,hq,rfl⟩,fr,hfr,q',v,p,he,hz,hc⟩ := hh
  rw [feed_cells wh,List.nil_append] at hfr
  subst fr
  obtain ⟨rfl,ht,_⟩ := Store.inner.inj he
  exact ⟨p,ht.symm,q,v,hq,hz,hc⟩

theorem blockStop (t t' : Tag) (he : tagOut t ≠ tagIn t') (r s i j u v n m : Nat) :
    run read (block t r s i j) ⋄ run read (block t' u v n m) = bot := by
  apply rel_ext; intro y z
  refine iff_of_false ?_ id
  rintro ⟨d,h1,h2⟩
  obtain ⟨p,rfl,hp⟩ := readBlock h1
  obtain ⟨q,rfl,hq⟩ := readBlock h2
  have hn : (embed (clock p) ⋄ embed (clock q)) y z := ⟨d,hp,hq⟩
  rw [embed_comp,sound.shape p q he,embed_bot] at hn
  exact hn

/- Each constructor lists the first pair and the remaining pattern.
   A true bit requests a ban. -/
inductive Plan : Bool → Glyph → Glyph → List Piece → Prop
  | boundary (t u : Tag) (h : tagOut t ≠ tagIn u) :
    Plan true (op t) (op t)
      [anyN x,anyN c,anyN a,anyN b,lit endG,lit (op u),
       anyN x,anyN c,anyN a,anyN b,lit endG]
  | init : Plan false (op .z) (op (.act false)) [one b a,anyN b,lit endG]
  | zero (l : Bool) : Plan true (op (.act true)) (op (.act true))
      [lit a,anyN a,anyN b,lit endG,lit (op (.act l)),lit a,anyN b,lit endG]
  | succ (l : Bool) : Plan true (op (.act false)) (op (.act false))
      [lit a,anyN a,anyN b,lit endG,lit (op (.act l)),lit a,lit a,anyN a,anyN b,lit endG]
  | thin : Plan true (op (.act false)) (op (.act false))
      [lit a,anyN a,anyN b,lit endG,lit (op .z),lit b,lit endG]
  | take : Plan false (op (.act false)) (op (.temp false))
      [lit a,anyN a,anyN b,lit endG,one (op .z) (op (.last false)),one b x,one b a,anyN b,lit endG]
  | move (l : Bool) : Plan false (op (.temp l)) (op (.temp l))
      [anyN c,one a c,lit a,anyN a,anyN b,lit endG,
       lit (op (.last l)),lit x,lit a,anyN a,one b a,anyN b,lit endG]
  | left (l : Bool) : Plan true (op (.temp l)) (op (.temp l))
      [lit a,anyN a,anyN b,lit endG,lit (op (.last l)),lit x,lit a,lit a,anyN a,anyN b,lit endG]
  | right (l : Bool) : Plan true (op (.temp l)) (op (.temp l))
      [lit c,anyN c,lit a,anyN a,anyN b,lit endG,lit (op (.last l)),lit x,lit a,anyN b,lit endG]
  | full (l : Bool) : Plan true (op (.temp l)) (op (.temp l))
      [anyN c,lit a,lit a,anyN a,anyN b,lit endG,lit (op (.last l)),lit x,lit a,anyN a,lit endG]
  | give (l : Bool) : Plan false (op (.temp l)) (op (.act true))
      [many c a,lit a,anyN b,lit endG,one (op (.last l)) (op (.act l)),
       one x a,lit a,anyN a,anyN b,lit endG]

namespace Plan
variable {k : Bool} {d g : Glyph} {p : List Piece}

theorem marked (h : Plan k d g p) : mark d = mark g := by cases h <;> rfl

theorem bounded (h : Plan k d g p) : p.length ≤ 24 ∧ Shape p := by
  cases h <;> simp [Shape,anyN,lit,many,one,mark]

theorem correct (h : Plan k d g p) :
    All p (fun u v => Claim k (run read (d::u)) (run read (g::v))) := by
  cases h <;> simp only [anyN,lit,all_many,all_one,all_nil,Claim,Bool.false_eq_true,ite_false,ite_true]
  case boundary t u ht =>
    have ok := blockStop _ _ ht
    simp [block] at ok ⊢
    exact ok
  case init => have ok := read_laws.start; simpa [atRow,Row.code,Row.tag,Row.body,rep,List.replicate_succ] using ok
  case zero l => have ok := read_laws.noZero l; simpa [atRow,Row.code,Row.tag,Row.body,rep,List.replicate_succ] using ok
  case succ l => have ok := read_laws.noSucc l; simpa [atRow,Row.code,Row.tag,Row.body,rep,List.replicate_succ] using ok
  case thin => have ok := read_laws.thin; simpa [atRow,Row.code,Row.tag,Row.body,rep,List.replicate_succ] using ok
  case take => have ok := read_laws.take; simpa [atRow,Row.code,Row.tag,Row.body,rep,List.replicate_succ] using ok
  case move l =>
    simp only [rep_push]
    simpa [atRow,Row.code,Row.tag,Row.body,rep,List.replicate_succ] using read_laws.move l
  case left l => simpa [atRow,Row.code,Row.tag,Row.body,rep,List.replicate_succ] using read_laws.left0 l
  case right l => simpa [atRow,Row.code,Row.tag,Row.body,rep,List.replicate_succ] using read_laws.right0 l
  case full l => simpa [atRow,Row.code,Row.tag,Row.body,rep,List.replicate_succ] using read_laws.full l
  case give l =>
    simp only [rep_push]
    simpa [atRow,Row.code,Row.tag,Row.body,rep,List.replicate_succ] using read_laws.give l

end Plan
end SQ.Clock
