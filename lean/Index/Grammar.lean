import Index.Rows

namespace SQ.Clock

inductive Glyph
  | op (tag : Tag)
  | a | b | c | x | endG
  deriving DecidableEq, Repr
open Glyph
abbrev rep (n : Nat) (d : Glyph) := List.replicate n d

def mark : Glyph → Bool
  | op _ | endG => true
  | _ => false

theorem tags : Full Tag := by
  refine ⟨[.z,.act false,.act true,.temp false,.temp true,.last false,.last true],?_⟩
  rintro (_|(_|_)|(_|_)|(_|_)) <;> simp

theorem glyphs : Full Glyph := by
  obtain ⟨ts,ht⟩ := tags
  refine ⟨(ts.map op) ++ [a,b,c,x,endG],?_⟩
  rintro (_|_|_|_|_|_) <;> simp [ht]

def Row.body : Row → List Glyph
  | .z t => rep (t+1) b
  | .act _ i t => rep (i+1) a ++ rep t b
  | .temp _ r s t => rep r c ++ rep (s+1) a ++ rep t b
  | .last _ k u => [x] ++ rep (k+1) a ++ rep u b

def Row.code (p : Row) : List Glyph := op p.tag :: (p.body ++ [endG])

theorem Row.cells (p : Row) : ∀ y ∈ p.body, mark y = false := by
  cases p <;> simp [body,rep,List.mem_replicate,mark] <;> grind [mark]

theorem Row.unique {p q : Row} (ht : p.tag = q.tag) (hb : p.body = q.body) : p = q := by
  have ha := congrArg (List.count a) hb
  have hc := congrArg (List.count c) hb
  have hd := congrArg (List.count b) hb
  cases p <;> cases q <;> simp [tag] at ht
  all_goals simp [body,rep,List.count_replicate] at ha hc hd
  all_goals simp_all

def Good : Glyph → Glyph → Prop
  | endG,op _ => True
  | op .z,b => True
  | op (.act _),a => True
  | op (.temp _),a | op (.temp _),c => True
  | op (.last _),x => True
  | x,a => True
  | c,c | c,a => True
  | a,a | a,b | a,endG => True
  | b,b | b,endG => True
  | _,_ => False

def Path (d : Glyph) : List Glyph → Glyph → Prop
  | [],e => d = e
  | g :: w,e => Good d g ∧ Path g w e

theorem Path.concat {d e f : Glyph} {u v : List Glyph} (h : Path d u e) (k : Path e v f) :
    Path d (u ++ v) f := by
  induction u generalizing d with
  | nil => cases h; exact k
  | cons g w ih => exact ⟨h.1,ih h.2⟩

theorem Path.loop {d f : Glyph} {w : List Glyph} (h : Path d w f) (s : Good d d)
    (n : Nat) : Path d (rep n d ++ w) f := by
  induction n with
  | zero => exact h
  | succ k ih => rw [rep,List.replicate_succ]; exact ⟨s,ih⟩

theorem Path.B (d : Glyph) (hb : Good d b) (he : Good d endG) (n : Nat) :
    Path d (rep n b ++ [endG]) endG := by
  cases n with
  | zero => exact ⟨he,rfl⟩
  | succ n =>
    rw [rep,List.replicate_succ]
    exact ⟨hb,Path.loop (d := b) (w := [endG]) ⟨trivial,rfl⟩ trivial _⟩

theorem Path.A (d : Glyph) (ha : Good d a) (n t : Nat) :
    Path d (rep (n+1) a ++ (rep t b ++ [endG])) endG := by
  rw [rep,List.replicate_succ]
  exact ⟨ha,(Path.B a trivial trivial _).loop trivial _⟩

theorem Row.legal (p : Row) : Path endG p.code endG := by
  refine ⟨trivial,?_⟩
  cases p with
  | z t =>
    simp only [body,tag,rep,List.replicate_succ,List.cons_append]
    exact ⟨trivial,Path.B b trivial trivial t⟩
  | act l i t =>
    simp only [body,tag,List.append_assoc]
    exact Path.A (op (.act l)) trivial _ _
  | temp l r s t =>
    simp only [body,tag,List.append_assoc]
    cases r with
    | zero => exact Path.A (op (.temp l)) trivial _ _
    | succ r =>
      rw [rep,List.replicate_succ]
      exact ⟨trivial,(Path.A c trivial _ _).loop trivial _⟩
  | last l k u =>
    simp only [body,tag,List.append_assoc]
    exact ⟨trivial,Path.A x trivial _ _⟩

theorem splitB {w : List Glyph} (h : Path b w endG) :
    ∃ t v, w = rep t b ++ endG :: v ∧ Path endG v endG := by
  induction w with
  | nil => cases h
  | cons d w ih =>
    cases d <;> try exact False.elim h.1
    · obtain ⟨t,v,rfl,hv⟩ := ih h.2
      exact ⟨t+1,v,by simp [rep,List.replicate_succ],hv⟩
    · exact ⟨0,w,rfl,h.2⟩

theorem splitA {w : List Glyph} (h : Path a w endG) :
    ∃ i t v, w = rep i a ++ (rep t b ++ endG :: v) ∧ Path endG v endG := by
  induction w with
  | nil => cases h
  | cons d w ih =>
    cases d <;> try exact False.elim h.1
    · obtain ⟨i,t,v,rfl,hv⟩ := ih h.2
      exact ⟨i+1,t,v,by simp [rep,List.replicate_succ],hv⟩
    · obtain ⟨t,v,rfl,hv⟩ := splitB h.2
      exact ⟨0,t+1,v,by simp [rep,List.replicate_succ],hv⟩
    · exact ⟨0,0,w,rfl,h.2⟩

theorem splitC {w : List Glyph} (h : Path c w endG) :
    ∃ r s t v, w = rep r c ++ (rep (s+1) a ++ (rep t b ++ endG :: v)) ∧ Path endG v endG := by
  induction w with
  | nil => cases h
  | cons d w ih =>
    cases d <;> try exact False.elim h.1
    · obtain ⟨s,t,v,rfl,hv⟩ := splitA h.2
      exact ⟨0,s,t,v,by simp [rep,List.replicate_succ],hv⟩
    · obtain ⟨r,s,t,v,rfl,hv⟩ := ih h.2
      exact ⟨r+1,s,t,v,by simp [rep,List.replicate_succ],hv⟩

theorem splitRow {t : Tag} {w : List Glyph} (h : Path (op t) w endG) :
    ∃ p v, op t :: w = Row.code p ++ v ∧ Path endG v endG := by
  cases w with
  | nil => cases h
  | cons d w =>
    cases t with
    | z =>
      cases d <;> try exact False.elim h.1
      obtain ⟨t,v,rfl,hv⟩ := splitB h.2
      exact ⟨.z t,v,by simp [Row.code,Row.tag,Row.body,rep,List.replicate_succ],hv⟩
    | act l =>
      cases d <;> try exact False.elim h.1
      obtain ⟨i,t,v,rfl,hv⟩ := splitA h.2
      exact ⟨.act l i t,v,by simp [Row.code,Row.tag,Row.body,rep,List.replicate_succ],hv⟩
    | temp l =>
      have hw : Path c (d::w) endG := by
        cases d <;> try exact False.elim h.1
        all_goals exact ⟨trivial,h.2⟩
      obtain ⟨r,s,t,v,he,hv⟩ := splitC hw
      refine ⟨.temp l r s t,v,?_,hv⟩
      rw [he]; simp [Row.code,Row.tag,Row.body]
    | last l =>
      cases d <;> try exact False.elim h.1
      cases w with
      | nil => cases h.2
      | cons d w =>
        cases d <;> try exact False.elim h.2.1
        obtain ⟨k,u,v,rfl,hv⟩ := splitA h.2.2
        exact ⟨.last l k u,v,by simp [Row.code,Row.tag,Row.body,rep,List.replicate_succ],hv⟩

theorem extract (w : List Glyph) (h : Path endG w endG) :
    ∃ ps : List Row, w = ps.flatMap Row.code := by
  match w with
  | [] => exact ⟨[],rfl⟩
  | d :: w =>
    cases d <;> try exact False.elim h.1
    obtain ⟨p,v,he,hv⟩ := splitRow h.2
    have hl := congrArg List.length he
    simp [Row.code] at hl
    have hlen : v.length ≤ w.length := by omega
    obtain ⟨ps,hps⟩ := extract v hv
    exact ⟨p :: ps,by rw [he,hps,List.flatMap_cons]⟩
termination_by w.length
decreasing_by simp only [List.length_cons]; simp_all [Row.code]; omega

end SQ.Clock
