import Index.Grammar

namespace SQ.Clock
open Glyph

inductive Store
  | outer (s : State)
  | inner (s : State) (tag : Tag) (body : List Glyph)

open Store

def prev : Store → Glyph
  | outer _ => endG
  | inner _ t u => u.getLast?.getD (op t)

def feed : Glyph → Rel Store
  | op t => fun p q => ∃ s, p = outer s ∧ q = inner s t []
  | endG => fun p q => ∃ s s', ∃ r : Row, p = inner s r.tag r.body ∧ q = outer s' ∧ clock r s s'
  | d => fun p q => ∃ s t v, p = inner s t v ∧ q = inner s t (v ++ [d])

def read (d : Glyph) : Rel Store := fun p q => Good (prev p) d ∧ feed d p q

theorem feed_prev {d : Glyph} {p q : Store} (h : feed d p q) : prev q = d := by
  cases d with
  | op _ => obtain ⟨s,_,rfl⟩ := h; rfl
  | endG => obtain ⟨s,s',r,_,rfl,_⟩ := h; rfl
  | _ =>
    obtain ⟨s,t,v,_,rfl⟩ := h
    simp [prev,List.getLast?_append]

theorem read_stop {d e : Glyph} (h : ¬ Good d e) : read d ⋄ read e = bot := by
  apply rel_ext; intro p q
  exact iff_of_false (fun ⟨_,⟨_,he⟩,hf,_⟩ => h ((feed_prev he) ▸ hf)) id

theorem read_feed {w : List Glyph} {p q : Store} (h : run read w p q) : run feed w p q := by
  induction w generalizing p with
  | nil => exact h
  | cons d w ih =>
    obtain ⟨z,hd,hz⟩ := h
    exact ⟨z,hd.2,ih hz⟩

theorem path_read {w : List Glyph} {p q : Store} {d : Glyph}
    (h : Path (prev p) w d) (k : run feed w p q) : run read w p q := by
  induction w generalizing p with
  | nil => exact k
  | cons d w ih =>
    obtain ⟨z,hz,hk⟩ := k
    exact ⟨z,⟨h.1,hz⟩,ih (by rw [feed_prev hz]; exact h.2) hk⟩

theorem feed_cells {w : List Glyph} (h : ∀ y ∈ w, mark y = false)
    (s : State) (t : Tag) (v : List Glyph) (q : Store) :
    run feed w (inner s t v) q ↔ q = inner s t (v ++ w) := by
  induction w generalizing v with
  | nil => simp [eq_comm]
  | cons d w ih =>
    have hd := h _ List.mem_cons_self
    have hh := fun v' => ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) v'
    have hk (z : Store) : feed d (inner s t v) z ↔ z = inner s t (v ++ [d]) := by
      cases d <;> try cases hd
      all_goals
        constructor
        · rintro ⟨_,_,_,he,rfl⟩; cases he; rfl
        · intro he; exact ⟨s,t,v,rfl,he⟩
    simp [seqR,hk,hh]

def embed (r : Rel State) : Rel Store := fun p q =>
  ∃ s s', p = outer s ∧ q = outer s' ∧ r s s'

@[simp] theorem embed_bot : embed bot = bot := by
  apply rel_ext; simp [embed,bot]

@[simp] theorem embed_comp (r s : Rel State) : embed r ⋄ embed s = embed (r ⋄ s) := by
  apply rel_ext
  intro p q
  constructor
  · rintro ⟨_,⟨x,y,hx,rfl,h1⟩,z,t,he,ht,h2⟩
    cases he
    exact ⟨_,_,hx,ht,_,h1,h2⟩
  · rintro ⟨x,y,hx,hy,z,h1,h2⟩
    exact ⟨_,⟨x,z,hx,rfl,h1⟩,z,y,rfl,hy,h2⟩

theorem feed_code (r : Row) : run feed r.code = embed (clock r) := by
  apply rel_ext; intro p q
  simp only [Row.code,run_cons,run_app,run_nil,seq_eq]
  constructor
  · rintro ⟨_,⟨s,hp,rfl⟩,z,hz,s',t,r',he,hq,hc⟩
    rw [feed_cells r.cells,List.nil_append] at hz
    subst z
    obtain ⟨rfl,ht,hb⟩ := Store.inner.inj he
    obtain rfl := Row.unique ht hb
    exact ⟨s,t,hp,hq,hc⟩
  · rintro ⟨s,t,hp,hq,hc⟩
    exact ⟨_,⟨s,hp,rfl⟩,_,(feed_cells r.cells s r.tag [] (inner s r.tag r.body)).mpr (by rw [List.nil_append]),
      s,t,r,rfl,hq,hc⟩

@[simp] theorem read_code (r : Row) : run read r.code = embed (clock r) := by
  apply rel_ext; intro p q
  rw [← feed_code]
  constructor
  · exact read_feed
  · intro h
    refine path_read (d := endG) ?_ h
    rw [feed_code] at h
    obtain ⟨s,t,rfl,_⟩ := h
    exact r.legal

end SQ.Clock
