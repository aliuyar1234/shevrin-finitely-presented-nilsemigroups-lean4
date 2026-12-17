import Index.Restore
import Index.Programs
import Square.Wings

namespace SQ.Clock
open Glyph

variable {S : Type} {f : Letter → Rel S}

theorem follows (h : Valid system f) (d e : Glyph)
    (hn : raw f d ⋄ raw f e ≠ bot) : Good d e := by
  exact Classical.byContradiction (fun he => hn (h.stop (BanTwo.syntaxBan he)))

theorem follows_word (h : Valid system f) (d e : Glyph) (w : List Glyph)
    (hn : run (raw f) (d::(w ++ [e])) ≠ bot) : Path d (w ++ [e]) e := by
  induction w generalizing d with
  | nil =>
    simp only [List.nil_append,run_cons,run_nil,seq_eq] at hn
    exact ⟨follows h _ _ hn,rfl⟩
  | cons g w ih =>
    exact ⟨follows h _ _ (Laws.firstPair hn),ih _ (Laws.rightPart hn)⟩

theorem across {e : Glyph} {w : List Glyph}
    (h : Repeats system ((w ++ [e]).map Letter.plain)) : Path e (w ++ [e]) e := by
  obtain ⟨S,f,hf,hn⟩ := h.twice
  rw [← List.map_append,run_map,List.append_assoc] at hn
  exact follows_word hf e e w (run_right hn)

abbrev Repeated (w : List Glyph) := Repeats system (w.map Letter.plain)

theorem Repeated.rotate {u v : List Glyph} (h : Repeated (u ++ v)) : Repeated (v ++ u) := by
  unfold Repeated at *
  rw [List.map_append] at h ⊢
  exact h.rotate

theorem repeated_rows {w : List Glyph} (h : Repeated w) (hm : HasMark mark w) :
    ∃ ps : List Row, ps ≠ [] ∧ Repeated (ps.flatMap Row.code) := by
  have ex : ∃ v, Repeated v ∧ v ≠ [] ∧ Path endG v endG := by
    obtain ⟨d,hd,hm⟩ := hm
    obtain ⟨u,v,rfl⟩ := List.append_of_mem hd
    cases d <;> try cases hm
    · rename_i t
      have hp := Repeated.rotate h
      have ne : (op t :: v) ++ u ≠ [] := by simp
      obtain ⟨s,e,he⟩ := unsnoc ne
      have hh := hp
      rw [he] at hh
      have hh' := across hh
      rw [← he] at hh'
      have hg : Good e (op t) := hh'.1
      have ek : e = endG := by
        cases e <;> try first | rfl | contradiction
        rename_i tag; cases tag <;> cases hg
      rw [ek] at hh'
      exact ⟨_,hp,ne,hh'⟩
    · rw [← List.singleton_append,← List.append_assoc] at h
      have hp := Repeated.rotate h
      rw [← List.append_assoc] at hp
      exact ⟨_,hp,by simp,across hp⟩
  obtain ⟨v,hv,hn,hp⟩ := ex
  obtain ⟨ps,rfl⟩ := extract _ hp
  exact ⟨ps,by intro he; simp [he] at hn,hv⟩

theorem cap_exists (ps : List Row) : ∃ N, Laws.Bounded N ps := by
  induction ps with
  | nil => exact ⟨0,by simp [Laws.Bounded]⟩
  | cons p ps ih =>
    obtain ⟨N,h⟩ := ih
    refine ⟨N+p.cap,(Laws.bounded_cons ..).mpr ⟨by omega,?_⟩⟩
    intro q hq; have := h q hq; omega

theorem bounded_copies {ps : List Row} {N : Nat} (h : Laws.Bounded N ps) (n : Nat) :
    Laws.Bounded N (copies ps n) := by
  induction n with
  | zero => simp [Laws.Bounded]
  | succ n ih =>
    rw [copies_succ]
    intro p hp
    rcases List.mem_append.mp hp with he | he
    · exact h _ he
    · exact ih _ he

theorem no_cycle (w : List Letter) (hm : HasMark marker w) : ¬ Repeats system w := by
  intro hp
  obtain ⟨v,hv,hv'⟩ := raw_repeat hp hm
  obtain ⟨ps,hps,hh⟩ := repeated_rows hv hv'
  obtain ⟨N,hN⟩ := cap_exists ps
  let n := 2*N+5
  obtain ⟨S,f,h,hn⟩ := hh n (by unfold n; omega)
  rw [← copies_map,← copies_flatMap,run_map,run_flat] at hn
  have hl := (implemented h).bound _ (bounded_copies hN n) hn
  rw [copies_length] at hl
  have hpos : 1 ≤ ps.length := by cases ps <;> simp_all
  have := Nat.mul_le_mul_left n hpos
  unfold n at *
  omega

theorem plain_path (u : List Glyph) (p q : Store) (h : run read u p q) :
    run step (u.map Letter.plain) (Frame.ready p) (Frame.ready q) := by
  induction u generalizing p with
  | nil => exact congrArg Frame.ready h
  | cons d u ih =>
    obtain ⟨z,hz,hv⟩ := h
    exact ⟨Frame.ready z,⟨rfl,rfl,hz⟩,ih _ hv⟩

theorem ticks (t k v : Nat) (h : v+k ≤ t+1) :
    run step (copies ((Row.z t).code.map Letter.plain) k)
      (Frame.ready (.outer (.free v))) (Frame.ready (.outer (.free (v+k)))) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [copies_succ,run_app,show v+k.succ = v+1+k by omega]
    refine ⟨_,plain_path _ _ _ ?_,ih (v+1) (by omega)⟩
    rw [read_code]
    exact ⟨_,_,rfl,rfl,v,rfl,rfl,by omega⟩

end SQ.Clock
