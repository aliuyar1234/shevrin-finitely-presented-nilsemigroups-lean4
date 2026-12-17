import Index.Core
import Square.Presentation

namespace SQ.Presentation
variable {A S : Type} {T : Table A} {r : Rel (W A)}

def Extra (T : Table A) := {p : A × Option A // match p.2 with
    | none => T.forbid p.1
    | some b => T.equal p.1 b}

def unary (T : Table A) (p : Extra T) : Entry A := ([some p.val.1],[p.val.2])

theorem list_extra (T : Table A) (ha : Full A) :
    ∃ U : List (Entry A), ∀ e, e ∈ U ↔ ∃ p, unary T p = e :=
  Full.image (unary T) ((ha.prod ha.opt).sub)

theorem Cong.allmodel (h : Cong T.pair r) (laws : ∀ p : Extra T,
    r (unary T p).1 (unary T p).2) : Valid T (fun a => act r [some a]) where
  toModel := h.model
  forbid := by
    intro a ha
    exact (h.act_eq (laws ⟨(a,none),ha⟩)).trans h.act_zero
  equal := by
    intro a b hab
    exact h.act_eq (laws ⟨(a,some b),hab⟩)

theorem Cong.empty_value (h : Cong T.pair r) (laws : ∀ p : Extra T,
    r (unary T p).1 (unary T p).2) (w : List A) (hw : w ≠ []) (hd : ¬ Alive T w) :
    r (w.map some) [none] := by
  apply Classical.byContradiction
  intro hn
  apply hd
  refine ⟨_,_,h.allmodel laws,?_⟩
  rw [h.run_act w hw]
  exact nonzero_iff.mpr ⟨[],_,h.refl _,hn⟩

theorem distinguish_extra {f : A → Rel S} (m : Valid T f) (p : Extra T) :
    distinguish f (unary T p).1 (unary T p).2 := by
  rcases p with ⟨⟨a,_ | b⟩,hp⟩
  · have hf : f a = bot := m.forbid hp
    simp [distinguish,unary,ext,hf]
  · have hf : f a = f b := m.equal hp
    simp [distinguish,unary,ext,hf]

theorem unmap (v : W A) (h' : none ∉ v) : ∃ t : List A, v = t.map some := by
  induction v with
  | nil => exact ⟨[],rfl⟩
  | cons a v ih =>
    cases a with
    | none => exact False.elim (h' List.mem_cons_self)
    | some a =>
      obtain ⟨t,rfl⟩ := ih (fun h => h' (List.mem_cons_of_mem _ h))
      exact ⟨a :: t,rfl⟩

theorem index_result (fa : Full A)
    (nilpotent : ∀ w : List A, w ≠ [] → ¬ Repeats T w)
    (unbounded : ∀ k : Nat, 0 < k → ∃ w : List A, w ≠ [] ∧ Alive T (copies w k)) :
    IndexStatement := by
  classical
  obtain ⟨letters,hletters⟩ := fa.opt
  obtain ⟨R,hR⟩ := listing (T := T.pair) fa
  obtain ⟨U,hU⟩ := list_extra T fa
  let laws := fun r : Rel (W A) => Equivalence r ∧
    (∀ u v p s, r u v → r (p ++ u ++ s) (p ++ v ++ s)) ∧ ∀ e ∈ R ++ U, r e.1 e.2
  have asCong {r : Rel (W A)} (hr : laws r) : Cong T.pair r :=
    ⟨hr.1,fun p s h => hr.2.1 _ _ p s h,fun he =>
      hr.2.2 _ (List.mem_append_left _ ((hR _).mpr he))⟩
  have asLaws {S : Type} {f : A → Rel S} (m : Valid T f) : laws (distinguish f) := by
    have H := distinguish_cong m.toModel
    refine ⟨H.toEquivalence,fun _ _ p s h => H.ctx p s h,fun e he => ?_⟩
    rcases List.mem_append.mp he with h | h
    · exact H.law ((hR _).mp h)
    · obtain ⟨p,rfl⟩ := (hU e).mp h
      exact distinguish_extra m p
  have big (n : Nat) : ∃ v : List A, n < v.length ∧ Alive T v := by
    obtain ⟨w,hw,hv⟩ := unbounded (n+1) (by omega)
    have hpos : 1 ≤ w.length := by cases w <;> simp_all <;> omega
    refine ⟨_,?_,hv⟩
    rw [copies_length]
    have := Nat.mul_le_mul_left (n+1) hpos
    omega
  let seq : Nat → List A := Nat.rec (big 0).choose (fun _ v => (big v.length).choose)
  have grow (n : Nat) : (seq n).length < (seq (n+1)).length ∧ Alive T (seq (n+1)) :=
    (big (seq n).length).choose_spec
  have large (n : Nat) : 0 < (seq n).length ∧ Alive T (seq n) := by
    cases n with
    | zero => exact (big 0).choose_spec
    | succ n => exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (grow n).1,(grow n).2⟩
  have strict (i j : Nat) (h : i < j) : (seq i).length < (seq j).length := by
    induction j with
    | zero => omega
    | succ j ih =>
      have := (grow j).1
      by_cases hg : i = j
      · subst i; assumption
      · have := ih (by omega); omega
  refine ⟨Option A,letters,none,R ++ U,hletters,?_,?_,?_,?_,?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · cases (hR e).mp h <;> simp
    · obtain ⟨p,rfl⟩ := (hU e).mp h
      simp [unary]
  · intro a
    exact ⟨fun _ h => (asCong h).law (.absorbL a),fun _ h => (asCong h).law (.absorbR a)⟩
  · intro w hw
    by_cases hz : none ∈ w
    · obtain ⟨u,v,he⟩ := List.append_of_mem hz
      refine ⟨1,by decide,fun r h => ?_⟩
      change r (copies w 1) [none]
      rw [copies_succ,copies_zero,List.append_nil,he]
      simpa using (asCong h).zero u v
    obtain ⟨v,rfl⟩ := unmap _ hz
    have hv : v ≠ [] := fun he => hw (by simp [he])
    have hn : ∃ k : Nat, 0 < k ∧ ¬ Alive T (copies v k) := by
      apply Classical.byContradiction
      intro hk
      exact nilpotent v hv (fun k hp => Classical.byContradiction (fun h => hk ⟨k,hp,h⟩))
    obtain ⟨k,hk,hv'⟩ := hn
    refine ⟨k,hk,fun r h => ?_⟩
    change r (copies (v.map some) k) [none]
    rw [← copies_map]
    exact (asCong h).empty_value (T := T) (fun p => h.2.2 _
      (List.mem_append_right _ ((hU _).mpr ⟨p,rfl⟩))) _ (copies_nonempty hv hk) hv'
  · intro k hk
    obtain ⟨v,hv,S,f,m,hf⟩ := unbounded k hk
    refine ⟨v.map some,by simpa using hv,fun he => ?_⟩
    have h := (he _ (asLaws m)).1
    change run (ext f) (copies (v.map some) k) = run (ext f) [none] at h
    rw [← copies_map,run_map,run_cons,run_nil,seq_eq] at h
    exact hf h
  · refine ⟨fun i => (seq i).map some,fun i => by
      simpa using List.ne_nil_of_length_pos (large i).1,?_⟩
    intro i j h
    obtain ⟨S,f,m,hf⟩ := (large i).2
    have hn : run (ext f) ((seq i).map some) ≠ bot := by rw [run_map]; exact hf
    have he := (h _ (asLaws m)).2 hn
    simp only [List.length_map] at he
    by_cases h1 : i < j
    · have := strict _ _ h1; omega
    by_cases h2 : j < i
    · have := strict _ _ h2; omega
    omega

end SQ.Presentation
