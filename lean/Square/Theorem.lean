import Square.Survive
import Square.Descent

namespace SQ.Machine

variable (M : Machine)
abbrev Alphabet := {a // M.small a}

def restricted : Rules M.Alphabet where
  stop a b := M.rules.stop a.1 b.1
  step a b c d := M.rules.step a.1 b.1 c.1 d.1

variable {S : Type}
noncomputable def extendR (f : M.Alphabet → Rel S) (a : Letter) : Rel S := by
  classical
  exact if h : M.small a then f ⟨a,h⟩ else bot

@[simp] theorem extend_small (f : M.Alphabet → Rel S) (a : M.Alphabet) :
    M.extendR f a.1 = f a := by
  unfold extendR
  rw [dite_eq_left a.2]

theorem extend_model {f : M.Alphabet → Rel S} (m : Model M.restricted f) :
    Model M.rules (M.extendR f) where
  stop := by
    intro a b hb
    by_cases h : M.small a ∧ M.small b
    · obtain ⟨ha,hb'⟩ := h
      unfold extendR
      rw [dite_eq_left ha,dite_eq_left hb']
      exact m.stop hb
    · unfold extendR
      by_cases ha : M.small a
      · rw [dite_eq_right (fun g => h ⟨ha,g⟩),seq_bot]
      · rw [dite_eq_right ha,bot_seq]
  step := by
    intro a b c d hs
    obtain ⟨_,_,u,v⟩ := small_step hs
    unfold extendR
    by_cases ha : M.small a
    · rw [dite_eq_left ha,dite_eq_left (u.mp ha)]
      by_cases hb : M.small b
      · rw [dite_eq_left hb,dite_eq_left (v.mp hb)]
        exact m.step hs
      · rw [dite_eq_right hb,dite_eq_right (mt v.mpr hb),seq_bot,seq_bot]
    · rw [dite_eq_right ha,dite_eq_right (mt u.mpr ha),bot_seq,bot_seq]

theorem restrict_live (u : List M.Alphabet) :
    Live M.restricted u ↔ Live M.rules (u.map Subtype.val) := by
  constructor
  · rintro ⟨S,f,m,hf⟩
    refine ⟨S,_,M.extend_model m,?_⟩
    rw [run_map]
    simpa only [extend_small] using hf
  · rintro ⟨S,f,m,hf⟩
    rw [run_map] at hf
    exact ⟨S,fun a => f a.1,⟨fun h => m.stop h,fun h => m.step h⟩,hf⟩

def tower (exactM : Exact M) : Tower M.rules M.n M.code where
  size := by have := M.big; omega
  width := M.code_len
  closed := M.closed
  lower := fun m => lower exactM m
  period := M.period
  trim := M.trim
  gap := fun _ _ => gap
  decode := fun m => decode m

theorem solution (exactM : Exact M) : Statement := by
  let H := M.tower exactM
  have start : ∃ a : Letter, (∀ t ∈ [a], M.small t) ∧ Live M.rules [a] := by
    refine ⟨idle 0 0 0,?_,single_live _ _⟩
    intro t ht
    rw [List.mem_singleton] at ht
    subst t
    exact M.good_small (M.good_idle.mpr ⟨M.pos,M.pos,M.cap_pos⟩)
  obtain ⟨w,hn,hl,hi⟩ := H.series (fun u => ∀ t ∈ u, M.small t) start
    (fun _ hw hw' => grow exactM hw hw')
  let u := fun i => (w i).attachWith M.small (hl i).1
  have he (i : Nat) : (u i).map Subtype.val = w i := by simp [u]
  have hw (i : Nat) : (u i).length = (w i).length := by simp [u]
  refine Presentation.conclude (T := M.restricted) M.fullSmall ?_ u ?_ ?_ ?_
  · intro v hv h
    have e := (M.restrict_live _).mp h
    rw [List.map_append] at e
    exact H.noSquare _ (by cases v <;> simp_all) e
  · intro i h
    have e := he i
    rw [h] at e
    exact hn i e.symm
  · intro i
    rw [restrict_live,he]
    exact (hl i).2
  · intro i j h
    rw [hw,hw] at h
    exact hi i j h

end SQ.Machine
