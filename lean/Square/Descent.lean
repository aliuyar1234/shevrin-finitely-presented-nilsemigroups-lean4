import Square.Presentation

namespace SQ

variable {A : Type}

/- The same short box codes the next alphabet at every scale. -/
structure Tower (T : Rules A) (L : Nat) (E : A → List A) where
  size : 16 ≤ L
  width : ∀ a, (E a).length = L
  closed : List A → Prop
  lower : ∀ {S : Type} {f : A → Rel S}, Model T f → Model T (fun a => run f (E a))
  period : ∀ u v, u ≠ [] → Live T (u ++ v ++ u) → 8 * L ≤ u.length + v.length
  trim : ∀ u, Live T u → 6 * L ≤ u.length →
    ∃ p a s, u = p ++ a ++ s ∧ p.length ≤ 2 * L ∧ s.length ≤ 2 * L ∧
      a ≠ [] ∧ closed a
  gap : ∀ a b, closed a → a ≠ [] → Live T (a ++ b ++ a) → closed b
  decode : ∀ {S : Type} {f : A → Rel S}, Model T f → ∀ w,
    closed w → run f w ≠ bot → ∃ t : List A, w.length = L * t.length ∧ run f w = run f (t.flatMap E)

namespace Tower

variable {L : Nat} {T : Rules A} {E : A → List A}

theorem noNear (H : Tower T L E) (u v : List A) (hu : u ≠ []) (hv : v.length ≤ 6) :
    ¬ Live T (u ++ v ++ u) := by
  generalize he : u.length = n
  induction n using Nat.strongRecOn generalizing u v with
  | ind n ih =>
    intro hw
    have big := H.size
    have bound := H.period u v hu hw
    obtain ⟨S,f,m,hf⟩ := hw
    obtain ⟨p,a,s,rfl,hp,hs,ha,ca⟩ := H.trim u ⟨S,f,m,run_right hf⟩ (by omega)
    let b := s ++ v ++ p
    have hb : b.length ≤ 4 * L + 6 := by simp [b]; omega
    have hsmall : run f (a ++ b ++ a) ≠ bot := by
      apply run_factor (u := p) (w := s)
      simpa only [b,List.append_assoc] using hf
    have cb := H.gap a b ca ha ⟨S,f,m,hsmall⟩
    obtain ⟨x,hx,ex⟩ := H.decode m a ca (run_right hsmall)
    obtain ⟨y,hy,ey⟩ := H.decode m b cb (run_factor hsmall)
    have hx0 : x ≠ [] := by
      intro hx0
      subst x
      simp at hx
      exact ha hx
    have hy6 : y.length ≤ 6 := by
      by_cases hy7 : 7 ≤ y.length
      · have hb' := Nat.mul_le_mul_left L hy7
        omega
      · omega
    have hxlt : x.length < n := by
      have ha' := Nat.mul_le_mul_right x.length big
      simp only [List.length_append] at he
      have hxp : 0 < x.length := by cases x <;> simp_all
      omega
    apply ih x.length hxlt x y hx0 hy6 rfl
    refine ⟨S,_,H.lower m,?_⟩
    rw [← run_flat]
    simpa only [List.flatMap_append, run_app, ex, ey] using hsmall

theorem noSquare (H : Tower T L E) (u : List A) (hu : u ≠ []) : ¬ Live T (u ++ u) := by
  simpa using H.noNear u [] hu (by simp)

theorem code_len (H : Tower T L E) (w : List A) : (w.flatMap E).length = L * w.length := by
  induction w with
  | nil => simp
  | cons a w ih => simp [H.width,ih,Nat.mul_succ,Nat.add_comm]

theorem series (H : Tower T L E) (R : List A → Prop)
    (start : ∃ a, R [a] ∧ Live T [a])
    (lift : ∀ w, R w → Live T w → R (w.flatMap E) ∧ Live T (w.flatMap E)) :
    ∃ w : Nat → List A, (∀ i, w i ≠ []) ∧ (∀ i, R (w i) ∧ Live T (w i)) ∧
      ∀ i j, (w i).length = (w j).length → i = j := by
  obtain ⟨a,hs⟩ := start
  let w : Nat → List A := Nat.rec [a] (fun _ v => v.flatMap E)
  have hl (i : Nat) : R (w i) ∧ Live T (w i) := by
    induction i with
    | zero => exact hs
    | succ i ih => exact lift _ ih.1 ih.2
  have he (i : Nat) : (w (i+1)).length = L * (w i).length := H.code_len _
  have hp (i : Nat) : 0 < (w i).length := by
    induction i with
    | zero => exact Nat.zero_lt_succ _
    | succ i ih => rw [he]; exact Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0 < 16) H.size) ih
  have lt (i j : Nat) (h : i < j) : (w i).length < (w j).length := by
    induction j with
    | zero => omega
    | succ j ih =>
      have h1 := Nat.mul_le_mul_right (w j).length H.size
      have h2 := hp j
      rw [he]
      by_cases hij : i = j
      · subst i; omega
      · have := ih (by omega)
        omega
  refine ⟨w,fun i => List.ne_nil_of_length_pos (hp i),hl,?_⟩
  intro i j h
  by_cases hij : i < j
  · have := lt _ _ hij
    omega
  by_cases hji : j < i
  · have := lt _ _ hji
    omega
  omega

end Tower
end SQ
