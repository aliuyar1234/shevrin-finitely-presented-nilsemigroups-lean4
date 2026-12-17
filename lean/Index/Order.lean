import Index.Rows

namespace SQ.Clock
namespace Laws
variable {S : Type} {g : Row → Rel S} (h : Laws g)
include h

theorem aligned {l : Bool} {r s t k u : Nat}
    (hn : g (.temp l r s t) ⋄ g (.last l k u) ≠ bot) : r = k := by
  induction r generalizing s k u with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => exact False.elim (hn (h.left0 ..))
  | succ r ih =>
    cases k with
    | zero => exact False.elim (hn (h.right0 ..))
    | succ k =>
      rw [← h.move] at hn
      exact congrArg Nat.succ (ih hn)

theorem release (l : Bool) (r s t u : Nat)
    (hn : g (.temp l r s t) ⋄ g (.last l r u) ≠ bot) :
    ∃ w, u = s+w ∧ g (.temp l r s t) ⋄ g (.last l r u) =
      g (.act true (r+s) t) ⋄ g (.act l (r+s+1) w) := by
  induction s generalizing r u with
  | zero => exact ⟨u,by omega,h.give ..⟩
  | succ s ih =>
    cases u with
    | zero => exact False.elim (hn (h.full ..))
    | succ u =>
      rw [h.move] at hn ⊢
      obtain ⟨w,hu,he⟩ := ih _ _ hn
      rw [show r+1+s = r+s.succ by omega] at he
      exact ⟨w,by omega,he⟩

theorem wind (l : Bool) (r s t u : Nat) :
    g (.temp l r s t) ⋄ g (.last l r u) =
      g (.temp l 0 (r+s) t) ⋄ g (.last l 0 (r+u)) := by
  induction r generalizing s u with
  | zero => simp
  | succ r ih =>
    rw [← h.move,ih,show r.succ+s = r+(s+1) by omega,show r.succ+u = r+(u+1) by omega]

theorem nextRank {l : Bool} {i t j u : Nat}
    (hn : g (.act true i t) ⋄ g (.act l j u) ≠ bot) : j = i+1 := by
  cases j with
  | zero => exact False.elim (hn (h.noZero ..))
  | succ j =>
    rw [← h.give] at hn
    rw [h.aligned hn]

theorem back (i t u : Nat) :
    g (.act true i t) ⋄ g (.act false (i+1) u) =
      g (.act false i t) ⋄ g (.act false 0 (i+u+1)) := by
  rw [← h.give,h.wind,← h.take,h.start,Nat.add_zero]

theorem forward {i t j u : Nat}
    (hn : g (.act false i t) ⋄ g (.act false j u) ≠ bot) :
    ∃ w, j+u = i+1+w ∧ g (.act false i t) ⋄ g (.act false j u) =
      g (.act true i t) ⋄ g (.act false (i+1) w) := by
  cases j with
  | succ j => exact False.elim (hn (h.noSucc ..))
  | zero =>
    rw [← h.start] at hn ⊢
    cases u with
    | zero => exact False.elim (hn (h.thin ..))
    | succ u =>
      rw [h.take] at hn ⊢
      obtain ⟨w,hu,he⟩ := h.release _ _ _ _ _ hn
      rw [Nat.zero_add] at he
      exact ⟨w,by omega,he⟩

abbrev line (g : Row → Rel S) (l : Bool) (p : Nat × Nat) := g (.act l p.1 p.2)
def Small (N : Nat) (w : List (Nat × Nat)) := ∀ p ∈ w, p.1 + p.2 ≤ N

omit h in
theorem small_cons (N i t : Nat) (w : List (Nat × Nat)) :
    Small N ((i,t)::w) ↔ i+t ≤ N ∧ Small N w := by
  simp [Small]

omit h in
theorem firstPair {a b c : Rel S} (hn : a ⋄ b ⋄ c ≠ bot) : a ⋄ b ≠ bot := by
  intro he; exact hn (by rw [← assoc,he,bot_seq])

omit h in
theorem rightPart {a b : Rel S} (hn : a ⋄ b ≠ bot) : b ≠ bot := by
  intro he; exact hn (by rw [he,seq_bot])

theorem segment (l : Bool) (N i t : Nat) (w : List (Nat × Nat))
    (hs : Small N ((i,t)::w)) (hn : run (line g l) ((i,t)::w) ≠ bot) :
    i + w.length ≤ N := by
  induction w generalizing i t with
  | nil =>
    have := (small_cons ..).mp hs
    simp only [List.length_nil]; omega
  | cons p w ih =>
    obtain ⟨j,u⟩ := p
    have hh := (small_cons ..).mp ((small_cons ..).mp hs).2
    simp only [run_cons,line] at hn
    cases l with
    | true =>
      have he := h.nextRank (firstPair hn)
      have := ih j u ((small_cons ..).mp hs).2 (rightPart hn)
      simp only [List.length_cons]; omega
    | false =>
      obtain ⟨v,hv,he⟩ := h.forward (firstPair hn)
      rw [← assoc,he,assoc] at hn
      have := ih (i+1) v ((small_cons ..).mpr ⟨by omega,hh.2⟩) (rightPart hn)
      simp only [List.length_cons]; omega

theorem length_segment {l : Bool} {N : Nat} {w : List (Nat × Nat)}
    (hs : Small N w) (hn : run (line g l) w ≠ bot) : w.length ≤ N+1 := by
  cases w with
  | nil => simp
  | cons p w =>
    obtain ⟨i,t⟩ := p
    have := h.segment _ _ _ _ _ hs hn
    simp only [List.length_cons]; omega

def Sorted (g : Row → Rel S) (N n : Nat) (r : Rel S) : Prop :=
  ∃ a b : List (Nat × Nat), n ≤ a.length+b.length+1 ∧ Small N a ∧ Small N b ∧
    ∃ tail, r = run (line g false) a ⋄ run (line g true) b ⋄ tail

omit h in
theorem sorted_one (g : Row → Rel S) (N n : Nat) (r : Rel S) (hn : n ≤ 1) :
    Sorted g N n r :=
  ⟨[],[],hn,by simp [Small],by simp [Small],r,by simp⟩

theorem prepend {N n : Nat} {r : Rel S} (l : Bool) (i t : Nat)
    (hi : i+t ≤ N) (hs : Sorted g N n r) (hn : g (.act l i t) ⋄ r ≠ bot) :
    Sorted g N (n+1) (g (.act l i t) ⋄ r) := by
  obtain ⟨a,b,hn',ha,hb,tail,rfl⟩ := hs
  cases l with
  | false =>
    exact ⟨(i,t)::a,b,by simp; omega,(small_cons ..).mpr ⟨hi,ha⟩,hb,tail,by simp [line]⟩
  | true =>
    cases a with
    | nil =>
      exact ⟨[],(i,t)::b,by simp at hn' ⊢; omega,ha,(small_cons ..).mpr ⟨hi,hb⟩,tail,by simp [line]⟩
    | cons p a =>
      obtain ⟨j,u⟩ := p
      simp only [run_cons,line,assoc] at hn
      have he := h.nextRank (firstPair hn)
      subst j
      obtain ⟨hj,ha⟩ := (small_cons ..).mp ha
      refine ⟨(i,t)::(0,i+u+1)::a,b,by simp only [List.length_cons] at hn' ⊢; omega,
        (small_cons ..).mpr ⟨hi,(small_cons ..).mpr ⟨by omega,ha⟩⟩,hb,tail,?_⟩
      simp only [run_cons,line,assoc]
      rw [← assoc,h.back,assoc]

theorem sorted_bound {N n : Nat} {r : Rel S} (hs : Sorted g N n r)
    (hn : r ≠ bot) : n ≤ 2*N+3 := by
  obtain ⟨a,b,hn',ha,hb,tail,rfl⟩ := hs
  have as := h.length_segment ha (l := false) (fun he => hn (by rw [he,bot_seq]))
  have bs := h.length_segment hb (l := true) (fun he => hn (by rw [he,bot_seq,seq_bot]))
  omega

def Bounded (N : Nat) (w : List Row) := ∀ p ∈ w, p.cap ≤ N

omit h in
theorem bounded_cons (N : Nat) (p : Row) (w : List Row) :
    Bounded N (p::w) ↔ p.cap ≤ N ∧ Bounded N w := by simp [Bounded]

def Entry (w : List Row) (v : Option Bool) : Prop :=
  ∀ a t, w = a::t → tagIn a.tag = v

theorem nextEntry {a : Row} {w : List Row} (hn : run g (a::w) ≠ bot) :
    Entry w (tagOut a.tag) := by
  rintro b t rfl
  apply Classical.byContradiction; intro he
  exact firstPair hn (h.shape a b (Ne.symm he))

theorem arrange {N : Nat} (w : List Row) (hs : Bounded N w) (hi : Entry w none)
    (hn : run g w ≠ bot) : Sorted g N w.length (run g w) := by
  match w with
  | [] => exact sorted_one _ _ _ _ (by simp)
  | a::w =>
    obtain ⟨ha,hw⟩ := (bounded_cons ..).mp hs
    have e := h.nextEntry hn
    have hn' := rightPart hn
    cases a with
    | z t =>
      rw [run_cons,h.start] at hn ⊢
      exact h.prepend false 0 t (by simpa [Row.cap] using ha) (arrange w hw e hn') hn
    | act l i t =>
      exact h.prepend _ _ _ ha (arrange w hw e hn') hn
    | last l k u => cases hi _ _ rfl
    | temp l r s t =>
      match hlen : w with
      | [] => exact sorted_one _ _ _ _ (by simp)
      | b::w =>
        have eb := e _ _ rfl
        have eb' : ∃ k u, b = .last l k u := by
          cases b <;> simp [Row.tag,tagIn,tagOut] at eb ⊢
          exact eb
        obtain ⟨k,u,rfl⟩ := eb'
        obtain ⟨hb,hw2⟩ := (bounded_cons ..).mp hw
        have hpair := firstPair hn
        have hk := h.aligned hpair
        subst k
        obtain ⟨v,hv,he⟩ := h.release _ _ _ _ _ hpair
        have hs' := arrange w hw2 (h.nextEntry hn') (rightPart hn')
        simp only [run_cons,List.length_cons] at hn ⊢
        rw [← assoc,he,assoc] at hn ⊢
        change r+1+u ≤ N at hb
        exact h.prepend true _ _ ha (h.prepend _ _ _ (by omega) hs' (rightPart hn)) hn
termination_by w.length
decreasing_by all_goals simp_all only [List.length_cons]; all_goals omega

theorem bound {N : Nat} (w : List Row) (hs : Bounded N w)
    (hn : run g w ≠ bot) : w.length ≤ 2*N+4 := by
  cases w with
  | nil => simp
  | cons a w =>
    have e := h.nextEntry hn
    cases a with
    | last l k u =>
      have := h.sorted_bound (h.arrange w ((bounded_cons ..).mp hs).2 e (rightPart hn)) (rightPart hn)
      simp only [List.length_cons]; omega
    | _ =>
      have := h.sorted_bound (h.arrange _ hs (by intro b t he; cases he; rfl) hn) hn
      omega

end Laws
end SQ.Clock
