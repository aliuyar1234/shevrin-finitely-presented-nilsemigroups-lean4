import Square.Lift
import Square.Trim

namespace SQ

variable {S : Type} {A : Type}

theorem run_congr {f g : A → Rel S} {w : List A} (h : ∀ a ∈ w, f a = g a) :
    run f w = run g w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    rw [run_cons,run_cons g,h a List.mem_cons_self,ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))]

theorem single_live (T : Rules A) (a : A) : Live T [a] := by
  let e : A → Rel Nat := fun _ i j => i = 0 ∧ j = 1
  have vanish (x y : A) : e x ⋄ e y = bot := by
    apply rel_ext
    intro i j
    refine iff_of_false ?_ id
    rintro ⟨k,⟨_,h1⟩,h2,_⟩
    omega
  have H : Model T e := ⟨fun _ => vanish a a,fun _ => rfl⟩
  refine ⟨Nat,e,H,?_⟩
  rw [run_cons,run_nil,seq_eq]
  exact nonzero_iff.mpr ⟨0,1,rfl,rfl⟩

namespace Machine
variable {M : Machine} {f : Letter → Rel S} {a b : Letter} {w : List Letter}

theorem clock_src (ha : M.good a) : M.stamp (src a) % M.n = a.p := by
  have red (h j : Nat) : ((h*M.n+j) % (M.n*M.n)) % M.n = j % M.n := by
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]
    simp [Nat.add_mod]
  have en (h j : Nat) : M.stamp (entry h j) % M.n = j % M.n := by
    unfold entry
    split
    · next hj => subst j; exact red h 0
    · exact red h j
  apply M.casesGood ha
  · intro l k g _ hj _
    exact (red l k).trans (Nat.mod_eq_of_lt hj)
  · intro l k _ _ _ _; exact en l k
  · intro l k _ _ _ _ _; exact red l k
  · intro l k _ _ _ _; exact en l k
  · intro l k _ _ _ _ _ _ _ _ _ _; exact en l k

theorem aligned (m : Model M.rules f) (hn : f a ⋄ f b ≠ bot) : b.p = M.inc a.p := by
  obtain ⟨ha,hb,eq,_,_⟩ := pair_facts m hn
  rw [← clock_src hb,← eq,M.tick _ ha,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _),
    inc,← clock_src ha,Nat.mod_add_mod]

theorem code_good (ha : M.small a) : ∀ t ∈ M.code a, M.good t := by
  intro t ht
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp ht
  unfold code at *
  rw [plain_at,Nat.zero_add,good_idle]
  exact ⟨ha.1,by simpa using hk,M.bounded_values ha _ (List.getElem_mem _)⟩

theorem code_action (M : Machine) (f : Letter → Rel S) (ha : M.small a) {s t : S} (h : f a s t) :
    run (M.liftR f) (M.code a) (.base a.p [] s) (.base (M.inc a.p) [] t) := by
  have he (b : Letter) (hb : b ∈ M.code a) : M.liftR f b = M.memory f b := by
    have hg := code_good ha b hb
    have ht : b.tag = 0 := by
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hb
      unfold code at *
      rw [plain_at]
      rfl
    rw [liftR,ite_eq_left hg,ite_eq_left ht]; rfl
  rw [run_congr he,code,M.plain_full f _ _ _ (M.values_len a),values_unpacked]
  exact ⟨t,h,rfl⟩

theorem extend_path (m : Model M.rules f) (hw : ∀ a ∈ w, M.small a)
    {s t : S} (ht : run f w s t) (h : Nat) (hs : ∀ a u, w = a :: u → a.p = h) :
    ∃ k, run (M.liftR f) (w.flatMap M.code) (.base h [] s) (.base k [] t) := by
  induction w generalizing s h with
  | nil =>
    change s = t at ht
    subst t; exact ⟨h,rfl⟩
  | cons a u ih =>
    obtain ⟨p,hp,hq⟩ := ht
    have he := hs a u rfl
    subst h
    have hnext (b : Letter) (v : List Letter) (e : u = b :: v) : b.p = M.inc a.p := by
      subst u
      obtain ⟨q,hb,_⟩ := hq
      exact aligned m (nonzero_iff.mpr ⟨s,q,p,hp,hb⟩)
    obtain ⟨k,hk⟩ := ih (fun a ha => hw a (List.mem_cons_of_mem _ ha)) hq _ hnext
    rw [List.flatMap_cons,run_app]
    exact ⟨k,_,M.code_action f (hw a List.mem_cons_self) hp,hk⟩

theorem grow (exactM : Exact M) (hw : ∀ a ∈ w, M.small a) (H : Live M.rules w) :
    (∀ a ∈ w.flatMap M.code, M.small a) ∧ Live M.rules (w.flatMap M.code) := by
  constructor
  · intro a ha
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp ha
    exact M.good_small (code_good (hw _ hx) _ h)
  · obtain ⟨S,f,m,hf⟩ := H
    obtain ⟨s,t,ht⟩ := nonzero_iff.mp hf
    have start : ∃ h, ∀ a u, w = a :: u → a.p = h := by
      cases w with
      | nil => exact ⟨0,by simp⟩
      | cons a v => exact ⟨a.p,fun _ _ he => by cases he; rfl⟩
    obtain ⟨h,hh⟩ := start
    obtain ⟨k,hk⟩ := extend_path m hw ht h hh
    exact ⟨State S,_,lift_model exactM m,nonzero_iff.mpr ⟨_,_,hk⟩⟩

end Machine
end SQ
