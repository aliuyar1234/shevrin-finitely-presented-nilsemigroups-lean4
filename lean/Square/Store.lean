import Square.Decode

namespace SQ

def save (i x : Nat) := if i = 0 ∨ 13 < i then 0 else x

def saved : Nat → List Nat → List Nat
  | _, [] => []
  | i, a :: v => save i a :: saved (i+1) v

@[simp] theorem saved_len (i : Nat) (xs : List Nat) : (saved i xs).length = xs.length := by
  induction xs generalizing i <;> simp [saved, *]

theorem saved_at (xs : List Nat) (i j : Nat) :
    (saved i xs)[j]? = (xs[j]?).map (save (i+j)) := by
  induction xs generalizing i j with
  | nil => simp [saved]
  | cons a t ih =>
    cases j with
    | zero => rfl
    | succ k =>
      rw [saved, List.getElem?_cons_succ,List.getElem?_cons_succ,ih]
      rw [show i+1+k = i+(k+1) by omega]

theorem unpack_saved (h : Nat) (xs : List Nat) :
    unpack h (saved 0 xs) = unpack h xs := by
  unfold unpack
  congr 1
  funext i
  rw [List.getD_eq_getElem?_getD,saved_at,List.getD_eq_getElem?_getD]
  cases xs[1+i.val]? with
  | none => rfl
  | some a =>
    change save _ a = a
    unfold save
    rw [ite_eq_right (by omega)]

inductive State (S : Type) where
  | base (h : Nat) (xs : List Nat) (s : S)
  | before (h : Nat) (u : List Data) (s : S)
  | beyond (h : Nat) (v : List Data) (s : S)

namespace Machine
variable (M : Machine) {S : Type} (f : Letter → Rel S)
  {h j i b q e : Nat} {xs : List Nat} {ds u v : List Data}

def port : State S → Port
  | .base h xs _ => external h xs.length
  | .before h u _ => ⟨1,h,u.length⟩
  | .beyond h v _ => ⟨2,h,M.cap-v.length⟩

def ls (h : Nat) (u : List Data) (s : S) : State S :=
  if u = [] then .base h [] s else .before h u s

def rs (h : Nat) (v : List Data) (s : S) : State S :=
  if v = [] then .base (M.inc (M.inc h)) [] s else .beyond h v s

@[simp] theorem ls_eq {s t : S} : ls h u s = ls h v t ↔ u = v ∧ s = t := by
  cases u <;> cases v <;> simp [ls]

@[simp] theorem rs_eq {s t : S} : M.rs h u s = M.rs h v t ↔ u = v ∧ s = t := by
  cases u <;> cases v <;> simp [rs]

theorem port_ls (h : Nat) (u : List Data) (s : S) : M.port (ls h u s) = entry h u.length := by
  cases u <;> rfl

theorem port_rs (h : Nat) (s : S) (hl : j+v.length = M.last) :
    M.port (M.rs h v s) = M.leave h j := by
  have hn := M.big
  cases v with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at hl
    rw [leave,ite_eq_left hl]; rfl
  | cons a t =>
    rw [List.length_cons] at hl
    rw [leave,ite_eq_right (by omega),M.next_eq (by omega)]
    change Port.mk 2 h (M.cap-(a :: t).length) = _
    rw [List.length_cons]
    unfold last at hl
    unfold cap
    congr 1
    omega

def store (h i x : Nat) : Rel (State S) := fun X Y =>
  ∃ (s : S) (xs : List Nat), xs.length = i ∧ X = .base h xs s ∧
    if i = M.n-1 then
      ∃ t, f (unpack h (xs ++ [save i x])) s t ∧ Y = .base (M.inc h) [] t
    else Y = .base h (xs ++ [save i x]) s

def memory (a : Letter) := M.store f a.h a.j a.d.x

@[simp] theorem memory_idle (h i x : Nat) : M.memory f (idle h i x) = M.store f h i x := rfl

theorem store_pad (h x : Nat) (hp : j = 0 ∨ 13 < j) :
    M.store f h j x = M.store f h j 0 := by
  unfold store
  simp only [save,ite_eq_left hp]

theorem store_ports {a p : State S} {k : Nat} (H : M.store f h j k a p) :
    M.port a = external h j ∧ M.port p = M.following h j ∨
    M.cap ≤ j+1 := by
  obtain ⟨s,v,hv,rfl,H⟩ := H
  by_cases hj : j < M.last
  · left
    refine ⟨by simp [port,hv],?_⟩
    unfold following
    split at H
    · next he =>
      obtain ⟨_,_,rfl⟩ := H
      rw [ite_eq_left he]; rfl
    · next he => subst p; simp [port,hv,he,M.next_eq hj]
  · right;unfold cap;unfold last at hj;omega

theorem store_good_ports {a p : State S} {k : Nat} (hj : j < M.n) (H : M.store f h j k a p) :
    M.port a = external h j ∧ M.port p = M.following h j := by
  rcases M.store_ports f H with Hp | Hl
  · exact Hp
  · unfold cap at Hl
    have := M.big; omega

theorem store_begin (h k : Nat) (x y : State S) :
    M.store f h 0 k x y ↔ ∃ s, x = .base h [] s ∧ M.store f h 0 k (.base h [] s) y := by
  constructor
  · intro ht
    have ht2 := ht
    obtain ⟨s,t,hl,e,_⟩ := ht
    have he : t = [] := by simpa using hl
    subst t x
    exact ⟨s,rfl,ht2⟩
  · rintro ⟨s,rfl,hs⟩; exact hs

theorem store_step (h k : Nat) (x y : State S) (hj : j < M.last) :
    M.store f (M.second h (j+1)) ((j+1)%M.n) k x y →
      M.port x = M.after h j ∧ M.port y = M.after h (j+1) := by
  intro H
  have he := M.store_good_ports f (Nat.mod_lt (j+1) M.pos) H
  rw [after_eq h hj,M.dst_cell h k hj |>.symm]
  exact he

theorem plain_value (h : Nat) (s : S) (t : State S) (z : List Nat) (j : Nat)
    (hj : j < M.n) (hz : z.length = j) (hl : j+xs.length = M.n) :
    run (M.memory f) (plain h j xs) (.base h z s) t ↔
      ∃ r, f (unpack h (z ++ saved j xs)) s r ∧ t = .base (M.inc h) [] r := by
  induction xs generalizing j z with
  | nil => simp at hl; omega
  | cons a v ih =>
    simp only [List.length_cons] at hl
    rw [plain,run_cons,memory_idle,saved]
    change (∃ p, M.store f h j a (.base h z s) p ∧ run (M.memory f) (plain h (j+1) v) p t) ↔ _
    by_cases h0 : v = []
    · subst v
      have he : j = M.n-1 := by simp at hl; omega
      simp only [plain,run_nil,store,State.base.injEq,he,ite_true,saved]
      constructor
      · rintro ⟨_,⟨b,v,_,⟨_,rfl,rfl⟩,a,ha,e⟩,rfl⟩
        exact ⟨a,ha,e⟩
      · rintro ⟨r,hr,rfl⟩
        exact ⟨_,⟨s,z,hz.trans he,⟨trivial,rfl,rfl⟩,r,hr,rfl⟩,rfl⟩
    · have hp : 0 < v.length := by cases v <;> simp_all <;> omega
      have he : j ≠ M.n-1 := by omega
      have hj' : j+1 < M.n := by omega
      have hl' : j+1+v.length = M.n := by omega
      have hz' : (z ++ [save j a]).length = j+1 := by simp [hz]
      have ht := ih (z ++ [save j a]) (j+1) hj' hz' hl'
      rw [List.append_assoc,List.singleton_append] at ht
      rw [← ht]
      constructor
      · rintro ⟨p,⟨r,u,_,he',hp'⟩,hv⟩
        cases he'
        rw [ite_eq_right he] at hp'
        subst p
        exact hv
      · intro hv
        exact ⟨_,⟨s,z,hz,rfl,by rw [ite_eq_right he]⟩,hv⟩

theorem plain_full (h : Nat) (s : S) (t : State S) (hl : xs.length = M.n) :
    run (M.memory f) (plain h 0 xs) (.base h [] s) t ↔
      ∃ r, f (unpack h xs) s r ∧ t = .base (M.inc h) [] r := by
  rw [M.plain_value f h s t [] 0 M.pos rfl (by omega),List.nil_append,unpack_saved]

def value (h b : Nat) (ds : List Data) :=
  f (M.first h b ds) ⋄ f (M.latter h b ds)

theorem clean_full (h b : Nat) (s : S) (t : State S) (hl : ds.length = M.last) :
    run (M.memory f) (M.clean h b ds) (.base h [] s) t ↔
      ∃ r, M.value f h b ds s r ∧ t = .base (M.inc (M.inc h)) [] r := by
  have ⟨h1,h2⟩ := M.lengths b hl
  rw [M.clean_split _ _ hl,run_app]
  constructor
  · rintro ⟨p,hp,hq⟩
    obtain ⟨a,ha,rfl⟩ := (M.plain_full f h s p h1).mp hp
    obtain ⟨r,hr,he⟩ := (M.plain_full f _ a t h2).mp hq
    exact ⟨r,⟨a,ha,hr⟩,he⟩
  · rintro ⟨r,⟨a,ha,hr⟩,rfl⟩
    exact ⟨_,(M.plain_full f _ _ _ h1).mpr ⟨a,ha,rfl⟩,
      (M.plain_full f _ _ _ h2).mpr ⟨r,hr,rfl⟩⟩

end Machine
end SQ
