import Square.Walk

namespace SQ

def plain (h : Nat) : Nat → List Nat → List Letter
  | _, [] => []
  | i, a :: v => idle h i a :: plain h (i+1) v

@[simp] theorem plain_len (h i : Nat) (v : List Nat) : (plain h i v).length = v.length := by
  induction v generalizing i <;> simp [plain, *]

theorem plain_app (h i : Nat) (x y : List Nat) :
    plain h i (x ++ y) = plain h i x ++ plain h (i + x.length) y := by
  induction x generalizing i with
  | nil => simp [plain]
  | cons a v ih =>
    simp only [List.cons_append,plain,ih,List.length_cons]
    rw [show i+1+v.length = i+(v.length+1) by omega]

theorem plain_at (h i : Nat) (x : List Nat) {k : Nat} (hk : k < (plain h i x).length) :
    (plain h i x)[k] = idle h (i+k) (x[k]'(by simpa using hk)) := by
  induction x generalizing i k with
  | nil => simp at hk
  | cons a v ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change (plain h (i+1) v)[k]'(by simpa using hk) = _
      rw [ih,show i+1+k = i+(k+1) by omega]
      rfl

def unpack (h : Nat) (x : List Nat) : Letter :=
  pack h (fun i => x.getD (1+i.val) 0)

def payload (a : Letter) (i : Nat) :=
  if h : 0 < i ∧ i ≤ 13 then a.digit ⟨i-1,by omega⟩ else 0

@[simp] theorem payload_start (a : Letter) : payload a 0 = 0 := by simp [payload]

theorem payload_slot (a : Letter) (i : Fin 13) : payload a (1+i.val) = a.digit i := by
  have hn : 0 < 1+i.val ∧ 1+i.val ≤ 13 := by omega
  unfold payload
  rw [dite_eq_left hn]
  exact congrArg a.digit (Fin.ext (by simp))

namespace Machine
variable (M : Machine)
def values (a : Letter) : List Nat := (List.range M.n).map (payload a)
def code (a : Letter) : List Letter := plain a.p 0 (M.values a)

@[simp] theorem values_len (a : Letter) : (M.values a).length = M.n := by simp [values]
@[simp] theorem code_len (a : Letter) : (M.code a).length = M.n := by simp [code]

theorem values_at (a : Letter) {i : Nat} (hi : i < M.n) :
    (M.values a)[i]'(by simpa using hi) = payload a i := by simp [values]

theorem values_get (a : Letter) {i : Nat} (hi : i < M.n) :
    (M.values a).getD i 0 = payload a i := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using hi),
    Option.getD_some,M.values_at a hi]

@[simp] theorem values_unpacked (a : Letter) : unpack a.p (M.values a) = a := by
  have hn := M.big
  have e : (fun i : Fin 13 => (M.values a).getD (1+i.val) 0) = a.digit := by
    funext i
    rw [M.values_get a (by omega),payload_slot]
  unfold unpack
  rw [e,pack_digit]

def atCell (h j x : Nat) := idle (M.second h j) (j % M.n) x

def line (h : Nat) : Nat → List Nat → List Letter
  | _,[] => []
  | j, a :: v => M.atCell h j a :: line h (j+1) v

@[simp] theorem line_len (h j : Nat) (v : List Nat) :
    (M.line h j v).length = v.length := by
  induction v generalizing j <;> simp [line, *]

theorem line_app (h j : Nat) (x y : List Nat) :
    M.line h j (x ++ y) = M.line h j x ++ M.line h (j + x.length) y := by
  induction x generalizing j with
  | nil => simp [line]
  | cons a v ih =>
    simp only [List.cons_append,line,ih,List.length_cons]
    rw [show j+1+v.length = j+(v.length+1) by omega]

theorem line_first (h j : Nat) (v : List Nat) (hl : j + v.length ≤ M.n) :
    M.line h j v = plain h j v := by
  induction v generalizing j with
  | nil => rfl
  | cons a v ih =>
    simp only [List.length_cons] at hl
    have hj : j < M.n := by omega
    rw [line,plain,ih _ (by omega)]
    simp [atCell,second,hj,Nat.mod_eq_of_lt]

theorem line_second (h j : Nat) (v : List Nat) (hl : j + v.length ≤ M.n) :
    M.line h (M.n+j) v = plain (M.inc h) j v := by
  induction v generalizing j with
  | nil => rfl
  | cons a v ih =>
    simp only [List.length_cons] at hl
    have hj : j < M.n := by omega
    rw [line,plain,Nat.add_assoc,ih _ (by omega)]
    simp [atCell,second,Nat.mod_eq_of_lt hj,show ¬ M.n+j < M.n by omega]

theorem line_split (h : Nat) (x : List Nat) (hx : x.length ≤ M.cap) :
    M.line h 0 x =
      plain h 0 (x.take M.n) ++ plain (M.inc h) 0 (x.drop M.n) := by
  by_cases hl : x.length ≤ M.n
  · rw [List.take_of_length_le hl,List.drop_eq_nil_of_le hl,plain,List.append_nil,
      M.line_first _ _ _ (by omega)]
  · have ht : (x.take M.n).length = M.n := by simp; omega
    have H := M.line_app h 0 (x.take M.n) (x.drop M.n)
    have H2 := M.line_second h 0 (x.drop M.n) (by rw [List.length_drop]; unfold cap at hx; omega)
    rw [Nat.add_zero] at H2
    rw [List.take_append_drop,M.line_first h 0 (x.take M.n) (by omega),Nat.zero_add,ht,H2] at H
    exact H

def deck (b : Nat) (ds : List Data) : List Nat := 0 :: ds.map (Data.side b)
def clean (h b : Nat) (ds : List Data) := M.line h 0 (deck b ds)
def first (h b : Nat) (ds : List Data) := unpack h ((deck b ds).take M.n)
def latter (h b : Nat) (ds : List Data) := unpack (M.inc h) ((deck b ds).drop M.n)

@[simp] theorem deck_len (b : Nat) (ds : List Data) : (deck b ds).length = ds.length + 1 :=
  by simp [deck]

@[simp] theorem clean_len (h b : Nat) (ds : List Data) :
    (M.clean h b ds).length = ds.length + 1 := by simp [clean]

@[simp] theorem clean_nil (h b : Nat) : M.clean h b [] = [idle h 0 0] := by
  simp [clean,deck,line,atCell,second,M.pos]

theorem clean_snoc (h b : Nat) (u : List Data) (d : Data) :
    M.clean h b (u ++ [d]) = M.clean h b u ++ [M.atCell h (u.length+1) (d.side b)] := by
  have e : deck b (u ++ [d]) = deck b u ++ [d.side b] := by simp [deck]
  simp [clean,e,line_app,line]

theorem clean_split (h b : Nat) {ds : List Data} (hl : ds.length = M.last) :
    M.clean h b ds =
      plain h 0 ((deck b ds).take M.n) ++ plain (M.inc h) 0 ((deck b ds).drop M.n) := by
  have hn := M.big
  apply line_split
  rw [deck_len,hl]; unfold cap last; omega

theorem lengths (b : Nat) {ds : List Data} (hl : ds.length = M.last) :
    ((deck b ds).take M.n).length = M.n ∧ ((deck b ds).drop M.n).length = M.n := by
  have hn := M.big
  rw [List.length_take,List.length_drop,deck_len,hl]
  unfold last
  omega

end Machine
end SQ
