import Square.Fixed
import Square.Layout

namespace SQ.Machine

variable (M : Machine)
def proposal (a b c d : Letter) (m : Nat → Nat) : List Data :=
  (List.range M.last).map (fun i =>
    ⟨(M.values a ++ M.values b).getD (i+1) 0,
     (M.values c ++ M.values d).getD (i+1) 0,m i⟩)

@[simp] theorem prop_len (a b c d : Letter) (m : Nat → Nat) :
    (M.proposal a b c d m).length = M.last := by simp [proposal]

theorem prop_at (a b c d : Letter) (m : Nat → Nat) {i : Nat} (hi : i < M.last) :
    (M.proposal a b c d m)[i]? =
      some ⟨(M.values a ++ M.values b).getD (i+1) 0,
        (M.values c ++ M.values d).getD (i+1) 0,m i⟩ := by
  simp [proposal,hi]

theorem bounded_values {a : Letter} (ha : M.small a) :
    ∀ x ∈ M.values a, x < M.cap := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  unfold payload
  split
  · exact ha.2 _
  · exact M.cap_pos

theorem bounded_get {v : List Nat} (hv : ∀ x ∈ v, x < M.cap) (k : Nat) :
    v.getD k 0 < M.cap := by
  rw [List.getD_eq_getElem?_getD]
  cases he : v[k]? with
  | none => exact M.cap_pos
  | some x => exact hv _ (List.mem_of_getElem? he)

theorem prop_ok {a b c d : Letter} {m : Nat → Nat} (ha : M.small a) (hb : M.small b)
    (hc : M.small c) (hd : M.small d) (hm : ∀ i, m i < M.cap) :
    ∀ t ∈ M.proposal a b c d m, t.ok M := by
  intro t ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  exact ⟨M.bounded_get (fun _ hx => (List.mem_append.mp hx).elim
    (M.bounded_values ha _) (M.bounded_values hb _)) _,
    M.bounded_get (fun _ hx => (List.mem_append.mp hx).elim
      (M.bounded_values hc _) (M.bounded_values hd _)) _,hm i⟩

theorem prop_deck (a b c d : Letter) (m : Nat → Nat) (k : Nat) :
    deck k (M.proposal a b c d m) =
      if k = 2 then M.values c ++ M.values d else M.values a ++ M.values b := by
  have hn := M.big
  have len (u v : Letter) : (M.values u ++ M.values v).length = 2*M.n := by simp; omega
  have he (u v : Letter) : (M.values u ++ M.values v)[0]? = some 0 := by
    rw [List.getElem?_append_left (by rw [values_len]; omega),
      List.getElem?_eq_getElem (by rw [values_len]; omega),M.values_at _ M.pos,payload_start]
  have hs (u v : Letter) (i : Nat) (hi : i < M.last) :
      some ((M.values u ++ M.values v).getD (i+1) 0) = (M.values u ++ M.values v)[i+1]? := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [len]; unfold last at hi; omega)]
    rfl
  apply List.ext_getElem?
  intro i
  cases i with
  | zero => split <;> rw [he] <;> rfl
  | succ i =>
    by_cases hi : i < M.last
    · simp only [deck,List.getElem?_cons_succ,List.getElem?_map,M.prop_at _ _ _ _ _ hi,
        Option.map_some,Data.side]
      split <;> exact hs _ _ i hi
    · rw [List.getElem?_eq_none (by rw [deck_len,prop_len]; omega)]
      split <;> rw [List.getElem?_eq_none (by rw [len];unfold last at hi;omega)]

theorem prop_clean (a b c d : Letter) (m : Nat → Nat) (k : Nat) (h : Nat)
    (hp : a.p = h) (hb : b.p = M.inc h) (hc : c.p = h) (hd : d.p = M.inc h) :
    M.clean h k (M.proposal a b c d m) =
      if k = 2 then M.code c ++ M.code d else M.code a ++ M.code b := by
  rw [clean_split M h k (M.prop_len _ _ _ _ _),prop_deck]
  have take (u v : Letter) : (M.values u ++ M.values v).take M.n = M.values u := by
    simp
  have drop (u v : Letter) : (M.values u ++ M.values v).drop M.n = M.values v := by
    simp
  split <;> simp only [take,drop,code,hp,hb,hc,hd]

theorem named_first (h k : Nat) (ds : List Data) (t : Bool) :
    M.named (M.input h k ds) false t = M.first h (if t then 2 else 1) ds := by
  unfold named first unpack
  simp only [Bool.false_eq_true,ite_false,input,Nat.zero_add]
  congr 1
  funext i
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,List.getElem?_take,
    ite_eq_left (show 1+i.val < M.n by have := M.big; omega)]
  rw [Nat.add_comm 1 i.val,deck,List.getElem?_cons_succ,List.getElem?_map]
  cases t <;> cases ds[i.val]? <;> rfl

theorem named_latter (h k : Nat) (ds : List Data) (t : Bool) :
    M.named (M.input h k ds) true t = M.latter h (if t then 2 else 1) ds := by
  unfold named latter unpack
  simp only [ite_true,input]
  congr 1
  funext i
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,List.getElem?_drop,
    show M.n+(1+i.val) = M.n+i.val+1 by omega,deck,List.getElem?_cons_succ,
    List.getElem?_map]
  cases t <;> cases ds[M.n+i.val]? <;> rfl

theorem spec_iff (h k : Nat) (ds : List Data) :
    M.spec (M.input h k ds) ↔
      (k = 0 ∧ M.rules.stop (M.first h 1 ds) (M.latter h 1 ds)) ∨
      (k = 1 ∧ M.rules.step (M.first h 1 ds) (M.latter h 1 ds)
        (M.first h 2 ds) (M.latter h 2 ds)) := by
  simp only [spec,named_first,named_latter,input,ite_true,Bool.false_eq_true,ite_false]

theorem accept_sound (exactM : Exact M) (h k : Nat) (ds : List Data)
    (hl : ds.length = M.last) (hd : M.done h k ds M.n) :
    (k = 0 ∧ M.rules.stop (M.first h 1 ds) (M.latter h 1 ds)) ∨
    (k = 1 ∧ M.rules.step (M.first h 1 ds) (M.latter h 1 ds)
      (M.first h 2 ds) (M.latter h 2 ds)) :=
  (M.spec_iff h k ds).mp (exactM.1 _ _ ((M.done_iff h k hl).mp hd))

def env (h k : Nat) (a b c d : Letter) : Pin → Nat
  | .start => h
  | .mode => k
  | .field false false i => a.digit i
  | .field true false i => b.digit i
  | .field false true i => c.digit i
  | .field true true i => d.digit i

theorem prop_input (h k : Nat) (a b c d : Letter) (m : Nat → Nat) :
    M.input h k (M.proposal a b c d m) = env h k a b c d := by
  have hn := M.big
  have leftGet (u v : Letter) (i : Fin 13) :
      (M.values u ++ M.values v).getD (0+i.val+1) 0 = u.digit i := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by rw [values_len]; omega),
      ← List.getD_eq_getElem?_getD,show 0+i.val+1 = 1+i.val by omega,
      M.values_get _ (by omega),payload_slot]
  have rightGet (u v : Letter) (i : Fin 13) :
      (M.values u ++ M.values v).getD (M.n+i.val+1) 0 = v.digit i := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [values_len]; omega),
      ← List.getD_eq_getElem?_getD,values_len,show M.n+i.val+1-M.n = 1+i.val by omega,
      M.values_get _ (by omega),payload_slot]
  funext p
  cases p with
  | start | mode => rfl
  | field s t i =>
    have idx : (if s then M.n else 0)+i.val < M.last := by
      unfold last
      split <;> omega
    simp only [input]
    rw [List.getD_eq_getElem?_getD,M.prop_at _ _ _ _ _ idx,Option.getD_some]
    cases s <;> cases t <;> first | exact leftGet _ _ _ | exact rightGet _ _ _

theorem realize (exactM : Exact M) {a b c d : Letter} {k : Nat}
    (ha : M.small a) (hb : M.small b) (hc : M.small c) (hd : M.small d)
    (hp : b.p = M.inc a.p) (hu : c.p = a.p) (hv : d.p = M.inc a.p)
    (valid : (k = 0 ∧ M.rules.stop a b) ∨ (k = 1 ∧ M.rules.step a b c d)) :
    ∃ ds : List Data, ds.length = M.last ∧ (∀ t ∈ ds, t.ok M) ∧
      M.done a.p k ds M.n ∧
      M.clean a.p 1 ds = M.code a ++ M.code b ∧
      M.clean a.p 2 ds = M.code c ++ M.code d := by
  have hn := M.big
  have bd (p : Pin) : env a.p k a b c d p < M.cap := by
    cases p with
    | start => change a.p < 2*M.n; have := ha.1; omega
    | mode => change k < 2*M.n; rcases valid with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega
    | field s t i =>
      cases s <;> cases t <;> first | exact ha.2 i | exact hb.2 i | exact hc.2 i | exact hd.2 i
  have hs : M.spec (env a.p k a b c d) := by
    have Ea : M.named (env a.p k a b c d) false false = a := pack_digit a
    have Eb : M.named (env a.p k a b c d) true false = b := by
      change pack (M.inc a.p) b.digit = b
      rw [← hp,pack_digit]
    have Ec : M.named (env a.p k a b c d) false true = c := by
      change pack a.p c.digit = c
      rw [← hu,pack_digit]
    have Ed : M.named (env a.p k a b c d) true true = d := by
      change pack (M.inc a.p) d.digit = d
      rw [← hv,pack_digit]
    rw [spec,Ea,Eb,Ec,Ed]
    exact valid
  obtain ⟨m,hm,hm'⟩ := exactM.2 _ bd hs
  refine ⟨M.proposal a b c d m, M.prop_len _ _ _ _ _,M.prop_ok ha hb hc hd hm,?_,
    M.prop_clean _ _ _ _ _ 1 _ rfl hp hu hv,M.prop_clean _ _ _ _ _ 2 _ rfl hp hu hv⟩
  rw [M.done_iff _ _ (M.prop_len _ _ _ _ _),M.prop_input]
  intro q hq
  have hs' (i : Fin 4) :
      (M.table q i).eval (env a.p k a b c d) (scratch (M.proposal a b c d m)) =
      (M.table q i).eval (env a.p k a b c d) m := by
    have hf := M.fits q i
    cases he : M.table q i with
    | lit _ | pin _ => rfl
    | mem j =>
      rw [he] at hf
      change j < M.last at hf
      change scratch _ j = _
      rw [scratch,List.getD_eq_getElem?_getD,M.prop_at _ _ _ _ _ hf]
      rfl
  simp only [hs']
  exact hm' q hq

end SQ.Machine
