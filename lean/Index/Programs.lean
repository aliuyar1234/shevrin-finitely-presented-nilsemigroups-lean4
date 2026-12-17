import Index.Compile

namespace SQ.Clock
open Glyph
variable {S : Type} {f : Letter → Rel S}

theorem startProgram (h : Valid system f) :
    ∀ t, atRow (raw f) (.z t) = atRow (raw f) (.act false 0 t) := by
  have H := compile h Plan.init
  simp only [anyN,lit,all_many,all_one,all_nil,Claim,Bool.false_eq_true,ite_false] at H
  simp [atRow,Row.code,Row.tag,Row.body,rep,List.replicate_succ] at H ⊢
  exact H

theorem zeroProgram (h : Valid system f) (l : Bool) :
    ∀ i t u, atRow (raw f) (.act true i t) ⋄ atRow (raw f) (.act l 0 u) = bot := by
  have H := compile h (Plan.zero l)
  simp only [anyN,lit,all_many,all_one,all_nil,Claim,ite_true] at H
  simp [atRow,Row.code,Row.tag,Row.body,rep,List.replicate_succ] at H ⊢
  exact H

theorem succProgram (h : Valid system f) (l : Bool) :
    ∀ i t j u, atRow (raw f) (.act false i t) ⋄ atRow (raw f) (.act l (j+1) u) = bot := by
  have H := compile h (Plan.succ l)
  simp only [anyN,lit,all_many,all_one,all_nil,Claim,ite_true] at H
  simp [atRow,Row.code,Row.tag,Row.body,rep,List.replicate_succ] at H ⊢
  exact H

theorem thinProgram (h : Valid system f) :
    ∀ i t, atRow (raw f) (.act false i t) ⋄ atRow (raw f) (.z 0) = bot := by
  have H := compile h Plan.thin
  simp only [anyN,lit,all_many,all_one,all_nil,Claim,ite_true] at H
  simp [atRow,Row.code,Row.tag,Row.body,rep,List.replicate_succ] at H ⊢
  exact H

theorem takeProgram (h : Valid system f) :
    ∀ i t u, atRow (raw f) (.act false i t) ⋄ atRow (raw f) (.z (u+1)) =
      atRow (raw f) (.temp false 0 i t) ⋄ atRow (raw f) (.last false 0 u) := by
  have H := compile h Plan.take
  simp only [anyN,lit,all_many,all_one,all_nil,Claim,Bool.false_eq_true,ite_false] at H
  simp [atRow,Row.code,Row.tag,Row.body,rep,List.replicate_succ] at H ⊢
  exact H

theorem moveProgram (h : Valid system f) (l : Bool) :
    ∀ r s t k u, atRow (raw f) (.temp l r (s+1) t) ⋄ atRow (raw f) (.last l k (u+1)) =
      atRow (raw f) (.temp l (r+1) s t) ⋄ atRow (raw f) (.last l (k+1) u) := by
  have H := compile h (Plan.move l)
  simp only [anyN,lit,all_many,all_one,all_nil,Claim,Bool.false_eq_true,ite_false] at H
  simp only [rep_push] at H
  simp [atRow,Row.code,Row.tag,Row.body,rep,List.replicate_succ] at H ⊢
  exact H

theorem leftProgram (h : Valid system f) (l : Bool) :
    ∀ s t k u, atRow (raw f) (.temp l 0 s t) ⋄ atRow (raw f) (.last l (k+1) u) = bot := by
  have H := compile h (Plan.left l)
  simp only [anyN,lit,all_many,all_one,all_nil,Claim,ite_true] at H
  simp [atRow,Row.code,Row.tag,Row.body,rep,List.replicate_succ] at H ⊢
  exact H

theorem rightProgram (h : Valid system f) (l : Bool) :
    ∀ r s t u, atRow (raw f) (.temp l (r+1) s t) ⋄ atRow (raw f) (.last l 0 u) = bot := by
  have H := compile h (Plan.right l)
  simp only [anyN,lit,all_many,all_one,all_nil,Claim,ite_true] at H
  simp [atRow,Row.code,Row.tag,Row.body,rep,List.replicate_succ] at H ⊢
  exact H

theorem fullProgram (h : Valid system f) (l : Bool) :
    ∀ r s t k, atRow (raw f) (.temp l r (s+1) t) ⋄ atRow (raw f) (.last l k 0) = bot := by
  have H := compile h (Plan.full l)
  simp only [anyN,lit,all_many,all_one,all_nil,Claim,ite_true] at H
  simp [atRow,Row.code,Row.tag,Row.body,rep,List.replicate_succ] at H ⊢
  exact H

theorem giveProgram (h : Valid system f) (l : Bool) :
    ∀ i t k u, atRow (raw f) (.temp l i 0 t) ⋄ atRow (raw f) (.last l k u) =
      atRow (raw f) (.act true i t) ⋄ atRow (raw f) (.act l (k+1) u) := by
  have H := compile h (Plan.give l)
  simp only [anyN,lit,all_many,all_one,all_nil,Claim,Bool.false_eq_true,ite_false] at H
  simp only [rep_push] at H
  simp [atRow,Row.code,Row.tag,Row.body,rep,List.replicate_succ] at H ⊢
  exact H

theorem shapeProgram (h : Valid system f) (p q : Row) (he : tagOut p.tag ≠ tagIn q.tag) :
    atRow (raw f) p ⋄ atRow (raw f) q = bot := by
  have H := compile h (Plan.boundary _ _ he)
  simp only [anyN,lit,all_many,all_one,all_nil,Claim,ite_true] at H
  obtain ⟨r,s,i,j,ep⟩ := onBlock p
  obtain ⟨u,v,n,m,eq⟩ := onBlock q
  unfold atRow
  rw [ep,eq]
  simp [block] at H ⊢
  exact H r s i j u v n m

theorem implemented (h : Valid system f) : Laws (atRow (raw f)) :=
  ⟨shapeProgram h,startProgram h,zeroProgram h,succProgram h,thinProgram h,
    takeProgram h,moveProgram h,leftProgram h,rightProgram h,fullProgram h,giveProgram h⟩

end SQ.Clock
