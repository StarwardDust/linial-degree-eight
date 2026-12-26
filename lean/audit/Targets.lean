import Linial8

/- The original four goals are repeated here as regression tests.
   This file is downstream of the proofs and cannot supply premises to them. -/
namespace Linial

#check family_A
example (k : Nat) (hk : 2 ≤ k) :
    GraphData (verts blockA k) (Adj blockA) ∧
    (verts blockA k).length = 40*k ∧
    (∀ x, degree (verts blockA k) (Adj blockA) x = 8 ∨
          degree (verts blockA k) (Adj blockA) x = 9) ∧
    (∃ x, degree (verts blockA k) (Adj blockA) x = 8) ∧
    ExactLeaves (verts blockA k) (Adj blockA) (26*k+2) :=
  family_A k hk

#check family_B
example (k : Nat) (hk : 2 ≤ k) :
    GraphData (verts blockB k) (Adj blockB) ∧
    (verts blockB k).length = 35*k ∧
    (∀ x, degree (verts blockB k) (Adj blockB) x = 8) ∧
    ExactLeaves (verts blockB k) (Adj blockB) (23*k+2) :=
  family_B k hk

#check unbounded_deficit
example (D N : Nat) :
    ∃ (V : Type) (L : List V) (E : V → V → Prop),
    GraphData L E ∧ N ≤ L.length ∧ 9 ≤ L.length ∧
    (∀ x, degree L E x = 8) ∧
    (∃ T, SpanningTree E T) ∧
    ∀ T, SpanningTree E T → 3 * leafCount L T + D < 2 * L.length :=
  unbounded_deficit D N

#check not_linial_eight
example : ¬ LinialEight :=
  not_linial_eight

-- In a two-block ring the successor and predecessor coincide.
example : (verts blockA 2).length = 80 ∧ ExactLeaves (verts blockA 2) (Adj blockA) 54 :=
  ⟨(family_A 2 (by decide)).2.1, (family_A 2 (by decide)).2.2.2.2⟩

example : (verts blockB 2).length = 70 ∧ ExactLeaves (verts blockB 2) (Adj blockB) 48 :=
  ⟨(family_B 2 (by decide)).2.1, (family_B 2 (by decide)).2.2.2⟩

example {V : Type} (L : List V) (nd : L.Nodup) (full : ∀ x, x ∈ L)
    (T : V → V → Prop) (x : V) : IsLeaf T x ↔ degree L T x = 1 :=
  isLeaf_iff_neighborCount L nd full T x

#print GraphData
#print Conn
#print enumV
#print verts
#print Adj
#print degree
#print SpanningTree
#print IsLeaf
#print leafCount
#print ExactLeaves
#print LinialEight

end Linial
