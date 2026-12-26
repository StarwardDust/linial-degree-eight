import Assembly
import FamilyA
import FamilyB

/-!
# Linial's leaf bound at minimum degree eight

All numbers are natural. A universal real additive lower bound exists iff
an integer loss D ≥ 0 suffices in the inequality 2n ≤ 3L + D.
The final theorem gives strict counterexamples even with arbitrarily
large prescribed loss and arbitrarily large prescribed minimum order.
-/
namespace Linial

def GraphData {V : Type} (L : List V) (E : V → V → Prop) : Prop :=
  L.Nodup ∧ (∀ x, x ∈ L) ∧ (∀ x y, E x y → E y x) ∧
  (∀ x, ¬ E x x) ∧ Conn E (fun _ => true)

theorem data_of_exact {k : Nat} (B : Block) (n : Nat) (h : Certified B n)
    (hk : 2 ≤ k) (l : Nat) (ex : ExactLeaves (verts B k) (Adj B) l) :
    GraphData (verts B k) (Adj B) := by
  obtain ⟨T,⟨sub,_,tc,_⟩,_⟩ := ex.2
  refine ⟨enumV_nodup _ (index_nodup _),enumV_mem _ index_mem,
    ring_sym B n h hk,ring_noLoops B n h hk,?_⟩
  intro S a b
  obtain ⟨x,y,u,v,t,p,q⟩ := tc S a b
  exact ⟨x,y,u,v,sub x y t,p,q⟩

theorem family_A (k : Nat) (hk : 2 ≤ k) :
    GraphData (verts blockA k) (Adj blockA) ∧
    (verts blockA k).length = 40*k ∧
    (∀ x, degree (verts blockA k) (Adj blockA) x = 8 ∨
          degree (verts blockA k) (Adj blockA) x = 9) ∧
    (∃ x, degree (verts blockA k) (Adj blockA) x = 8) ∧
    ExactLeaves (verts blockA k) (Adj blockA) (26*k+2) := by
  have ex := exact_ring blockA 12 FamilyA.cert hk (26*k+2)
    (by change 3 ≤ k * 40; omega) (by change 26*k+2 + (k*14-2) = k*40; omega)
  refine ⟨data_of_exact blockA 12 FamilyA.cert hk _ ex,
    (order_ring _ _).trans (Nat.mul_comm _ _), ?_, ?_, ex⟩
  · intro x
    rw [deg_ring blockA hk]
    exact FamilyA.degrees x.2
  · refine ⟨(⟨0,by omega⟩,blockA.u),?_⟩
    rw [deg_ring blockA hk]
    change localDeg blockA blockA.u = 8
    decide +kernel

theorem family_B (k : Nat) (hk : 2 ≤ k) :
    GraphData (verts blockB k) (Adj blockB) ∧
    (verts blockB k).length = 35*k ∧
    (∀ x, degree (verts blockB k) (Adj blockB) x = 8) ∧
    ExactLeaves (verts blockB k) (Adj blockB) (23*k+2) := by
  have ex := exact_ring blockB 10 FamilyB.cert hk (23*k+2)
    (by change 3 ≤ k * 35; omega) (by change 23*k+2 + (k*12-2) = k*35; omega)
  refine ⟨data_of_exact blockB 10 FamilyB.cert hk _ ex,
    (order_ring _ _).trans (Nat.mul_comm _ _), ?_, ex⟩
  intro x
  rw [deg_ring blockB hk]
  exact FamilyB.degrees x.2

/-- Unbounded deficit witnessed by connected simple 8-regular graphs. -/
theorem unbounded_deficit (D N : Nat) :
    ∃ (V : Type) (L : List V) (E : V → V → Prop),
    GraphData L E ∧ N ≤ L.length ∧ 9 ≤ L.length ∧
    (∀ x, degree L E x = 8) ∧
    (∃ T, SpanningTree E T) ∧
    ∀ T, SpanningTree E T → 3 * leafCount L T + D < 2 * L.length := by
  let k := D + N + 7
  obtain ⟨data,sz,deg,up,T,t,_⟩ := family_B k (by unfold k; omega)
  refine ⟨_,verts blockB k,Adj blockB,data,by omega,by omega,deg,⟨T,t⟩,?_⟩
  intro U u
  have := up U u
  omega

/-- The degree-eight claim with an arbitrary additive loss after scaling by three. -/
def LinialEight : Prop :=
  ∃ D : Nat, ∀ (V : Type) (L : List V) (E : V → V → Prop),
    GraphData L E → 9 ≤ L.length → (∀ x, 8 ≤ degree L E x) →
    ∃ T, SpanningTree E T ∧ 2 * L.length ≤ 3 * leafCount L T + D

theorem not_linial_eight : ¬ LinialEight := by
  rintro ⟨D,h⟩
  obtain ⟨V,L,E,g,_,big,reg,_,bad⟩ := unbounded_deficit D 0
  obtain ⟨T,t,good⟩ := h V L E g big (fun x => Nat.le_of_eq (reg x).symm)
  exact Nat.not_le_of_lt (bad T t) good

#print axioms family_A
#print axioms family_B
#print axioms unbounded_deficit
#print axioms not_linial_eight

end Linial
