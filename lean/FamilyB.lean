import Cert

/-!
Family B. Local vertices 0 and 1 are the portals. Vertices 2–4 are X,
5–7 are Y. Vertex 8 is z. The two roots are 9 and 22.
Each root is followed by 4 singleton vertices and 8 pair vertices.
The offsets are independent of the numbering in the Python audit.
-/
namespace Linial
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def rowsB : List (List Nat) := [
    [1,2,3,4,5,6,7],
    [0,2,3,4,5,6,7],
    [0,1,3,4,6,7,8,9],
    [0,1,2,4,5,7,8,9],
    [0,1,2,3,5,6,8,9],
    [0,1,3,4,6,7,8,22],
    [0,1,2,4,5,7,8,22],
    [0,1,2,3,5,6,8,22],
    [2,3,4,5,6,7,9,22],
    [2,3,4,8,10,11,12,13],
    [9,11,12,13,14,16,18,20],
    [9,10,12,13,14,17,19,20],
    [9,10,11,13,15,16,19,21],
    [9,10,11,12,15,17,18,21],
    [10,11,16,17,18,19,20,21],
    [12,13,16,17,18,19,20,21],
    [10,12,14,15,18,19,20,21],
    [11,13,14,15,18,19,20,21],
    [10,13,14,15,16,17,20,21],
    [11,12,14,15,16,17,20,21],
    [10,11,14,15,16,17,18,19],
    [12,13,14,15,16,17,18,19],
    [5,6,7,8,23,24,25,26],
    [22,24,25,26,27,29,31,33],
    [22,23,25,26,27,30,32,33],
    [22,23,24,26,28,29,32,34],
    [22,23,24,25,28,30,31,34],
    [23,24,29,30,31,32,33,34],
    [25,26,29,30,31,32,33,34],
    [23,25,27,28,31,32,33,34],
    [24,26,27,28,31,32,33,34],
    [23,26,27,28,29,30,33,34],
    [24,25,27,28,29,30,33,34],
    [23,24,27,28,29,30,31,32],
    [25,26,27,28,29,30,31,32]]

def blockB : Block where
  m := 35
  u := 0
  v := 1
  diff := by decide
  edge := fun x y => (rowsB[x.val]?.getD []).contains y.val

namespace FamilyB


theorem sym : ∀ x y : Fin 35, blockB.edge x y = true → blockB.edge y x = true := by
  decide +kernel

theorem irr : ∀ x : Fin 35, blockB.edge x x = false := by decide +kernel

theorem degrees : ∀ x : Fin 35, localDeg blockB x = 8 := by
  decide +kernel

def center : Zone blockB := [2,3,4,5,6,7,8]
def centerCuts : Table blockB := [
    ([9,10,11,12,13,14,15,16,17,18,19,20,21], [2,3,4,8]),
    ([22,23,24,25,26,27,28,29,30,31,32,33,34], [5,6,7,8]),
    ([8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34], [2,3,4,5,6,7])]

theorem centerCost (C : Fin 35 → Bool) (h : Here blockB C) : 2 ≤ cnt center C :=
  cost blockB C h center centerCuts 2 (by decide +kernel) (by decide +kernel)

def left : Zone blockB := [9,10,11,12,13,14,15,16,17,18,19,20,21]
def leftCuts : Table blockB := [
    ([10,11,12,13,14,15,16,17,18,19,20,21], [9]),
    ([14,15,16,17,18,19,20,21], [10,11,12,13]),
    ([14], [10,11,16,17,18,19,20,21]),
    ([15], [12,13,16,17,18,19,20,21]),
    ([16], [10,12,14,15,18,19,20,21]),
    ([17], [11,13,14,15,18,19,20,21]),
    ([18], [10,13,14,15,16,17,20,21]),
    ([19], [11,12,14,15,16,17,20,21]),
    ([20], [10,11,14,15,16,17,18,19]),
    ([21], [12,13,14,15,16,17,18,19])]

theorem leftCost (C : Fin 35 → Bool) (h : Here blockB C) : 4 ≤ cnt left C :=
  cost blockB C h left leftCuts 4 (by decide +kernel) (by decide +kernel)

def right : Zone blockB := [22,23,24,25,26,27,28,29,30,31,32,33,34]
def rightCuts : Table blockB := [
    ([23,24,25,26,27,28,29,30,31,32,33,34], [22]),
    ([27,28,29,30,31,32,33,34], [23,24,25,26]),
    ([27], [23,24,29,30,31,32,33,34]),
    ([28], [25,26,29,30,31,32,33,34]),
    ([29], [23,25,27,28,31,32,33,34]),
    ([30], [24,26,27,28,31,32,33,34]),
    ([31], [23,26,27,28,29,30,33,34]),
    ([32], [24,25,27,28,29,30,33,34]),
    ([33], [23,24,27,28,29,30,31,32]),
    ([34], [25,26,27,28,29,30,31,32])]

theorem rightCost (C : Fin 35 → Bool) (h : Here blockB C) : 4 ≤ cnt right C :=
  cost blockB C h right rightCuts 4 (by decide +kernel) (by decide +kernel)

theorem low : LocalCost blockB 10 :=
  from_tables blockB center left right 2 4 4 (by decide +kernel) centerCost leftCost rightCost

def oneSet (x : Fin 35) : Bool := [0,2,8,9,10,11,12,22,23,24,25].contains x.val
theorem one : Choice blockB 10 true false oneSet := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  exact check_cds (List.finRange 35) index_mem blockB.edge oneSet 2 3 sym
    (by decide +kernel) (by decide +kernel)

def twoSet (x : Fin 35) : Bool := [1,2,8,9,10,11,12,22,23,24,25].contains x.val
theorem two : Choice blockB 10 false true twoSet := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  exact check_cds (List.finRange 35) index_mem blockB.edge twoSet 2 3 sym
    (by decide +kernel) (by decide +kernel)

def bothSet (x : Fin 35) : Bool := [0,1,2,8,9,10,11,12,22,23,24,25].contains x.val
theorem both : Choice blockB 10 true true bothSet := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  exact check_cds (List.finRange 35) index_mem blockB.edge bothSet 2 3 sym
    (by decide +kernel) (by decide +kernel)

theorem cert : Certified blockB 10 := by
  refine ⟨sym,irr,by decide,⟨2,by decide,by decide⟩,low,?_⟩
  intro p q h
  cases p <;> cases q
  · simp at h
  · exact ⟨_,two⟩
  · exact ⟨_,one⟩
  · exact ⟨_,both⟩

end FamilyB
end Linial
