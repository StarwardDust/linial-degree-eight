import Cert

/-!
Family A. Local vertices 0 and 1 are the portals. Vertices 2–4 are X,
5–7 are Y. The two roots are 8 and 24.
Each root is followed by 5 singleton vertices and 10 pair vertices.
The offsets are independent of the numbering in the Python audit.
-/
namespace Linial
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def rowsA : List (List Nat) := [
    [1,2,3,4,5,6,7],
    [0,2,3,4,5,6,7],
    [0,1,3,4,5,6,7,8],
    [0,1,2,4,5,6,7,8],
    [0,1,2,3,5,6,7,8],
    [0,1,2,3,4,6,7,24],
    [0,1,2,3,4,5,7,24],
    [0,1,2,3,4,5,6,24],
    [2,3,4,9,10,11,12,13],
    [8,10,11,12,13,14,15,16,17],
    [8,9,11,12,13,14,18,19,20],
    [8,9,10,12,13,15,18,21,22],
    [8,9,10,11,13,16,19,21,23],
    [8,9,10,11,12,17,20,22,23],
    [9,10,15,16,17,18,19,20],
    [9,11,14,16,17,18,21,22],
    [9,12,14,15,17,19,21,23],
    [9,13,14,15,16,20,22,23],
    [10,11,14,15,19,20,21,22],
    [10,12,14,16,18,20,21,23],
    [10,13,14,17,18,19,22,23],
    [11,12,15,16,18,19,22,23],
    [11,13,15,17,18,20,21,23],
    [12,13,16,17,19,20,21,22],
    [5,6,7,25,26,27,28,29],
    [24,26,27,28,29,30,31,32,33],
    [24,25,27,28,29,30,34,35,36],
    [24,25,26,28,29,31,34,37,38],
    [24,25,26,27,29,32,35,37,39],
    [24,25,26,27,28,33,36,38,39],
    [25,26,31,32,33,34,35,36],
    [25,27,30,32,33,34,37,38],
    [25,28,30,31,33,35,37,39],
    [25,29,30,31,32,36,38,39],
    [26,27,30,31,35,36,37,38],
    [26,28,30,32,34,36,37,39],
    [26,29,30,33,34,35,38,39],
    [27,28,31,32,34,35,38,39],
    [27,29,31,33,34,36,37,39],
    [28,29,32,33,35,36,37,38]]

def blockA : Block where
  m := 40
  u := 0
  v := 1
  diff := by decide
  edge := fun x y => (rowsA[x.val]?.getD []).contains y.val

namespace FamilyA


theorem sym : ∀ x y : Fin 40, blockA.edge x y = true → blockA.edge y x = true := by
  decide +kernel

theorem irr : ∀ x : Fin 40, blockA.edge x x = false := by decide +kernel

theorem degrees : ∀ x : Fin 40, localDeg blockA x = 8 ∨ localDeg blockA x = 9 := by
  decide +kernel

def center : Zone blockA := [2,3,4,5,6,7]
def centerCuts : Table blockA := [
    ([8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23], [2,3,4]),
    ([24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39], [5,6,7])]

theorem centerCost (C : Fin 40 → Bool) (h : Here blockA C) : 2 ≤ cnt center C :=
  cost blockA C h center centerCuts 2 (by decide +kernel) (by decide +kernel)

def left : Zone blockA := [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
def leftCuts : Table blockA := [
    ([9,10,11,12,13,14,15,16,17,18,19,20,21,22,23], [8]),
    ([14,15,16,17,18,19,20,21,22,23], [9,10,11,12,13]),
    ([14], [9,10,15,16,17,18,19,20]),
    ([15], [9,11,14,16,17,18,21,22]),
    ([16], [9,12,14,15,17,19,21,23]),
    ([17], [9,13,14,15,16,20,22,23]),
    ([18], [10,11,14,15,19,20,21,22]),
    ([19], [10,12,14,16,18,20,21,23]),
    ([20], [10,13,14,17,18,19,22,23]),
    ([21], [11,12,15,16,18,19,22,23]),
    ([22], [11,13,15,17,18,20,21,23]),
    ([23], [12,13,16,17,19,20,21,22]),
    ([14,15,18], [9,10,11,16,17,19,20,21,22]),
    ([14,16,19], [9,10,12,15,17,18,20,21,23]),
    ([14,17,20], [9,10,13,15,16,18,19,22,23]),
    ([15,16,21], [9,11,12,14,17,18,19,22,23]),
    ([15,17,22], [9,11,13,14,16,18,20,21,23]),
    ([16,17,23], [9,12,13,14,15,19,20,21,22]),
    ([18,19,21], [10,11,12,14,15,16,20,22,23]),
    ([18,20,22], [10,11,13,14,15,17,19,21,23]),
    ([19,20,23], [10,12,13,14,16,17,18,21,22]),
    ([21,22,23], [11,12,13,15,16,17,18,19,20]),
    ([14,15,16,18,19,21], [9,10,11,12,17,20,22,23]),
    ([14,15,17,18,20,22], [9,10,11,13,16,19,21,23]),
    ([14,16,17,19,20,23], [9,10,12,13,15,18,21,22]),
    ([15,16,17,21,22,23], [9,11,12,13,14,18,19,20]),
    ([18,19,20,21,22,23], [10,11,12,13,14,15,16,17])]

theorem leftCost (C : Fin 40 → Bool) (h : Here blockA C) : 5 ≤ cnt left C :=
  cost blockA C h left leftCuts 5 (by decide +kernel) (by decide +kernel)

def right : Zone blockA := [24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39]
def rightCuts : Table blockA := [
    ([25,26,27,28,29,30,31,32,33,34,35,36,37,38,39], [24]),
    ([30,31,32,33,34,35,36,37,38,39], [25,26,27,28,29]),
    ([30], [25,26,31,32,33,34,35,36]),
    ([31], [25,27,30,32,33,34,37,38]),
    ([32], [25,28,30,31,33,35,37,39]),
    ([33], [25,29,30,31,32,36,38,39]),
    ([34], [26,27,30,31,35,36,37,38]),
    ([35], [26,28,30,32,34,36,37,39]),
    ([36], [26,29,30,33,34,35,38,39]),
    ([37], [27,28,31,32,34,35,38,39]),
    ([38], [27,29,31,33,34,36,37,39]),
    ([39], [28,29,32,33,35,36,37,38]),
    ([30,31,34], [25,26,27,32,33,35,36,37,38]),
    ([30,32,35], [25,26,28,31,33,34,36,37,39]),
    ([30,33,36], [25,26,29,31,32,34,35,38,39]),
    ([31,32,37], [25,27,28,30,33,34,35,38,39]),
    ([31,33,38], [25,27,29,30,32,34,36,37,39]),
    ([32,33,39], [25,28,29,30,31,35,36,37,38]),
    ([34,35,37], [26,27,28,30,31,32,36,38,39]),
    ([34,36,38], [26,27,29,30,31,33,35,37,39]),
    ([35,36,39], [26,28,29,30,32,33,34,37,38]),
    ([37,38,39], [27,28,29,31,32,33,34,35,36]),
    ([30,31,32,34,35,37], [25,26,27,28,33,36,38,39]),
    ([30,31,33,34,36,38], [25,26,27,29,32,35,37,39]),
    ([30,32,33,35,36,39], [25,26,28,29,31,34,37,38]),
    ([31,32,33,37,38,39], [25,27,28,29,30,34,35,36]),
    ([34,35,36,37,38,39], [26,27,28,29,30,31,32,33])]

theorem rightCost (C : Fin 40 → Bool) (h : Here blockA C) : 5 ≤ cnt right C :=
  cost blockA C h right rightCuts 5 (by decide +kernel) (by decide +kernel)

theorem low : LocalCost blockA 12 :=
  from_tables blockA center left right 2 5 5 (by decide +kernel) centerCost leftCost rightCost

def oneSet (x : Fin 40) : Bool := [0,2,5,8,9,10,11,12,24,25,26,27,28].contains x.val
theorem one : Choice blockA 12 true false oneSet := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  exact check_cds (List.finRange 40) index_mem blockA.edge oneSet 2 3 sym
    (by decide +kernel) (by decide +kernel)

def twoSet (x : Fin 40) : Bool := [1,2,5,8,9,10,11,12,24,25,26,27,28].contains x.val
theorem two : Choice blockA 12 false true twoSet := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  exact check_cds (List.finRange 40) index_mem blockA.edge twoSet 2 3 sym
    (by decide +kernel) (by decide +kernel)

def bothSet (x : Fin 40) : Bool := [0,1,2,5,8,9,10,11,12,24,25,26,27,28].contains x.val
theorem both : Choice blockA 12 true true bothSet := by
  refine ⟨by decide, by decide, ?_, by decide +kernel⟩
  exact check_cds (List.finRange 40) index_mem blockA.edge bothSet 2 3 sym
    (by decide +kernel) (by decide +kernel)

theorem cert : Certified blockA 12 := by
  refine ⟨sym,irr,by decide,⟨2,by decide,by decide⟩,low,?_⟩
  intro p q h
  cases p <;> cases q
  · simp at h
  · exact ⟨_,two⟩
  · exact ⟨_,one⟩
  · exact ⟨_,both⟩

end FamilyA
end Linial
