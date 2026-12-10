import Lean

/-! The normalized rational sum's leading residues and slopes at small split primes. -/

namespace A105751

private def reciprocalPowers (p order : Nat) : Array Nat :=
  ((List.range (p - 1)).foldl
    (fun (state : Array Nat × Nat) j =>
      let next := (state.2 + (j + 1) ^ (order * (p - 2))) % p
      (state.1.push next, next)) (#[0], 0)).1

private def sumStates (p : Nat) : List (Nat × Nat × Nat × Nat) :=
  let h := reciprocalPowers p 1
  let h2 := reciprocalPowers p 2
  (List.range p).flatMap fun c =>
    (List.range c).flatMap fun index =>
      let i := index + 1
      [i - 1, i].filterMap fun j =>
        if c + j < p && (2 * p + h[c - i]! + h[c + j]! - 2 * h[c]!) % p == 0 then
          let slope := (2 * p + 2 * h2[c]! - h2[c - i]! - h2[c + j]!) % p
          some (c, i, j, slope)
        else none

private def allSimple (p : Nat) : Bool :=
  (sumStates p).all fun row => row.2.2.2 != 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem normalizedSumStatesSeventeen :
    sumStates 17 = [(5, 2, 1, 5), (10, 2, 1, 3)] := by
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem normalizedSumStatesSimple :
    allSimple 13 = true ∧ allSimple 29 = true ∧ allSimple 37 = true := by
  exact ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem normalizedSumStateNonsimpleFortyOne :
    (sumStates 41).contains (11, 3, 2, 0) = true := by
  rfl

#print axioms normalizedSumStatesSeventeen
#print axioms normalizedSumStatesSimple
#print axioms normalizedSumStateNonsimpleFortyOne

end A105751
