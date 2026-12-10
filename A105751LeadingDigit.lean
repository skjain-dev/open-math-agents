import Lean

/-! The finite collision calculation for leading digits at the split prime 5. -/

namespace A105751

private def stripFive (modulus : Int) : Nat → Int → Int × Int
  | 0, z => (0, z % modulus)
  | fuel + 1, z =>
    if z % 5 = 0 then
      let (value, unit) := stripFive modulus fuel (z / 5)
      (value + 1, unit)
    else (0, z % modulus)

private def multiply (modulus : Int) (a b : Int × Int) : Int × Int :=
  (a.1 + b.1, (a.2 * b.2) % modulus)

private def phase (fuel : Nat) (modulus : Int) (inversePower : Nat)
    (x : Int) (a : Nat) (left right : Bool) : Int × Int :=
  let numerator := (List.range (a + left.toNat)).foldl
    (fun prod (j : Nat) => multiply modulus prod (stripFive modulus fuel (Int.ofNat j - x))) (0, 1)
  let denominator := (List.range (a + right.toNat)).foldl
    (fun prod (j : Nat) => multiply modulus prod (stripFive modulus fuel (-Int.ofNat j - 1 - x))) (0, 1)
  (numerator.1 - denominator.1, (numerator.2 * denominator.2 ^ inversePower) % modulus)

private def representatives (cutoff period modulus : Nat) : List Int :=
  (List.range period).map (fun x => (period : Int) + Int.ofNat x) ++
    (List.range 10).flatMap fun (j : Nat) =>
      ((List.range modulus).filter (fun u => u % 5 != 0)).map
        (fun u => Int.ofNat j - 5 + (cutoff : Int) * Int.ofNat u)

private def collisionTable (left right : Bool) : Bool :=
  (representatives 25 25 5).all fun x =>
    let digits := List.range 5
    digits.all fun a =>
      let matching := digits.filter (fun b => phase 2 5 3 x a left right == phase 2 5 3 x b left right)
      decide (matching.length ≤ 2 ∨ matching = [0, 2, 4])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem leadingDigitCollisionTable :
    collisionTable false false = true ∧ collisionTable false true = true ∧
      collisionTable true false = true ∧ collisionTable true true = true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

private def collisionTableMod25 (left right : Bool) : Bool :=
  (representatives 125 625 25).all fun x =>
    (List.range 5).all fun d =>
      let corrected := fun (a : Nat) =>
        let (value, unit) := phase 4 25 19 x a left right
        (value, (unit * (1 + 5 * (a : Int) * (d : Int))) % 25)
      if corrected 0 == corrected 2 && corrected 0 == corrected 4 then
        d == 0 && (if left == right then x % 125 == 62 else if left then x % 25 == 0 else x % 25 == 24)
      else true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem leadingDigitCollisionTableMod25 :
    collisionTableMod25 false false = true ∧ collisionTableMod25 false true = true ∧
      collisionTableMod25 true false = true ∧ collisionTableMod25 true true = true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms leadingDigitCollisionTable
#print axioms leadingDigitCollisionTableMod25

end A105751
