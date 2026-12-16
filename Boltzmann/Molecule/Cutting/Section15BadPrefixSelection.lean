module

public import Boltzmann.Molecule.Cutting.Section15BadPrefixWord

/-!
# Minimal bad prefix of the original finite collision word

Source: Definition 4.6 and Section 15's rank-window selection. The first
bad prefix is selected from the literal prefixes of the supplied word.
Every earlier component cap is proved by minimality, and the two doubled
upper bounds are consequences of the actual one-edge insertion formulas.
The returned event index names the original pair, not a chosen numerical
rank sequence. All original particle labels and repeated events remain.

The whole-word violation is an input, not an asserted consequence of an
unrealized error-domain oracle. This graph selection does not yet provide
the prescribed molecule reduction or its exact-root Definition 3.20 data.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical Boltzmann.Combinatorics

/-- A genuinely bad whole word has a first bad original event prefix.
Its actual pair component has the proved rank window OR particle-cap
alternative, with both doubled upper bounds available simultaneously. -/
theorem section15Word_first_bad_prefix {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (Lambda Gamma : ℕ) (lambdaPositive : 1 ≤ Lambda) (gammaPositive : 1 ≤ Gamma)
    (bad : ¬ (orderedPhysicalCollisionWordGraph word).Section15ComponentCaps Lambda Gamma) :
    ∃ index : Fin word.length,
      (∀ earlier ≤ index.val,
        (orderedPhysicalCollisionWordGraph (word.take earlier)).Section15ComponentCaps Lambda Gamma) ∧
      let graph := orderedPhysicalCollisionWordGraph (word.take (index.val + 1))
      let particle := (word.get index).1.1
      Fintype.card (graph.ComponentVertex (graph.componentOf particle)) ≤ 2 * Lambda ∧
        (graph.componentSubgraph (graph.componentOf particle)).circuitRank ≤ 2 * (Gamma : ℤ) ∧
        (Lambda < Fintype.card (graph.ComponentVertex (graph.componentOf particle)) ∨
          (Gamma : ℤ) < (graph.componentSubgraph (graph.componentOf particle)).circuitRank) := by
  let failed : ℕ → Prop := fun length =>
    ¬ (orderedPhysicalCollisionWordGraph (word.take length)).Section15ComponentCaps Lambda Gamma
  have wholeFailed : failed word.length := by
    exact (congrArg (fun entries : List {pair : Fin N × Fin N // pair.1 ≠ pair.2} =>
      ¬ (orderedPhysicalCollisionWordGraph entries).Section15ComponentCaps Lambda Gamma)
      (List.take_length (l := word))).mpr bad
  have existsFailure : ∃ length, failed length := ⟨word.length, wholeFailed⟩
  let length := Nat.find existsFailure
  have failure : failed length := Nat.find_spec existsFailure
  have within : length ≤ word.length := Nat.find_min' existsFailure wholeFailed
  have positive : 0 < length := by
    by_contra notPositive
    have zero : length = 0 := by omega
    letI : IsEmpty (Fin ([] : List {pair : Fin N × Fin N // pair.1 ≠ pair.2}).length) :=
      inferInstanceAs (IsEmpty (Fin 0))
    have emptyCaps := (orderedPhysicalCollisionWordGraph
      ([] : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})).section15ComponentCaps_empty
        Lambda Gamma lambdaPositive
    apply failure
    rw [zero, List.take_zero]
    exact emptyCaps
  let index : Fin word.length := ⟨length - 1, by omega⟩
  have successor : index.val + 1 = length := by dsimp [index]; omega
  have earlierCaps : ∀ earlier ≤ index.val,
      (orderedPhysicalCollisionWordGraph (word.take earlier)).Section15ComponentCaps Lambda Gamma := by
    intro earlier before
    have smaller : earlier < length := by omega
    exact not_not.mp (Nat.find_min existsFailure smaller)
  refine ⟨index, earlierCaps, ?_⟩
  have prefixEq : word.take (index.val + 1) = word.take index.val ++ [word.get index] := by
    exact List.take_succ_eq_append_getElem index.isLt
  have appendedBad :
      ¬ (orderedPhysicalCollisionWordGraph (word.take index.val ++ [word.get index])).Section15ComponentCaps
        Lambda Gamma := by
    rw [← prefixEq, successor]
    exact failure
  dsimp only
  rw [prefixEq]
  exact section15WordAppend_bad_component (word.take index.val) (word.get index)
    Lambda Gamma gammaPositive (earlierCaps index.val le_rfl) appendedBad

end
end Boltzmann.Molecule
