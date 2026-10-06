module

public import Boltzmann.Molecule.Cutting.Section15BadPrefixSelection
public import Boltzmann.Molecule.Section15WordComponentBounds

/-!
# The first bad prefix gives an actual molecule with the original window

Source: (5.96)--(5.97) and Proposition 15.1's input selection. Starting
from a genuinely bad finite physical word, construct its least bad prefix
and that prefix's actual complete component. Its clocks are the SAME
original clocks restricted by the literal prefix-index inclusion. Both
doubled upper bounds and the original rank-or-particle alternative hold
on the constructed molecule, not just on an unrelated numerical graph.

This is a closed-layer construction. Neither a nongrid topological
reduction, the original error-domain membership, spectator-root padding,
nor a structural exact-root (3.20) summand identification is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- Construct the original first-bad component and transfer its bounds
through the actual identity-preserving word/component correspondence. -/
theorem section15Word_first_bad_molecule {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
    (eventTime : Fin word.length → ℝ≥0)
    (bounded : ∀ event, eventTime event ≤ (ell : ℝ≥0) * tau.1)
    (chronological : StrictMono eventTime)
    (Lambda Gamma : ℕ) (lambdaPositive : 1 ≤ Lambda) (gammaPositive : 1 ≤ Gamma)
    (bad : ¬ (orderedPhysicalCollisionWordGraph word).Section15ComponentCaps Lambda Gamma) :
    ∃ index : Fin word.length,
      let entries := word.take (index.val + 1)
      let inclusion : Fin entries.length → Fin word.length :=
        Fin.castLE (by rw [List.length_take]; exact min_le_right _ _)
      let times := eventTime ∘ inclusion
      let timeBound := fun event => bounded (inclusion event)
      let timeOrder : StrictMono times := chronological.comp (Fin.strictMono_castLE _)
      let particle := (word.get index).1.1
      let data := section15WordComponentData entries ell ellPositive tau times timeBound timeOrder particle
      let wf := section15WordComponentData_wellFormed entries ell ellPositive tau times timeBound timeOrder particle
      (∀ earlier ≤ index.val,
        (orderedPhysicalCollisionWordGraph (word.take earlier)).Section15ComponentCaps Lambda Gamma) ∧
      data.incidence.particleLineNumber ≤ 2 * Lambda ∧
      data.incidence.recollisionNumber wf.bondOrientation Finset.univ ≤ 2 * (Gamma : ℤ) ∧
      (Lambda < data.incidence.particleLineNumber ∨
        (Gamma : ℤ) < data.incidence.recollisionNumber wf.bondOrientation Finset.univ) := by
  obtain ⟨index, earlier, bounds⟩ := section15Word_first_bad_prefix word Lambda Gamma
    lambdaPositive gammaPositive bad
  refine ⟨index, ?_⟩
  dsimp only
  rw [section15WordComponentData_particle_count, section15WordComponentData_recollision]
  exact ⟨earlier, bounds⟩

end
end Boltzmann.Molecule
