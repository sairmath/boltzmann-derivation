module

public import Boltzmann.Molecule.Cutting.ToyCutLayerOutsideFixed
public import Boltzmann.Molecule.Cutting.ToyCutNoTwo
public import Boltzmann.Molecule.Cutting.ToyCutSecondConditions
public import Boltzmann.Molecule.Cutting.ToyCutUniformGoodness

/-!
# Actual inputs for the upper and lower outside algorithms

After the free cut of the closed selected window, a second free cut extracts
the strict upper outside carrier from the saved fixed remainder. The upper
output and the saved lower fixed output inherit the algorithm prerequisites
below from the original molecule, on the literal images of one support.

This supplies input certificates for UP and DOWN. It does not by itself
assert a complete composed execution or the cross-bond count in 11.24.
NoTwo remains the explicit upstream premise from Proposition 10.4.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- Both actual outside inputs are well formed, C-only, NoTwo and uniformly
good; neither has an empty edge. Their directed no-fixed-end conditions are
derived from the original fullness, not postulated about the outputs. -/
theorem toyCutLayerOutside_actual_inputs (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (hfull : data.IsFull)
    (h104 : data.incidence.NoTwoOvSegments)
    (lower upper : AtomLayer data.layers.bounds) (horder : lower.val ≤ upper.val)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (hgood : data.incidence.ToyAllThirtyThreeGood data.layers d epsilon support) :
    let W := data.layers.toySelectedAtoms lower upper
    let H := data.layers.toyUpperAtoms upper data.layers.bounds.top
    (∀ side : Bool,
      let output := data.toyCutSecondOutput hdata W H side
      output.WellFormed ∧ output.IsCMolecule ∧
      output.incidence.NoTwoOvSegments ∧ output.incidence.emptyEndEdges = ∅ ∧
      output.incidence.ToyAllThirtyThreeGood output.layers d epsilon
        (data.toyCutSecondOutputReader hdata W H side d '' support)) ∧
    (data.toyCutSecondOutput hdata W H true).incidence.NoCTopFixedEnd ∧
    (data.toyCutSecondOutput hdata W H false).incidence.NoCBottomFixedEndIn
      Finset.univ Finset.univ := by
  dsimp only
  refine ⟨?_, data.toyCutLayerOutside_free_noCTopFixedEnd hdata hfull lower upper,
    data.toyCutLayerOutside_fixed_noCBottomFixedEndIn hdata hfull lower upper horder⟩
  intro side
  exact ⟨data.toyCutSecondOutput_wellFormed hdata _ _ side,
    data.toyCutSecondOutput_isCMolecule hdata hC _ _ side,
    data.toyCutSecondOutput_noTwoOvSegments hdata hC h104 _ _ side,
    data.toyCutSecondOutput_emptyEndEdges hdata _ _ side,
    data.toyCutSecondOutput_allThirtyThreeGood hdata hC _ _ side d epsilon support hgood⟩

end Boltzmann.Molecule.MoleculeData
