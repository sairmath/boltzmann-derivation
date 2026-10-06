module

public import Boltzmann.Molecule.Cutting.ToyCutFourComponents
public import Boltzmann.Molecule.Cutting.ToyCutFixedFullComponents
public import Boltzmann.Molecule.Cutting.ToyCutOutputGraph
public import Boltzmann.Molecule.Cutting.ToyCutLayerOutsideInputs

/-!
# The outside Four bound on the same actual upper and lower runs

Remark 11.25(1), printed page 123, counts the elementary outputs outside the
saved window using Proposition 11.12 and the original component numbers.
The upper input has exactly the induced original upper components. Only
full components of the saved lower fixed input can contribute a Four, and
those inject into original full components through the two actual cuts.

Both inequalities below concern the supplied global UP/DOWN runs and their
actual action encodings. The saved free window is not part of this counted
elementary list. The separate original 11.24 cross-bond lower bound is not
used or asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

attribute [local instance] Classical.propDecidable

/-- Actual outside Four outputs are bounded by the original strict-upper
components plus original full components, and hence by the original
strict-upper components plus all original atom components. -/
theorem toyCutLayerOutside_actual_four_bound (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.IsCMolecule) (hfull : data.IsFull)
    (h104 : data.incidence.NoTwoOvSegments)
    (lower upper : AtomLayer data.layers.bounds) (horder : lower.val ≤ upper.val) :
    let W := data.layers.toySelectedAtoms lower upper
    let H := data.layers.toyUpperAtoms upper data.layers.bounds.top
    let high := data.toyCutSecondOutput hdata W H true
    let low := data.toyCutSecondOutput hdata W H false
    let highWF := data.toyCutSecondOutput_wellFormed hdata W H true
    let lowWF := data.toyCutSecondOutput_wellFormed hdata W H false
    let highC := data.toyCutSecondOutput_isCMolecule hdata hC W H true
    let lowC := data.toyCutSecondOutput_isCMolecule hdata hC W H false
    ∀ {upFin : RawIncidence.UpState high.incidence}
      {upSteps : List (RawIncidence.UpState high.incidence × Finset high.incidence.Atom)}
      {upOps : List (RawIncidence.ToyMainAction high.incidence)}
      {downFin : RawIncidence.UpState low.incidence.toyReverse}
      {downSteps : List (RawIncidence.UpState low.incidence.toyReverse × Finset low.incidence.Atom)}
      {downOps : List (RawIncidence.ToyMainAction low.incidence)},
      high.incidence.ToyUpRun high.incidence.initialUpState upSteps upFin →
      List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
        op.refinement = (if entry.2 = ∅ then [] else [entry.2])) upSteps upOps →
      low.incidence.ToyDownRun low.incidence.toyReverse.initialUpState downSteps downFin →
      List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
        op.refinement = (if entry.2 = ∅ then [] else [entry.2])) downSteps downOps →
      let actualHigh := high.incidence.toyCutMainActions highC Finset.univ high highWF
        high.incidence.toyCutInitialStateMap upOps
      let actualLow := low.incidence.toyCutMainActions lowC Finset.univ low lowWF
        low.incidence.toyCutInitialStateMap downOps
      let four := ((actualHigh.outputs ++ actualLow.outputs).filter fun output => decide
        (output.incidence.PieceIsFour Finset.univ Finset.univ)).length
      four ≤ data.incidence.bondComponentNumber H +
        (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
          ∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
            data.incidence.degreeIn Finset.univ a = 4)).card ∧
      four ≤ data.incidence.bondComponentNumber H +
        data.incidence.bondComponentNumber Finset.univ := by
  dsimp only
  intro upFin upSteps upOps downFin downSteps downOps upRun upPaired downRun downPaired
  let W := data.layers.toySelectedAtoms lower upper
  let H := data.layers.toyUpperAtoms upper data.layers.bounds.top
  let high := data.toyCutSecondOutput hdata W H true
  let low := data.toyCutSecondOutput hdata W H false
  have highBound := high.toyCutUp_actual_four_le_components
    (data.toyCutSecondOutput_wellFormed hdata W H true)
    (data.toyCutSecondOutput_isCMolecule hdata hC W H true)
    (data.toyCutSecondOutput_noTwoOvSegments hdata hC h104 W H true)
    (data.toyCutLayerOutside_free_noCTopFixedEnd hdata hfull lower upper) upRun upPaired
  rw [data.toyCutSecondFree_bondComponentNumber hdata W H
    (data.layers.toySelectedAtoms_disjoint_above lower upper)] at highBound
  have lowBound := low.toyCutDown_actual_four_le_full_components
    (data.toyCutSecondOutput_wellFormed hdata W H false)
    (data.toyCutSecondOutput_isCMolecule hdata hC W H false)
    (data.toyCutSecondOutput_noTwoOvSegments hdata hC h104 W H false)
    (data.toyCutLayerOutside_fixed_noCBottomFixedEndIn hdata hfull lower upper horder)
    downRun downPaired
  have lowOriginal := lowBound.trans (data.toyCutSecondFixed_full_components_card_le hdata W H)
  have combined := Nat.add_le_add highBound lowOriginal
  rw [List.filter_append, List.length_append]
  exact ⟨combined, combined.trans (Nat.add_le_add_left (Finset.card_filter_le _ _) _)⟩

end Boltzmann.Molecule.MoleculeData
