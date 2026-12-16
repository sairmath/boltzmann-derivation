module

public import Boltzmann.Molecule.ComponentRestrictionTargetBranchPresentation
public import Boltzmann.Molecule.Definition73AllEdgeLiteralFactor
public import Boltzmann.Molecule.Definition812CutOutputContact

/-!
# Literal local factors on the actual cut outputs

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67; Definition 8.3(1), Definition 8.12(2) and
Proposition 8.14, printed pages 68--73. Complete source contexts were read.

Genuine presentations retain the same ordered ports and serial partners.
The vector residual includes the C-position time shear; its scalar companion
is radius minus epsilon. Actual history-chart identities connect these
readers to the EXISTING residual and printed flux. Each original atom
occurs once in the actual free/remainder product and ordered ordinary
integral, with the same Q and outer-dependent fixed parameters.

The cut interpretation remains C-only, not general O-segment surgery.
The ordinary profiles are not singular Delta, and an arbitrary global
profile is not asserted to factor. Unit-mass/profile-scaling and limiting
operator bridges are separate. See docs/CUT_LOCAL_FACTORS_C543.md.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Classical
open scoped ENNReal
noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

/-- Genuine standalone branch coordinates retaining the original ordered
ports through BOTH actual cut relining and native component restriction. -/
def toyCutOutputAtomBranchPresentation (side : Bool)
    {atom : (data.toyCutOutput wellFormed selection side).incidence.Atom}
    (original : data.incidence.Definition73AtomBranchPresentation
      (data.toyCutOutputAtoms wellFormed selection side atom).val) :
    (data.toyCutOutput wellFormed selection side).incidence.Definition73AtomBranchPresentation atom :=
  (data.incidence.toyCutOutputRealization selection
    (data.toyCutLayers wellFormed selection) (data.toyCutLinks wellFormed selection)
    (data.toyCutData_wellFormed wellFormed selection) side).targetAtomBranchPresentation
      (data.incidence.toyCutAtomBranchPresentation selection original)

set_option maxHeartbeats 800000 in
/-- Both ordered phase pairs commute under the actual standalone reader;
no branch alignment is assumed and no aggregate identity is used. -/
theorem toyCutOutputAtomBranchPresentation_phasePairs (side : Bool) {d : ℕ}
    {atom : (data.toyCutOutput wellFormed selection side).incidence.Atom}
    (original : data.incidence.Definition73AtomBranchPresentation
      (data.toyCutOutputAtoms wellFormed selection side atom).val)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (data.toyCutOutputAtomBranchPresentation wellFormed selection side original).incomingPhasePair
        (data.toyCutOutputReader wellFormed selection side d state).1 = original.incomingPhasePair state.1 ∧
      (data.toyCutOutputAtomBranchPresentation wellFormed selection side original).outgoingPhasePair
        (data.toyCutOutputReader wellFormed selection side d state).1 = original.outgoingPhasePair state.1 := by
  let restriction := data.incidence.toyCutOutputRealization selection
    (data.toyCutLayers wellFormed selection) (data.toyCutLinks wellFormed selection)
    (data.toyCutData_wellFormed wellFormed selection) side
  have restricted := restriction.targetAtomBranchPresentation_phasePairs
    (data.incidence.toyCutAtomBranchPresentation selection original)
    (data.incidence.toyCutAssociatedVariables selection d state)
  rw [data.toyCutOutputReader_eq_componentPullback wellFormed selection side state] at restricted
  have copied := data.incidence.toyCutAtomBranchPresentation_phasePairs selection original state
  exact ⟨restricted.1.trans copied.1, restricted.2.trans copied.2⟩

/-- Actual output presentations are constructed atom by atom from the
same source family and exact original atom decoder. -/
def toyCutOutputBranchPresentationFamily (side : Bool)
    (original : data.incidence.Definition73AtomBranchPresentationFamily) :
    (data.toyCutOutput wellFormed selection side).incidence.Definition73AtomBranchPresentationFamily :=
  fun atom => data.toyCutOutputAtomBranchPresentation wellFormed selection side
    (original (data.toyCutOutputAtoms wellFormed selection side atom).val)

/-- The entire printed residual tuple on each actual output is exactly
the corresponding original atom tuple, including radius-minus-epsilon. -/
theorem toyCutOutput_literalPrintedResidual (side : Bool) {d : ℕ}
    (original : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (atom : (data.toyCutOutput wellFormed selection side).incidence.Atom) :
    definition73AllEdgeLiteralPrintedResidual
        (data.toyCutOutputBranchPresentationFamily wellFormed selection side original) epsilon
        (data.toyCutOutputReader wellFormed selection side d state) atom =
      definition73AllEdgeLiteralPrintedResidual original epsilon state
        (data.toyCutOutputAtoms wellFormed selection side atom).val := by
  have phases := data.toyCutOutputAtomBranchPresentation_phasePairs wellFormed selection side
    (original (data.toyCutOutputAtoms wellFormed selection side atom).val) state
  simp only [definition73AllEdgeLiteralPrintedResidual, toyCutOutputBranchPresentationFamily]
  rw [phases.1, phases.2]
  rfl

/-- Each actual output's profile/flux factor equals its same original
atom factor pointwise, at every state and every real diameter. -/
theorem toyCutOutput_profileFluxProduct (side : Bool) {d : ℕ}
    (original : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    definition73AllEdgeProfileFluxProduct
        (data.toyCutOutputBranchPresentationFamily wellFormed selection side original) epsilon
        (fun atom => profiles (data.toyCutOutputAtoms wellFormed selection side atom).val)
        (data.toyCutOutputReader wellFormed selection side d state) =
      ∏ atom : (data.toyCutOutput wellFormed selection side).incidence.Atom,
        profiles (data.toyCutOutputAtoms wellFormed selection side atom).val
          (definition73AllEdgeLiteralPrintedResidual original epsilon state
            (data.toyCutOutputAtoms wellFormed selection side atom).val) *
          definition73IncomingFlux epsilon
            (state.2 (data.toyCutOutputAtoms wellFormed selection side atom).val,
              (original (data.toyCutOutputAtoms wellFormed selection side atom).val).incomingPhasePair state.1) := by
  unfold definition73AllEdgeProfileFluxProduct
  apply Finset.prod_congr rfl
  intro atom _
  rw [data.toyCutOutput_literalPrintedResidual wellFormed selection side]
  have incoming := (data.toyCutOutputAtomBranchPresentation_phasePairs wellFormed selection side
    (original (data.toyCutOutputAtoms wellFormed selection side atom).val) state).1
  simp only [toyCutOutputBranchPresentationFamily]
  rw [incoming]
  rfl

/-- Product of the two ACTUAL output residual-profile/printed-flux
factors equals the original factor product. Each original atom occurs
exactly once by the proved atom SUM equivalence. -/
theorem toyCutOutputs_profileFluxProduct_mul {d : ℕ}
    (original : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    definition73AllEdgeProfileFluxProduct
        (data.toyCutOutputBranchPresentationFamily wellFormed selection true original) epsilon
        (fun atom => profiles (data.toyCutOutputAtoms wellFormed selection true atom).val)
        (data.toyCutOutputReader wellFormed selection true d state) *
      definition73AllEdgeProfileFluxProduct
        (data.toyCutOutputBranchPresentationFamily wellFormed selection false original) epsilon
        (fun atom => profiles (data.toyCutOutputAtoms wellFormed selection false atom).val)
        (data.toyCutOutputReader wellFormed selection false d state) =
      definition73AllEdgeProfileFluxProduct original epsilon profiles state := by
  rw [data.toyCutOutput_profileFluxProduct wellFormed selection true,
    data.toyCutOutput_profileFluxProduct wellFormed selection false]
  let factor := fun atom : data.incidence.Atom =>
    profiles atom (definition73AllEdgeLiteralPrintedResidual original epsilon state atom) *
      definition73IncomingFlux epsilon (state.2 atom, (original atom).incomingPhasePair state.1)
  have partition := (data.toyCutOutputAtomSumEquiv wellFormed selection).prod_comp factor
  rw [Fintype.prod_sum_type] at partition
  exact partition

end
end Boltzmann.Molecule.MoleculeData
