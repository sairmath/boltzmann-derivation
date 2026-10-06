module

public import Boltzmann.Molecule.Definition812GeneralCutOutputCarriers
public import Boltzmann.Molecule.ComponentRestrictionTargetBranchPresentation
public import Boltzmann.Molecule.Definition73AllEdgeLiteralFactor

/-!
# Literal factor products from the whole general cut to its outputs

The source state in this module belongs to the ACTUAL whole generalCutData,
not to the original pre-cut molecule. Its genuine ordered four-port
presentations induce exact target presentations through the canonical
component restrictions. No independently supplied branch alignment is used.

Each target atom retains its literal source atom kind, arbitrary signed real
time, incoming/outgoing phases, printed vector residual including the
C-position shear, scalar radius-minus-epsilon residual and printed incoming
flux. Arbitrary atom-indexed nonnegative extended-real profile functions may
therefore be applied pointwise. The exact atom SUM equivalence then proves
that the two output products multiply to the whole-cut product, with every
actual atom and flux occurring exactly once, including empty products.

This is not the pre-cut-to-whole-cut phase prescription. No contact support,
fixed anchor, singular measure, sharp integration domain, initial-link
factor, SAME-Q operator identity, or factorization of an arbitrary global
profile is asserted. Cross-side initial links remain in the whole data.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.GeneralCutOutputFactors

open Classical GeneralCutData GeneralCutComponents GeneralCutOutputCarriers
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
variable (selection : Finset data.incidence.Atom)

/-- The standalone atom decoder is literally the inverse canonical
restriction atom map, with only its membership proof re-expressed. -/
theorem generalCutOutputAtomEquiv_val (side : Bool)
    (atom : (generalCutOutputData data wellFormed selection side).incidence.Atom) :
    (generalCutOutputAtomEquiv data wellFormed selection side atom).val =
      ((generalCutOutputRealization data wellFormed selection side).atomEquiv.symm atom).val := rfl

/-- Restrict the ACTUAL whole-cut all-edge/real-time state through the
literal inverse retained carriers. This is not a reader from pre-cut data. -/
def generalCutOutputState (side : Bool) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutData data wellFormed selection).incidence) :
    Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wellFormed selection side).incidence :=
  (generalCutOutputRealization data wellFormed selection side).pullbackAllEdgeRealAssociatedState state

/-- Every output phase is the phase of its same actual whole-cut edge. -/
theorem generalCutOutputState_phase (side : Bool) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutData data wellFormed selection).incidence)
    (edge : (generalCutOutputData data wellFormed selection side).incidence.Edge) :
    (generalCutOutputState data wellFormed selection side state).1 edge =
      state.1 (generalCutOutputEdgeEquiv data wellFormed selection side edge).val := rfl

/-- Every signed real atom time is read without truncation or shifting. -/
theorem generalCutOutputState_time (side : Bool) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutData data wellFormed selection).incidence)
    (atom : (generalCutOutputData data wellFormed selection side).incidence.Atom) :
    (generalCutOutputState data wellFormed selection side state).2 atom =
      state.2 (generalCutOutputAtomEquiv data wellFormed selection side atom).val := rfl

/-- Literal atom kinds are retained by the actual component realization. -/
theorem generalCutOutput_atomKind (side : Bool)
    (atom : (generalCutOutputData data wellFormed selection side).incidence.Atom) :
    (generalCutOutputData data wellFormed selection side).incidence.atomKind atom =
      (generalCutData data wellFormed selection).incidence.atomKind
        (generalCutOutputAtomEquiv data wellFormed selection side atom).val := by
  rw [generalCutOutputAtomEquiv_val]
  have kind := (generalCutOutputRealization data wellFormed selection side).atomKind_map
    ((generalCutOutputRealization data wellFormed selection side).atomEquiv.symm atom)
  simpa only [Equiv.apply_symm_apply] using kind

/-- Construct target presentations which decode to the same four ordered
whole-cut ports. Simultaneous swaps are resolved by the existing constructor,
not left as an alignment premise on the residual profiles. -/
def generalCutOutputBranchPresentationFamily (side : Bool)
    (original : (generalCutData data wellFormed selection).incidence.Definition73AtomBranchPresentationFamily) :
    (generalCutOutputData data wellFormed selection side).incidence.Definition73AtomBranchPresentationFamily :=
  fun atom => (generalCutOutputRealization data wellFormed selection side).targetAtomBranchPresentation
    (original (generalCutOutputAtomEquiv data wellFormed selection side atom).val)

/-- Both ordered phase pairs commute at EVERY whole-cut state, not merely
on contact and not only up to a permutation of the branches. -/
theorem generalCutOutput_phasePairs (side : Bool) {d : ℕ}
    (original : (generalCutData data wellFormed selection).incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutData data wellFormed selection).incidence)
    (atom : (generalCutOutputData data wellFormed selection side).incidence.Atom) :
    (generalCutOutputBranchPresentationFamily data wellFormed selection side original atom).incomingPhasePair
        (generalCutOutputState data wellFormed selection side state).1 =
      (original (generalCutOutputAtomEquiv data wellFormed selection side atom).val).incomingPhasePair state.1 ∧
    (generalCutOutputBranchPresentationFamily data wellFormed selection side original atom).outgoingPhasePair
        (generalCutOutputState data wellFormed selection side state).1 =
      (original (generalCutOutputAtomEquiv data wellFormed selection side atom).val).outgoingPhasePair state.1 :=
  (generalCutOutputRealization data wellFormed selection side).targetAtomBranchPresentation_phasePairs
    (original (generalCutOutputAtomEquiv data wellFormed selection side atom).val) state

/-- The whole literal printed residual is retained pointwise, including
the atom-kind-dependent vector residual and radius-minus-epsilon scalar. -/
theorem generalCutOutput_literalPrintedResidual (side : Bool) {d : ℕ}
    (original : (generalCutData data wellFormed selection).incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutData data wellFormed selection).incidence)
    (atom : (generalCutOutputData data wellFormed selection side).incidence.Atom) :
    definition73AllEdgeLiteralPrintedResidual
        (generalCutOutputBranchPresentationFamily data wellFormed selection side original) epsilon
        (generalCutOutputState data wellFormed selection side state) atom =
      definition73AllEdgeLiteralPrintedResidual original epsilon state
        (generalCutOutputAtomEquiv data wellFormed selection side atom).val := by
  have phases := generalCutOutput_phasePairs data wellFormed selection side original state atom
  simp only [definition73AllEdgeLiteralPrintedResidual]
  rw [phases.1, phases.2, generalCutOutput_atomKind, generalCutOutputState_time]

/-- The printed negative-part incoming flux is preserved at each actual
atom for arbitrary real diameter and state, with no radial substitution. -/
theorem generalCutOutput_incomingFlux (side : Bool) {d : ℕ}
    (original : (generalCutData data wellFormed selection).incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutData data wellFormed selection).incidence)
    (atom : (generalCutOutputData data wellFormed selection side).incidence.Atom) :
    definition73IncomingFlux epsilon
        ((generalCutOutputState data wellFormed selection side state).2 atom,
          (generalCutOutputBranchPresentationFamily data wellFormed selection side original atom).incomingPhasePair
            (generalCutOutputState data wellFormed selection side state).1) =
      definition73IncomingFlux epsilon
        (state.2 (generalCutOutputAtomEquiv data wellFormed selection side atom).val,
          (original (generalCutOutputAtomEquiv data wellFormed selection side atom).val).incomingPhasePair state.1) := by
  rw [(generalCutOutput_phasePairs data wellFormed selection side original state atom).1,
    generalCutOutputState_time]

/-- Each output's profile and flux product reads precisely its original
whole-cut atom factors. Profiles are arbitrary functions; no factorwise
claim is inferred from an aggregate equality. -/
theorem generalCutOutput_profileFluxProduct (side : Bool) {d : ℕ}
    (original : (generalCutData data wellFormed selection).incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutData data wellFormed selection).incidence) :
    definition73AllEdgeProfileFluxProduct
        (generalCutOutputBranchPresentationFamily data wellFormed selection side original) epsilon
        (fun atom => profiles (generalCutOutputAtomEquiv data wellFormed selection side atom).val)
        (generalCutOutputState data wellFormed selection side state) =
      ∏ atom : (generalCutOutputData data wellFormed selection side).incidence.Atom,
        profiles (generalCutOutputAtomEquiv data wellFormed selection side atom).val
          (definition73AllEdgeLiteralPrintedResidual original epsilon state
            (generalCutOutputAtomEquiv data wellFormed selection side atom).val) *
          definition73IncomingFlux epsilon
            (state.2 (generalCutOutputAtomEquiv data wellFormed selection side atom).val,
              (original (generalCutOutputAtomEquiv data wellFormed selection side atom).val).incomingPhasePair state.1) := by
  unfold definition73AllEdgeProfileFluxProduct
  apply Finset.prod_congr rfl
  intro atom _
  rw [generalCutOutput_literalPrintedResidual, generalCutOutput_incomingFlux]

/-- The two actual output products equal the whole-cut product. Every
literal original atom and printed flux occurs exactly once, by the proved
atom sum equivalence. Empty products and infinite profile values remain. -/
theorem generalCutOutputs_profileFluxProduct_mul {d : ℕ}
    (original : (generalCutData data wellFormed selection).incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutData data wellFormed selection).incidence) :
    definition73AllEdgeProfileFluxProduct
        (generalCutOutputBranchPresentationFamily data wellFormed selection true original) epsilon
        (fun atom => profiles (generalCutOutputAtomEquiv data wellFormed selection true atom).val)
        (generalCutOutputState data wellFormed selection true state) *
      definition73AllEdgeProfileFluxProduct
        (generalCutOutputBranchPresentationFamily data wellFormed selection false original) epsilon
        (fun atom => profiles (generalCutOutputAtomEquiv data wellFormed selection false atom).val)
        (generalCutOutputState data wellFormed selection false state) =
      definition73AllEdgeProfileFluxProduct original epsilon profiles state := by
  rw [generalCutOutput_profileFluxProduct data wellFormed selection true,
    generalCutOutput_profileFluxProduct data wellFormed selection false]
  let factor := fun atom : data.incidence.Atom =>
    profiles atom (definition73AllEdgeLiteralPrintedResidual original epsilon state atom) *
      definition73IncomingFlux epsilon (state.2 atom, (original atom).incomingPhasePair state.1)
  have partition := (generalCutOutputAtomSumEquiv data wellFormed selection).prod_comp factor
  rw [Fintype.prod_sum_type] at partition
  exact partition

end
end Boltzmann.Molecule.MoleculeData.GeneralCutOutputFactors
