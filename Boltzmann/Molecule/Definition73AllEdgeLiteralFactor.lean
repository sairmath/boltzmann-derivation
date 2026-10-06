module

public import Boltzmann.Molecule.Definition73LiteralRadiusResidualPullback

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

namespace Boltzmann.Molecule

open Classical MeasureTheory
open scoped ENNReal
noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The exact vector and radius-minus-epsilon residual tuple at every
original atom, read directly from the SAME all-edge state. -/
def definition73AllEdgeLiteralPrintedResidual
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    M.Atom → Definition73LocalPhaseTimeOutput d := fun atom =>
  let incoming := (presentations atom).incomingPhasePair state.1
  (definition73PrintedVectorResidual (M.atomKind atom) epsilon
      (state.2 atom, incoming) ((presentations atom).outgoingPhasePair state.1),
    ‖incoming.1.1 - incoming.2.1 + state.2 atom •
      (incoming.1.2 - incoming.2.2)‖ - epsilon)

/-- One original negative-part incoming flux at each actual atom. This
does not replace the printed flux by its on-contact radial value. -/
def definition73AllEdgePrintedFluxProduct
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) : ℝ≥0∞ :=
  ∏ atom : M.Atom, definition73IncomingFlux epsilon
    (state.2 atom, (presentations atom).incomingPhasePair state.1)

/-- These all-edge residuals are measurable jointly in every shared phase
and real atom time, with no contact or fullness hypothesis. -/
theorem measurable_definition73AllEdgeLiteralPrintedResidual
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Measurable (definition73AllEdgeLiteralPrintedResidual (d := d) presentations epsilon) := by
  apply measurable_pi_lambda
  intro atom
  have incoming : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      (presentations atom).incomingPhasePair state.1) :=
    (presentations atom).measurable_incomingPhasePair.comp measurable_fst
  have outgoing : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      (presentations atom).outgoingPhasePair state.1) :=
    (presentations atom).measurable_outgoingPhasePair.comp measurable_fst
  have clock : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M => state.2 atom) :=
    (measurable_pi_apply atom).comp measurable_snd
  exact ((measurable_definition73PrintedVectorResidual (M.atomKind atom) epsilon).comp
    ((clock.prodMk incoming).prodMk outgoing)).prodMk
      (((incoming.fst.fst.sub incoming.snd.fst).add
        (clock.smul (incoming.fst.snd.sub incoming.snd.snd))).norm.sub measurable_const)

/-- The actual finite printed-flux product is measurable on the same
shared state carrier, without any atomwise independence assumption. -/
theorem measurable_definition73AllEdgePrintedFluxProduct
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Measurable (definition73AllEdgePrintedFluxProduct (d := d) presentations epsilon) := by
  unfold definition73AllEdgePrintedFluxProduct
  apply Finset.measurable_prod
  intro atom _
  have flux : Measurable (definition73IncomingFlux (d := d) epsilon) := by
    unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
    fun_prop
  exact flux.comp
    (((measurable_pi_apply atom).comp measurable_snd).prodMk
      ((presentations atom).measurable_incomingPhasePair.comp measurable_fst))

/-- Exact bridge to the EXISTING fixed-bottom literal residual used by
the residual-Dirac approximation. No new residual replaces that map. -/
theorem definition73FixedBottomLiteralPrintedResidual_history_eq
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state).1
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state).2 =
      definition73AllEdgeLiteralPrintedResidual presentations epsilon state := by
  funext atom
  rw [definition73FixedBottomLiteralPrintedResidual_apply,
    MeasurableEquiv.symm_apply_apply]
  rfl

/-- The existing history flux product reads exactly the SAME printed
flux factors, once each, under the actual history chart. -/
theorem definition73FixedBottomPrintedFluxProduct_history_eq
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    definition73FixedBottomPrintedFluxProduct hpath presentations epsilon
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state).1
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state).2 =
      definition73AllEdgePrintedFluxProduct presentations epsilon state := by
  unfold definition73FixedBottomPrintedFluxProduct definition73AllEdgePrintedFluxProduct
  apply Finset.prod_congr rfl
  intro atom _
  rw [MeasurableEquiv.symm_apply_apply]
  rfl

/-- Ordinary local residual profiles multiplied by the printed flux ONCE
at every original atom. This defines a product profile, not an arbitrary
global profile or a singular distribution. -/
def definition73AllEdgeProfileFluxProduct
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d M) : ℝ≥0∞ :=
  ∏ atom : M.Atom,
    profiles atom (definition73AllEdgeLiteralPrintedResidual presentations epsilon state atom) *
      definition73IncomingFlux epsilon (state.2 atom, (presentations atom).incomingPhasePair state.1)

/-- Exact finite-product interpretation: a product residual profile and
the original printed-flux product, with no extra or missing flux factor. -/
theorem definition73AllEdgeProfileFluxProduct_eq
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    definition73AllEdgeProfileFluxProduct presentations epsilon profiles state =
      (∏ atom, profiles atom
        (definition73AllEdgeLiteralPrintedResidual presentations epsilon state atom)) *
        definition73AllEdgePrintedFluxProduct presentations epsilon state := by
  exact Finset.prod_mul_distrib

/-- Measurable local profiles give a measurable actual shared-state
factor product. No atomwise independence or contact premise is needed. -/
theorem measurable_definition73AllEdgeProfileFluxProduct
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom)) :
    Measurable (definition73AllEdgeProfileFluxProduct presentations epsilon profiles) := by
  have residual := measurable_definition73AllEdgeLiteralPrintedResidual (d := d) presentations epsilon
  have profileProduct : Measurable (fun state => ∏ atom,
      profiles atom (definition73AllEdgeLiteralPrintedResidual presentations epsilon state atom)) :=
    Finset.measurable_prod _ (fun atom _ =>
      (measurableProfiles atom).comp ((measurable_pi_apply atom).comp residual))
  have product := profileProduct.mul
    (measurable_definition73AllEdgePrintedFluxProduct (d := d) presentations epsilon)
  unfold definition73AllEdgeProfileFluxProduct
  simp_rw [Finset.prod_mul_distrib]
  exact product

end
end Boltzmann.Molecule
