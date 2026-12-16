module

public import Boltzmann.Molecule.Definition73AllEdgeLiteralFactor
public import Boltzmann.Molecule.Definition73RegularContactSupport

/-!
# The simultaneous phase shift used to localize the single original root

A common position/velocity shift leaves every literal C/O residual, radial
contact equation and printed incoming flux unchanged. Original clocks are
kept. Thus the same original profile product and regular-contact input can
be translated between root phases. This is the local algebra required to
localize the existing mixed joint source limit at one retained root in
Section 14, before (14.28)/P6.1. No pointwise source identity is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootPhaseShift
open Classical RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal
noncomputable section

/-- Shift every original edge phase by the same root offset, keeping all
original signed atom clocks. -/
def stateShift {M : RawIncidence} {d : ℕ} (offset : PhasePoint d)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    Definition73AllEdgeRealAssociatedVariables d M :=
  (fun edge => state.1 edge + offset, state.2)

/-- The inverse root shift recovers the SAME complete original state. -/
theorem stateShift_neg {M : RawIncidence} {d : ℕ} (offset : PhasePoint d)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    stateShift (-offset) (stateShift offset state) = state := by
  apply Prod.ext
  · funext edge
    exact add_neg_cancel_right _ _
  · rfl

private theorem normal_shift {d : ℕ} (epsilon time : ℝ)
    (first second offset : PhasePoint d) :
    definition73ContactNormal epsilon (time, (first + offset, second + offset)) =
      definition73ContactNormal epsilon (time, (first, second)) := by
  simp only [definition73ContactNormal, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]

private theorem flux_shift {d : ℕ} (epsilon time : ℝ)
    (first second offset : PhasePoint d) :
    definition73IncomingFlux epsilon (time, (first + offset, second + offset)) =
      definition73IncomingFlux epsilon (time, (first, second)) := by
  simp only [definition73IncomingFlux, normal_shift, HardSphere.collisionCoefficient,
    Prod.snd_add, add_sub_add_right_eq_sub]

private theorem vector_shift {d : ℕ} (kind : AtomKind) (epsilon time : ℝ)
    (first second outFirst outSecond offset : PhasePoint d) :
    definition73PrintedVectorResidual kind epsilon (time, (first + offset, second + offset))
        (outFirst + offset, outSecond + offset) =
      definition73PrintedVectorResidual kind epsilon (time, (first, second)) (outFirst, outSecond) := by
  cases kind <;>
    simp only [definition73PrintedVectorResidual, normal_shift, HardSphere.collisionCoefficient,
      Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]

/-- Every original atom retains its exact two vector residuals and radial
residual under a common root shift, for C and O alike. -/
theorem literalResidual_shift {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (offset : PhasePoint d) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (atom : M.Atom) :
    definition73AllEdgeLiteralPrintedResidual presentations epsilon (stateShift offset state) atom =
      definition73AllEdgeLiteralPrintedResidual presentations epsilon state atom := by
  change (definition73PrintedVectorResidual _ epsilon
      (state.2 atom, ((presentations atom).incomingPhasePair state.1).1 + offset,
        ((presentations atom).incomingPhasePair state.1).2 + offset)
      (((presentations atom).outgoingPhasePair state.1).1 + offset,
        ((presentations atom).outgoingPhasePair state.1).2 + offset), _) = _
  rw [vector_shift]
  congr 1
  simp only [stateShift, incomingPhasePair,
    Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]

/-- The SAME arbitrary local profile product and its printed flux are
unchanged; no all-C, contact or profile regularity assumption is added. -/
theorem profileFluxProduct_shift {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (offset : PhasePoint d) (state : Definition73AllEdgeRealAssociatedVariables d M) :
    definition73AllEdgeProfileFluxProduct presentations epsilon profiles (stateShift offset state) =
      definition73AllEdgeProfileFluxProduct presentations epsilon profiles state := by
  apply Finset.prod_congr rfl
  intro atom _
  rw [literalResidual_shift]
  apply congrArg (profiles atom (definition73AllEdgeLiteralPrintedResidual presentations epsilon state atom) * ·)
  exact flux_shift epsilon (state.2 atom)
    ((presentations atom).incomingPhasePair state.1).1
    ((presentations atom).incomingPhasePair state.1).2 offset

/-- The original strict regular-contact support is preserved in both
 directions, including the original C/O serial output. -/
theorem regularContact_shift {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ)
    (offset : PhasePoint d) (state : Definition73AllEdgeRealAssociatedVariables d M) :
    stateShift offset state ∈ presentation.definition73RegularContactStateSet epsilon ↔
      state ∈ presentation.definition73RegularContactStateSet epsilon := by
  simp only [definition73RegularContactStateSet, Set.mem_ofPred_eq,
    ← definition73PrintedVectorResidual_eq_zero_iff]
  change (_ ∧ _ ∧ definition73PrintedVectorResidual _ epsilon
      (state.2 atom, (presentation.incomingPhasePair state.1).1 + offset,
        (presentation.incomingPhasePair state.1).2 + offset)
      ((presentation.outgoingPhasePair state.1).1 + offset,
        (presentation.outgoingPhasePair state.1).2 + offset) = 0) ↔ _
  rw [vector_shift]
  simp only [stateShift, incomingPhasePair, Prod.fst_add, Prod.snd_add,
    add_sub_add_right_eq_sub]

/-- The common root shift is a homeomorphism on the complete original
 state, so compact continuous tests can be transported without changing clocks. -/
def stateShiftHomeomorph {M : RawIncidence} {d : ℕ} (offset : PhasePoint d) :
    Definition73AllEdgeRealAssociatedVariables d M ≃ₜ
      Definition73AllEdgeRealAssociatedVariables d M where
  toFun := stateShift offset
  invFun := stateShift (-offset)
  left_inv := stateShift_neg offset
  right_inv state := by simpa only [neg_neg] using stateShift_neg (-offset) state
  continuous_toFun :=
    (continuous_pi fun edge => ((continuous_apply edge).comp continuous_fst).add
      continuous_const).prodMk continuous_snd
  continuous_invFun :=
    (continuous_pi fun edge => ((continuous_apply edge).comp continuous_fst).add
      continuous_const).prodMk continuous_snd

end
end Boltzmann.Molecule.Section14RootPhaseShift
