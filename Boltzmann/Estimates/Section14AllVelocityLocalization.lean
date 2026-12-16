module

public import Boltzmann.Estimates.Section14CompensatedMixedLocalization
public import Boltzmann.Estimates.Section14CompensatedMixedTails
public import Boltzmann.Estimates.Section14RegularizedLocalizationBound

/-!
# Joint all-velocity and all-bottom localization of the actual mixed input

Choose the actual compensated spatial pieces for each dyadic velocity
scale. Their coefficient budget is the SAME original epsilon gain at
every scale. The proved native velocity-tail bound and shared actual
operator decomposition then give the complete untruncated input norm.
Every original clock, bottom density and recovered edge remains present.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory Kinetic
open scoped ENNReal BigOperators
noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line, HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
    HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
local notation "B" => M.section14RootBoundary uniqueRoot connected hasAtom

/-- The actual mixed input, with no velocity or spatial support premise,
is decomposed into measurable localized Gaussian pieces. The original
input gain is uniform over every dyadic velocity scale. -/
theorem section14_regularized_all_velocity_localization {d L : ℕ}
    (schedule : (B).data.incidence.Definition73AtomLinearization)
    (original : (B).data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon beta R gamma : ℝ} (positive : 0 < epsilon)
    (gammaPositive : 0 < gamma) (gammaSmall : gamma ≤ 1)
    (nonnegativeR : 0 ≤ R) (previous : ℕ) (f remainder : PhasePoint d → ℝ)
    (measurableF : Measurable f) (measurableR : Measurable remainder)
    (solutionBound : bolNormReal beta f ≤ ENNReal.ofReal R)
    (remainderBound : bolNormReal (Boltzmann.layerBeta L beta previous) remainder ≤
      ENNReal.ofReal (epsilon ^ Boltzmann.layerTheta L d previous))
    (V : Finset (B).data.incidence.Edge) (subset : V ⊆ (B).data.incidence.bottomEndEdges)
    (query outputBeta : ℝ) :
    ∃ (A : ℕ → ((B).data.incidence.BottomEnd → (Fin d → ℤ)) → ℝ≥0∞)
      (q : ℕ → ((B).data.incidence.BottomEnd → (Fin d → ℤ)) →
        Definition73AllEdgeRealAssociatedVariables d (B).data.incidence → ℝ≥0∞),
      (∀ index, (∑' cells, A index cells) ≤ ENNReal.ofReal
        (epsilon ^ (Boltzmann.layerTheta L d previous * (V.card : ℝ)) *
          R ^ ((B).data.incidence.bottomEndEdges \ V).card)) ∧
      (∀ index cells, A index cells ≠ ⊤ ∧ Measurable (q index cells) ∧
        (∀ state, q index cells state ≤ ∏ edge : (B).data.incidence.BottomEnd,
          ENNReal.ofReal (Real.exp (-(if edge.1 ∈ V then Boltzmann.layerBeta L beta previous - gamma / 2 else beta - gamma / 2) *
            ‖(state.1 edge.1).2‖ ^ 2))) ∧
        (∀ state, q index cells state ≠ 0 →
          state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧
          (∀ edge, ‖(state.1 edge).2‖ ≤ (2 : ℝ) ^ index) ∧
          ∀ edge : (B).data.incidence.BottomEnd,
            ‖(state.1 edge.1).1 - latticePosition (cells edge)‖ ≤ Real.sqrt (d : ℝ) +
              |(((B).data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)| * (2 : ℝ) ^ index)) ∧
      bolNorm outputBeta (M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom
        schedule original epsilon query
        (fun state => ENNReal.ofReal |(B).data.section14SubleadingInputQ tau f remainder V state|)) ≤
      ∑' index : ℕ, ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ index) ^ 2)) *
        ∑' cells, A index cells * bolNorm outputBeta
          (M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule original epsilon query (q index cells)) := by
  have localized (index : ℕ) := section14_compensated_mixed_input_localization (B).data tau
    positive nonnegativeR previous f remainder solutionBound remainderBound V subset (gamma / 2) ((2 : ℝ) ^ index)
  choose A q coefficient pieces dominates using localized
  refine ⟨A, q, coefficient, pieces, ?_⟩
  apply le_trans (M.section14_regularized_compensated_mixed_tail_bol uniqueRoot connected hasAtom schedule original
    positive gammaPositive gammaSmall query outputBeta tau f remainder measurableF measurableR V subset)
  apply ENNReal.tsum_le_tsum
  intro index
  apply mul_le_mul_right
  exact M.section14_regularized_localization_bound uniqueRoot connected hasAtom schedule original epsilon query outputBeta
    _ (A index) (q index) (fun cells => (pieces index cells).1) (fun cells => (pieces index cells).2.1) (dominates index)

end
end Boltzmann.Molecule.LabeledMolecule
