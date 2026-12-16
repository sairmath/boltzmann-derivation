module

public import Boltzmann.Estimates.Section14MixedInputLocalization
public import Boltzmann.Estimates.Section14RegularizedLocalizationBound

/-!
# Actual regularized mixed-input localization in the Bol norm

The constructed all-bottom pieces are integrated on the existing Point 4
native law at EVERY fixed root. Positivity and Tonelli pass their proved
pointwise domination to the actual normalized densities; the original Bol
supremum and lattice sum give the same summable coefficient bound. These
are the localized subcases to which the Section 9 estimates are applied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration
open scoped ENNReal BigOperators
noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line, HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
    HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
local notation "B" => M.section14RootBoundary uniqueRoot connected hasAtom

/-- The actual mixed input reduces to localized Gaussian pieces on the
same regularized source, with the original total epsilon gain and no
hypothesis about the norm of the output operator or of a subcase. -/
theorem section14_regularized_mixed_localization {d L : ℕ}
    (schedule : (B).data.incidence.Definition73AtomLinearization)
    (original : (B).data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon beta R : ℝ} (positive : 0 < epsilon)
    (nonnegativeR : 0 ≤ R) (previous : ℕ) (f remainder : PhasePoint d → ℝ)
    (solutionBound : bolNormReal beta f ≤ ENNReal.ofReal R)
    (remainderBound : bolNormReal (Boltzmann.layerBeta L beta previous) remainder ≤
      ENNReal.ofReal (epsilon ^ Boltzmann.layerTheta L d previous))
    (V : Finset (B).data.incidence.Edge) (subset : V ⊆ (B).data.incidence.bottomEndEdges)
    (speed query outputBeta : ℝ) :
    ∃ (A : ((B).data.incidence.BottomEnd → (Fin d → ℤ)) → ℝ≥0∞)
      (q : ((B).data.incidence.BottomEnd → (Fin d → ℤ)) →
        Definition73AllEdgeRealAssociatedVariables d (B).data.incidence → ℝ≥0∞),
      (∑' cells, A cells) ≤ ENNReal.ofReal
        (epsilon ^ (Boltzmann.layerTheta L d previous * (V.card : ℝ)) *
          R ^ ((B).data.incidence.bottomEndEdges \ V).card) ∧
      (∀ cells, A cells ≠ ⊤ ∧ Measurable (q cells) ∧
        (∀ state, q cells state ≤ ∏ edge : (B).data.incidence.BottomEnd,
          ENNReal.ofReal (Real.exp (-(if edge.1 ∈ V then Boltzmann.layerBeta L beta previous else beta) *
            ‖(state.1 edge.1).2‖ ^ 2))) ∧
        (∀ state, q cells state ≠ 0 →
          state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧
          (∀ edge, ‖(state.1 edge).2‖ ≤ speed) ∧
          ∀ edge : (B).data.incidence.BottomEnd,
            ‖(state.1 edge.1).1 - latticePosition (cells edge)‖ ≤ Real.sqrt (d : ℝ) +
              |(((B).data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)| * speed)) ∧
      bolNorm outputBeta (M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom
        schedule original epsilon query (fun state => if ∀ edge, ‖(state.1 edge).2‖ ≤ speed then
          ENNReal.ofReal |(B).data.section14SubleadingInputQ tau f remainder V state| else 0)) ≤
      ∑' cells, A cells * bolNorm outputBeta (M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom
        schedule original epsilon query (q cells)) := by
  obtain ⟨A, q, sum, pieces, dominates⟩ := section14_mixed_input_localization (B).data tau
    positive nonnegativeR previous f remainder solutionBound remainderBound V subset speed
  refine ⟨A, q, sum, pieces, ?_⟩
  exact M.section14_regularized_localization_bound uniqueRoot connected hasAtom schedule original
    epsilon query outputBeta _ A q (fun cells => (pieces cells).1) (fun cells => (pieces cells).2.1) dominates

end
end Boltzmann.Molecule.LabeledMolecule
