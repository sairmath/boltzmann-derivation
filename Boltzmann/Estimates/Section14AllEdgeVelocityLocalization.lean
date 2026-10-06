module

public import Boltzmann.Estimates.Section14AllEdgeLocalizedInput
public import Boltzmann.Estimates.Section14AllVelocityLocalization

/-!
# Unrestricted mixed-input localization with actual all-edge spatial support

The constructed velocity-tail pieces now have global spatial balls for
every original edge, centered at its original line's bottom cell. Restrict
the already proved pieces by those balls; the every-phase density equality
keeps the complete norm decomposition and original epsilon coefficient
budget exactly. This supplies the actual support for the Section 14.3
terminal and cut-subcase estimates without adding a support hypothesis.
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
theorem section14_regularized_all_edge_velocity_localization {d L : ℕ}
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
    (query outputBeta : ℝ)
    (layer : ℕ) (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = layer) :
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
          ∀ edge : (B).data.incidence.Edge,
            ‖(state.1 edge).1 - latticePosition (cells ((B).wellFormed.lineEndWellFormed.bottomEndOf
              ((B).data.incidence.lineOfEdge edge)))‖ ≤
              (M.data.incidence.atomCount : ℝ) * (2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * (2 : ℝ) ^ index) +
                (Real.sqrt (d : ℝ) + |(((B).data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)| * (2 : ℝ) ^ index))) ∧
      bolNorm outputBeta (M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom
        schedule original epsilon query
        (fun state => ENNReal.ofReal |(B).data.section14SubleadingInputQ tau f remainder V state|)) ≤
      ∑' index : ℕ, ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ index) ^ 2)) *
        ∑' cells, A index cells * bolNorm outputBeta
          (M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule original epsilon query (q index cells)) := by
  obtain ⟨A, q, coefficient, pieces, bound⟩ := M.section14_regularized_all_velocity_localization
    uniqueRoot connected hasAtom schedule original tau positive gammaPositive gammaSmall nonnegativeR previous
    f remainder measurableF measurableR solutionBound remainderBound V subset query outputBeta
  have localized (index : ℕ) (cells : (B).data.incidence.BottomEnd → (Fin d → ℤ)) :=
    M.section14_localized_input_all_edge_support uniqueRoot connected hasAtom schedule original positive tau
      layer singleLayer (by positivity : 0 ≤ (2 : ℝ) ^ index)
      (Real.sqrt (d : ℝ) + |(((B).data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)| * (2 : ℝ) ^ index)
      (fun edge => latticePosition (cells edge)) (q index cells) (pieces index cells).2.1 (pieces index cells).2.2.2
  choose qLocal measurableLocal dominated support same using localized
  refine ⟨A, qLocal, coefficient, ?_, ?_⟩
  · intro index cells
    exact ⟨(pieces index cells).1, measurableLocal index cells,
      fun state => (dominated index cells state).trans ((pieces index cells).2.2.1 state), support index cells⟩
  · apply bound.trans_eq
    apply tsum_congr
    intro index
    apply congrArg (fun value => ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ index) ^ 2)) * value)
    apply tsum_congr
    intro cells
    apply congrArg (fun value => A index cells * value)
    apply congrArg (bolNorm outputBeta)
    funext phase
    exact (same index cells query phase).symm

end
end Boltzmann.Molecule.LabeledMolecule
