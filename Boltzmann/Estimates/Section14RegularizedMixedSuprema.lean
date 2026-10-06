module

public import Boltzmann.Estimates.Section14RegularizedMixedLocalization

/-!
# Point 2: the actual mixed input reduces to localized suprema

The constructed all-bottom pieces already contain the support needed by
the proved native spatial-displacement theorem. Apply it to each piece
and sum with its original coefficient. The resulting polynomial lattice
count is uniform over all cell assignments; no localized output estimate
or extra spatial-support hypothesis is supplied.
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

/-- The literal cutoff mixed-input norm is reduced to the actual
localized all-phase suprema with the original epsilon gain preserved. -/
theorem section14_regularized_mixed_localized_suprema {d L : ℕ}
    (schedule : (B).data.incidence.Definition73AtomLinearization)
    (original : (B).data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon beta R : ℝ} (positive : 0 < epsilon)
    (nonnegativeR : 0 ≤ R) (previous : ℕ) (f remainder : PhasePoint d → ℝ)
    (solutionBound : bolNormReal beta f ≤ ENNReal.ofReal R)
    (remainderBound : bolNormReal (Boltzmann.layerBeta L beta previous) remainder ≤
      ENNReal.ofReal (epsilon ^ Boltzmann.layerTheta L d previous))
    (V : Finset (B).data.incidence.Edge) (subset : V ⊆ (B).data.incidence.bottomEndEdges)
    {speed : ℝ} (nonnegativeSpeed : 0 ≤ speed) (query : ℝ)
    (layer : ℕ) (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = layer) :
    let radius := (2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * M.data.incidence.atomCount + |query|) * speed +
      (Real.sqrt (d : ℝ) + |(((B).data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)| * speed)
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
      bolNorm 0 (M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom
        schedule original epsilon query (fun state => if ∀ edge, ‖(state.1 edge).2‖ ≤ speed then
          ENNReal.ofReal |(B).data.section14SubleadingInputQ tau f remainder V state| else 0)) ≤
      (((2 * (Int.ceil (radius + ((d : ℝ) + 1))).toNat + 1) ^ d : ℕ) : ℝ≥0∞) *
        ∑' cells, A cells * ⨆ phase : PhasePoint d,
          M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule original epsilon query (q cells) phase := by
  dsimp only
  obtain ⟨A, q, sum, pieces, normBound⟩ := M.section14_regularized_mixed_localization uniqueRoot connected hasAtom
    schedule original tau positive nonnegativeR previous f remainder solutionBound remainderBound V subset speed query 0
  refine ⟨A, q, sum, pieces, ?_⟩
  let spatialRadius := Real.sqrt (d : ℝ) + |(((B).data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)| * speed
  let radius := (2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * M.data.incidence.atomCount + |query|) * speed + spatialRadius
  let count : ℝ≥0∞ := (((2 * (Int.ceil (radius + ((d : ℝ) + 1))).toNat + 1) ^ d : ℕ) : ℝ≥0∞)
  let density := M.section14RegularizedRetainedDensity (d := d) uniqueRoot connected hasAtom schedule original epsilon query
  let bottom := (B).wellFormed.lineEndWellFormed.bottomEndOf (M.section14RootLine uniqueRoot)
  have localBound (cells) : bolNorm 0 (density (q cells)) ≤ count * ⨆ phase, density (q cells) phase := by
    apply M.section14_regularized_localized_bol_zero_le uniqueRoot connected hasAtom schedule original
      positive tau layer singleLayer nonnegativeSpeed query (show 0 ≤ spatialRadius by dsimp only [spatialRadius]; positivity)
      (cells bottom) (q cells) (pieces cells).2.1
    intro state nonzero
    have support := (pieces cells).2.2.2 state nonzero
    exact ⟨support.1, support.2.1, support.2.2 bottom⟩
  calc
    _ ≤ ∑' cells, A cells * bolNorm 0 (density (q cells)) := normBound
    _ ≤ ∑' cells, A cells * (count * ⨆ phase, density (q cells) phase) :=
      ENNReal.tsum_le_tsum (fun cells => mul_le_mul_right (localBound cells) (A cells))
    _ = _ := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr (fun cells => mul_left_comm _ _ _)

end
end Boltzmann.Molecule.LabeledMolecule
