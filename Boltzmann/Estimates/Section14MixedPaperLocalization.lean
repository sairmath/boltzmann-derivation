module

public import Boltzmann.Estimates.Section14RegularizedMixedSuprema
public import Boltzmann.Estimates.Section14LocalizedSpatialLog

/-!
# Point 2's actual paper-scale mixed-input reduction

The same constructed localized pieces reduce the literal cutoff mixed
input to all-phase suprema. The actual layer/time, atom-count and speed
budgets bound the complete spatial factor by a power of |log epsilon|.
The small-epsilon threshold precedes the molecule and selected input set.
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

/-- Point 2 on the actual paper input, with its computed logarithmic
factor and preserved epsilon^(theta |V|) coefficient budget. -/
theorem section14_regularized_mixed_paper_localization {d L : ℕ}
    (schedule : (B).data.incidence.Definition73AtomLinearization)
    (original : (B).data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon beta R T : ℝ} (positive : 0 < epsilon)
    (nonnegativeR : 0 ≤ R) (previous : ℕ) (f remainder : PhasePoint d → ℝ)
    (solutionBound : bolNormReal beta f ≤ ENNReal.ofReal R)
    (remainderBound : bolNormReal (Boltzmann.layerBeta L beta previous) remainder ≤
      ENNReal.ofReal (epsilon ^ Boltzmann.layerTheta L d previous))
    (V : Finset (B).data.incidence.Edge) (subset : V ⊆ (B).data.incidence.bottomEndEdges)
    (positiveLayer : 1 ≤ M.data.layers.bounds.ellLo) (layerInRange : M.data.layers.bounds.ellLo ≤ L)
    (singleLayer : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi)
    (timeBudget : (L : ℝ) * (tau.1 : ℝ) ≤ T)
    (a b : ℕ) {speed : ℝ} (nonnegativeSpeed : 0 ≤ speed)
    (sizeBound : (M.data.incidence.atomCount : ℝ) ≤ |Real.log epsilon| ^ a)
    (speedBound : speed ≤ |Real.log epsilon| ^ b)
    (smallEpsilon : epsilon ≤ Real.exp (-(max 1
      ((12 * T + 2 * Real.sqrt (d : ℝ) + 2 * (d : ℝ) + 5) ^ d)))) :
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
        schedule original epsilon (tau.1 : ℝ) (fun state => if ∀ edge, ‖(state.1 edge).2‖ ≤ speed then
          ENNReal.ofReal |(B).data.section14SubleadingInputQ tau f remainder V state| else 0)) ≤
      ENNReal.ofReal (|Real.log epsilon| ^ (d * (a + b) + 1)) *
        ∑' cells, A cells * ⨆ phase : PhasePoint d,
          M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule original epsilon (tau.1 : ℝ) (q cells) phase := by
  have layers (atom : M.data.incidence.Atom) : (M.data.layers.atomLayer atom).1 = M.data.layers.bounds.ellLo :=
    Nat.le_antisymm ((M.data.layers.atomLayer atom).le_upper.trans_eq singleLayer.symm)
      (M.data.layers.atomLayer atom).lower_le
  obtain ⟨A, q, sum, pieces, bound⟩ := M.section14_regularized_mixed_localized_suprema
    uniqueRoot connected hasAtom schedule original tau positive nonnegativeR previous f remainder
    solutionBound remainderBound V subset nonnegativeSpeed (tau.1 : ℝ) M.data.layers.bounds.ellLo layers
  refine ⟨A, q, sum, pieces, ?_⟩
  have logBound := (Real.log_le_iff_le_exp positive).mpr smallEpsilon
  have scaleBound : max 1 ((12 * T + 2 * Real.sqrt (d : ℝ) + 2 * (d : ℝ) + 5) ^ d) ≤ |Real.log epsilon| :=
    (by linarith : max 1 ((12 * T + 2 * Real.sqrt (d : ℝ) + 2 * (d : ℝ) + 5) ^ d) ≤ -Real.log epsilon).trans
      (neg_le_abs _)
  have count := Estimates.section14_localized_lattice_count_le_scale positiveLayer layerInRange tau timeBudget
    d M.data.incidence.atomCount a b ((le_max_left _ _).trans scaleBound) sizeBound nonnegativeSpeed speedBound
    ((le_max_right _ _).trans scaleBound)
  exact bound.trans (mul_le_mul_left count _)

end
end Boltzmann.Molecule.LabeledMolecule
