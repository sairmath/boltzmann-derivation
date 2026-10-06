module

public import Boltzmann.Estimates.ActualGammaMultilayerGaussianClock
public import Boltzmann.Estimates.ActualCrossingRhoBudget
public import Boltzmann.Estimates.ActualLayerRecollisionBudget

/-!
# Original Definition7.1 rho in the simultaneous Gaussian and clock bound

Locked arXiv:2408.07818v3, printed90--94, Proposition9.8.
The original exact Definition3.20 clauses supply the actual auxiliary
forests and the per-cluster recollision cap. They are source predicates,
not hypotheses asserting the desired analytic bound. The constructed
layer deletions obey their proved exact sum-of-cluster-ranks budget.
C1741 charges that sum to the SAME labelled molecule's Definition7.1 rho;
C1735 independently charges the DISTINCT original crossing bonds to rho.

Both scalar bases are at least one, so these actual count bounds enlarge
only the explicit losses in the clock estimate. The chosen B is unchanged
from C1736: its original gamma-Gaussian inequality and its whole-original
clock inequality therefore remain simultaneous. All choices precede d,
velocity, L, K and the omitted clock set; V and gamma are fixed beforehand.
Original fixed/empty ends, isolated empty lines and zero atom layers are
retained. No target forest, count law, momentum or raw-rho premise is added.

The crossing Gaussian still uses the exact number of physical layers and
the original parameter recollisionCap. No logarithmic parameter comparison
or claim of the final printed (9.85) is made here.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualRhoGammaGaussianClock

open Classical MeasureTheory
open ActualLayerBoundaryCopyCount
open scoped ENNReal BigOperators

noncomputable section

/-- Original source clauses alone supply the structural inputs to one
common Gaussian/clock prefactor, with both explicit counts bounded by
the original labelled molecule's own Definition7.1 rho. -/
theorem exists_rho_gamma_gaussian_clock_prefactor
    (M : LabeledMolecule) (parameters : MoleculeData.Definition320Parameters)
    (clauseA : ∀ layer : AtomLayer M.data.layers.bounds,
      MoleculeData.ExactDefinition320ClauseAAt parameters M.data M.wellFormed layer)
    (clauseC : M.data.ExactDefinition320ClauseC M.wellFormed)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (V : ℝ) (vNonnegative : 0 ≤ V)
    (gamma : ℝ) (gammaPositive : 0 < gamma) (gammaLeOne : gamma ≤ 1) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (parameters.recollisionCap : ℝ))
    let nLayers := (Fintype.card (AtomLayer M.data.layers.bounds) : ℝ)
    let crossingGaussian := Real.exp ((2 * A) ^ 3 / (1 / (2 * nLayers)) ^ 2)
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ (d : ℕ) (velocity : M.data.incidence.Edge → Velocity d),
        (∀ edge : M.data.incidence.Edge, ‖velocity edge‖ ≤ V) →
        (∀ atom : M.data.incidence.Atom,
          ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
              ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
            ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
              ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
        (∀ atom : M.data.incidence.Atom, M.data.incidence.atomKind atom = .O → ∀ slot : Fin 2,
          velocity ((presentations atom).bottomEdgeAtSlot slot) =
            velocity ((presentations atom).topEdgeAtSlot slot)) →
        (∏ atom : M.data.incidence.Atom,
          (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
            velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
          B * Real.exp (gamma *
            ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2)) ∧
      ∀ (L K : ℝ), 1 ≤ L → 0 ≤ K →
        (M.data.incidence.atomCount : ℝ) ≤ L ^ K → (tau.1 : ℝ)⁻¹ ≤ L →
        ∀ omitted : Finset M.data.incidence.Atom,
          ENNReal.ofReal B *
              volume (ActualProjectedClockDomain.projectedDomain M.data.layers tau omitted) ≤
            ENNReal.ofReal ((1 + 2 * V) ^ M.definition71Rho *
              crossingGaussian ^ M.definition71Rho *
              ((Real.sqrt gamma)⁻¹ * Real.exp (64 * A ^ 3) * c * (tau.1 : ℝ)) ^
                M.data.incidence.atomCount * L ^ ((K + 1) * (omitted.card : ℝ))) := by
  classical
  dsimp only
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let A := c * (1 + 8 * (parameters.recollisionCap : ℝ))
  let nLayers := (Fintype.card (AtomLayer M.data.layers.bounds) : ℝ)
  let crossingGaussian := Real.exp ((2 * A) ^ 3 / (1 / (2 * nLayers)) ^ 2)
  let scale := (Real.sqrt gamma)⁻¹ * Real.exp (64 * A ^ 3) * c * (tau.1 : ℝ)
  have clusterBound (layer : AtomLayer M.data.layers.bounds)
      (cluster : M.data.ExactLayerCluster layer) :
      M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
        (parameters.recollisionCap : ℤ) := ((clauseA layer).2.2 cluster).2
  obtain ⟨removed, _base, _unit, B, deletionBudget, _baseOne, _unitFormula,
      _unitOne, _gammaFormula, bOne, velocities, clocks⟩ :=
    ActualGammaMultilayerGaussianClock.exists_gamma_multilayer_gaussian_clock_prefactor
      M.data M.wellFormed clauseC.1 presentations parameters.recollisionCap clusterBound
        tau V vNonnegative gamma gammaPositive gammaLeOne
  have deletionCount := ActualLayerRecollisionBudget.total_deletion_le_definition71Rho
    M removed deletionBudget
  have crossingCount := ActualCrossingRhoBudget.card_crossLayerBond_le_definition71Rho M
  let R := ∑ layer : AtomLayer M.data.layers.bounds, (removed layer).card
  let q := Fintype.card (CrossLayerBond M.data)
  have cNonnegative : 0 ≤ c := by
    dsimp only [c]
    linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
  have aNonnegative : 0 ≤ A := by
    dsimp only [A]
    exact mul_nonneg cNonnegative (by positivity)
  have cutoffOne : 1 ≤ 1 + 2 * V := by linarith
  have crossingOne : 1 ≤ crossingGaussian :=
    Real.one_le_exp
      (div_nonneg (pow_nonneg (mul_nonneg (by norm_num) aNonnegative) _) (sq_nonneg _))
  have cutoffLoss : (1 + 2 * V) ^ R ≤ (1 + 2 * V) ^ M.definition71Rho :=
    pow_le_pow_right₀ cutoffOne deletionCount
  have crossingLoss : crossingGaussian ^ q ≤ crossingGaussian ^ M.definition71Rho :=
    pow_le_pow_right₀ crossingOne crossingCount
  have scaleNonnegative : 0 ≤ scale := by
    dsimp only [scale]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg gamma))
        (Real.exp_pos _).le) cNonnegative) (NNReal.coe_nonneg tau.1)
  refine ⟨B, bOne, velocities, ?_⟩
  intro L K oneLeL kNonnegative countBound inverseWidth omitted
  have estimate := clocks L K oneLeL kNonnegative countBound inverseWidth omitted
  have constantBound : (1 + 2 * V) ^ R * crossingGaussian ^ q ≤
      (1 + 2 * V) ^ M.definition71Rho * crossingGaussian ^ M.definition71Rho :=
    mul_le_mul cutoffLoss crossingLoss
      (pow_nonneg (zero_le_one.trans crossingOne) _)
      (pow_nonneg (zero_le_one.trans cutoffOne) _)
  calc
    _ ≤ ENNReal.ofReal ((1 + 2 * V) ^ R * crossingGaussian ^ q *
        scale ^ M.data.incidence.atomCount * L ^ ((K + 1) * (omitted.card : ℝ))) := estimate
    _ ≤ ENNReal.ofReal ((1 + 2 * V) ^ M.definition71Rho *
        crossingGaussian ^ M.definition71Rho * scale ^ M.data.incidence.atomCount *
        L ^ ((K + 1) * (omitted.card : ℝ))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right constantBound (pow_nonneg scaleNonnegative _))
        (Real.rpow_nonneg (zero_le_one.trans oneLeL) _))

end

end Boltzmann.Molecule.ActualRhoGammaGaussianClock
