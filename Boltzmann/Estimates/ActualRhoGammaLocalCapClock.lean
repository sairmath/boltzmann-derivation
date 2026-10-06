module

public import Boltzmann.Estimates.ActualMultilayerLocalCapPrefactor
public import Boltzmann.Estimates.ActualMultilayerBoundaryGaussian
public import Boltzmann.Estimates.ActualGaussianVelocityScaling
public import Boltzmann.Estimates.ActualCrossingRhoBudget
public import Boltzmann.Estimates.ActualLayerRecollisionBudget

/-!
# Original rho and gamma with only local component-size clock inputs

Locked arXiv:2408.07818v3, printed90--94, Proposition9.8.
One constructive multilayer feedback witness supplies the original
velocity product and whole projected-clock estimate. Its clock input is
only the explicit local cap Lambda_layer^2*(1+Gamma)+Lambda_layer at each
original layer. No global or entire-layer atom-count bound is introduced.

Apply the proved original boundary Gaussian to the literal sqrt(gamma)
scaled velocities, retaining local energy, O-slot copying and the speed
cutoff. The original incoming product pays one inverse square root per
atom; the Gaussian contains ALL original bottom-end energy. Actual cluster
rank and crossing-bond budgets enlarge their two scalar losses to the
SAME labelled molecule's Definition7.1 rho, using bases at least one.

The final prefactor is inverseSqrt^N times the explicit rho-enlarged
deletion/atom/crossing factors times the chosen feedback prefactor. It is
chosen before dimension, velocities, L, K and omitted clocks, and this
identical prefactor multiplies the original projected volume. No new
partition, clock law, target qualification, momentum or source identity is
assumed. Original empty ends and components remain present.

The crossing factor still records the exact number of physical layers.
Logarithmic scalar comparisons and final printed (9.85) are not claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualRhoGammaLocalCapClock

open Classical MeasureTheory
open ActualLayerBoundaryCopyCount
open scoped ENNReal BigOperators

noncomputable section

/-- The SAME original Gaussian/clock prefactor follows from clauses (1a)
and (1c), with only the actual per-layer LOCAL component cap compared to
L^K and with both explicit counting losses charged to original rho. -/
theorem exists_rho_gamma_local_cap_clock_prefactor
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
        (∀ layer : AtomLayer M.data.layers.bounds,
          ((parameters.clusterCap layer.1 ^ 2 * (1 + parameters.recollisionCap) +
            parameters.clusterCap layer.1 : ℕ) : ℝ) ≤ L ^ K) →
        (tau.1 : ℝ)⁻¹ ≤ L → ∀ omitted : Finset M.data.incidence.Atom,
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
  let atomGaussian := Real.exp (64 * A ^ 3)
  let crossingGaussian := Real.exp ((2 * A) ^ 3 / (1 / (2 * nLayers)) ^ 2)
  let inverseScale := (Real.sqrt gamma)⁻¹
  let q := Fintype.card (CrossLayerBond M.data)
  obtain ⟨removed, B, deletionBudget, bOne, velocityBound, clockBound⟩ :=
    ActualMultilayerLocalCapPrefactor.exists_multilayer_local_cap_prefactor
      M parameters clauseA clauseC presentations tau
  let R := ∑ layer : AtomLayer M.data.layers.bounds, (removed layer).card
  let factor := (1 + 2 * V) ^ M.definition71Rho * atomGaussian ^ M.data.incidence.atomCount *
    crossingGaussian ^ M.definition71Rho
  let gammaFactor := inverseScale ^ M.data.incidence.atomCount * factor
  have deletionCount : R ≤ M.definition71Rho :=
    ActualLayerRecollisionBudget.total_deletion_le_definition71Rho M removed deletionBudget
  have crossingCount : q ≤ M.definition71Rho :=
    ActualCrossingRhoBudget.card_crossLayerBond_le_definition71Rho M
  have cNonnegative : 0 ≤ c := by
    dsimp only [c]
    linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
  have aNonnegative : 0 ≤ A := by
    dsimp only [A]
    exact mul_nonneg cNonnegative (by positivity)
  have cutoffOne : 1 ≤ 1 + 2 * V := by linarith
  have atomOne : 1 ≤ atomGaussian :=
    Real.one_le_exp (mul_nonneg (by norm_num) (pow_nonneg aNonnegative _))
  have crossingOne : 1 ≤ crossingGaussian :=
    Real.one_le_exp
      (div_nonneg (pow_nonneg (mul_nonneg (by norm_num) aNonnegative) _) (sq_nonneg _))
  have inverseOne : 1 ≤ inverseScale :=
    (one_le_inv₀ (Real.sqrt_pos.mpr gammaPositive)).mpr (Real.sqrt_le_one.mpr gammaLeOne)
  have inversePowerNonnegative : 0 ≤ inverseScale ^ M.data.incidence.atomCount :=
    zero_le_one.trans (one_le_pow₀ inverseOne)
  have factorOne : 1 ≤ factor :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ cutoffOne) (one_le_pow₀ atomOne))
      (one_le_pow₀ crossingOne)
  have gammaFactorOne : 1 ≤ gammaFactor :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ inverseOne) factorOne
  have gammaFactorNonnegative : 0 ≤ gammaFactor := zero_le_one.trans gammaFactorOne
  have bNonnegative : 0 ≤ B := zero_le_one.trans bOne
  have cutoffLoss : (1 + 2 * V) ^ R ≤ (1 + 2 * V) ^ M.definition71Rho :=
    pow_le_pow_right₀ cutoffOne deletionCount
  have crossingLoss : crossingGaussian ^ q ≤ crossingGaussian ^ M.definition71Rho :=
    pow_le_pow_right₀ crossingOne crossingCount
  have actualFactorBound :
      (1 + 2 * V) ^ R * atomGaussian ^ M.data.incidence.atomCount * crossingGaussian ^ q ≤
        factor := by
    have losses := mul_le_mul cutoffLoss crossingLoss
      (pow_nonneg (zero_le_one.trans crossingOne) _)
      (pow_nonneg (zero_le_one.trans cutoffOne) _)
    calc
      _ = ((1 + 2 * V) ^ R * crossingGaussian ^ q) *
          atomGaussian ^ M.data.incidence.atomCount := by ring
      _ ≤ ((1 + 2 * V) ^ M.definition71Rho * crossingGaussian ^ M.definition71Rho) *
          atomGaussian ^ M.data.incidence.atomCount :=
        mul_le_mul_of_nonneg_right losses (pow_nonneg (zero_le_one.trans atomOne) _)
      _ = _ := by dsimp only [factor]; ring
  refine ⟨gammaFactor * B, one_le_mul_of_one_le_of_one_le gammaFactorOne bOne, ?_, ?_⟩
  · intro d velocity speedBound localEnergy oCopy
    let scaled : M.data.incidence.Edge → Velocity d := fun edge => Real.sqrt gamma • velocity edge
    obtain ⟨scaledEnergy, scaledOCopy, scaledCutoff, bottomEnergy, productScaling⟩ :=
      ActualGaussianVelocityScaling.sqrt_scaling_preserves_original_inputs_and_product
        M.data.incidence presentations velocity localEnergy oCopy vNonnegative speedBound
          gammaPositive gammaLeOne
    let boundary :=
      ((∑ edge ∈ M.data.incidence.bottomEndEdges.filter (fun edge =>
          ∃ atom : M.data.incidence.Atom, M.data.incidence.EdgeAtAtomOnSide atom .bottom edge),
          ‖scaled edge‖ ^ (4 / 3 : ℝ)) +
        (∑ edge ∈ M.data.incidence.topEndEdges.filter (fun edge =>
          ∃ atom : M.data.incidence.Atom, M.data.incidence.EdgeAtAtomOnSide atom .top edge),
          ‖scaled edge‖ ^ (4 / 3 : ℝ))) +
        2 * ∑ edge : CrossLayerBond M.data, ‖scaled edge.1‖ ^ (4 / 3 : ℝ)
    let energy := gamma * ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2
    have energyReadback : (∑ edge ∈ M.data.incidence.bottomEndEdges, ‖scaled edge‖ ^ 2) =
        energy := bottomEnergy
    have numericHalf : 16 * A ^ 3 / ((1 : ℝ) / 2) ^ 2 = 64 * A ^ 3 := by ring
    have gaussian : Real.exp (A * boundary) ≤
        atomGaussian ^ M.data.incidence.atomCount * crossingGaussian ^ q * Real.exp energy := by
      have estimate := ActualMultilayerBoundaryGaussian.exp_original_boundary_fourThird_le_bottom_gaussian
        M.data M.wellFormed presentations scaled scaledEnergy (A := A) (delta := 1)
          aNonnegative (by norm_num)
      change Real.exp (A * boundary) ≤
        (Real.exp (16 * A ^ 3 / ((1 : ℝ) / 2) ^ 2)) ^ M.data.incidence.atomCount *
          crossingGaussian ^ q *
          Real.exp (1 * ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖scaled edge‖ ^ 2) at estimate
      rw [one_mul, energyReadback] at estimate
      simpa only [numericHalf] using estimate
    have estimate := velocityBound d scaled V vNonnegative scaledCutoff scaledEnergy scaledOCopy
    change (∏ atom : M.data.incidence.Atom,
        (1 + ‖scaled ((presentations atom).bottomEdgeAtSlot 0) -
          scaled ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
      (1 + 2 * V) ^ R * B * Real.exp (A * boundary) at estimate
    have scaledBound : (∏ atom : M.data.incidence.Atom,
        (1 + ‖scaled ((presentations atom).bottomEdgeAtSlot 0) -
          scaled ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤ factor * B * Real.exp energy := by
      calc
        _ ≤ (1 + 2 * V) ^ R * B * Real.exp (A * boundary) := estimate
        _ ≤ (1 + 2 * V) ^ R * B *
            (atomGaussian ^ M.data.incidence.atomCount * crossingGaussian ^ q * Real.exp energy) :=
          mul_le_mul_of_nonneg_left gaussian
            (mul_nonneg (pow_nonneg (zero_le_one.trans cutoffOne) _) bNonnegative)
        _ = ((1 + 2 * V) ^ R * atomGaussian ^ M.data.incidence.atomCount *
            crossingGaussian ^ q) * B * Real.exp energy := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right actualFactorBound bNonnegative) (Real.exp_pos _).le
    calc
      _ ≤ inverseScale ^ M.data.incidence.atomCount * ∏ atom : M.data.incidence.Atom,
          (1 + ‖scaled ((presentations atom).bottomEdgeAtSlot 0) -
            scaled ((presentations atom).bottomEdgeAtSlot 1)‖) := productScaling
      _ ≤ inverseScale ^ M.data.incidence.atomCount * (factor * B * Real.exp energy) :=
        mul_le_mul_of_nonneg_left scaledBound inversePowerNonnegative
      _ = _ := by dsimp only [gammaFactor, energy]; ring
  · intro L K oneLeL kNonnegative localCaps inverseWidth omitted
    have estimate := clockBound L K oneLeL kNonnegative localCaps inverseWidth omitted
    calc
      _ = ENNReal.ofReal gammaFactor *
          (ENNReal.ofReal B *
            volume (ActualProjectedClockDomain.projectedDomain M.data.layers tau omitted)) := by
        rw [ENNReal.ofReal_mul gammaFactorNonnegative, mul_assoc]
      _ ≤ ENNReal.ofReal gammaFactor *
          ENNReal.ofReal ((c * (tau.1 : ℝ)) ^ M.data.incidence.atomCount *
            L ^ ((K + 1) * (omitted.card : ℝ))) := mul_le_mul_right estimate _
      _ = ENNReal.ofReal (gammaFactor *
          ((c * (tau.1 : ℝ)) ^ M.data.incidence.atomCount *
            L ^ ((K + 1) * (omitted.card : ℝ)))) :=
        (ENNReal.ofReal_mul gammaFactorNonnegative).symm
      _ = _ := by
        apply congrArg ENNReal.ofReal
        change gammaFactor * ((c * (tau.1 : ℝ)) ^ M.data.incidence.atomCount *
          L ^ ((K + 1) * (omitted.card : ℝ))) =
          (1 + 2 * V) ^ M.definition71Rho * crossingGaussian ^ M.definition71Rho *
            (inverseScale * atomGaussian * c * (tau.1 : ℝ)) ^ M.data.incidence.atomCount *
              L ^ ((K + 1) * (omitted.card : ℝ))
        dsimp only [gammaFactor, factor]
        simp only [mul_pow]
        ring

end

end Boltzmann.Molecule.ActualRhoGammaLocalCapClock
