module

public import Boltzmann.Estimates.ActualMultilayerGaussianClock
public import Boltzmann.Estimates.ActualGaussianVelocityScaling

/-!
# Gamma-scaled original multilayer Gaussian and clock prefactor

Locked arXiv:2408.07818v3, printed90 and printed94, Proposition9.8.
Use the SAME original incidence, ordered presentations, cutoff V and
constructed layer deletions as the unit-Gaussian common prefactor.
For 0<gamma<=1, literal multiplication of every original edge velocity
by sqrt(gamma) preserves local energy, O slot-copy identities and the
cutoff. The original incoming product loses one inverse square root per
original atom; ALL original bottom energy scales exactly by gamma.

Bgamma is that inverse-root power times the already chosen Bfinal. It is
chosen before the dimension, velocities, logarithmic parameters and all
omitted clock sets. The whole-original clock inequality is multiplied by
the same nonnegative scalar, and only the per-atom scalar base is combined.
The exact deletion budget, distinct crossing count and crossing factor
are unchanged. No clock carrier, original end, or empty component is
removed. No momentum or supplied source/energy law is added.

The raw-rho and logarithmic bounds remain separate; this does not assert
the final printed (9.85) without those still explicit losses.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualGammaMultilayerGaussianClock

open Classical MeasureTheory
open ActualLayerBoundaryCopyCount
open scoped ENNReal BigOperators

noncomputable section

/-- The exact square-root loss gives one prefactor for the original
gamma-Gaussian velocity estimate and the whole-original clock estimate. -/
theorem exists_gamma_multilayer_gaussian_clock_prefactor
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (auxiliaryForest : ∀ layer : AtomLayer data.layers.bounds,
      data.ExactLayerClusterGraphIsForest wellFormed layer)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (clusterCap : ℕ)
    (rankBound : ∀ layer : AtomLayer data.layers.bounds,
      ∀ cluster : data.ExactLayerCluster layer,
        data.exactLayerClusterRecollisionNumber wellFormed layer cluster ≤ (clusterCap : ℤ))
    (tau : PositiveLayerWidth) (V : ℝ) (vNonnegative : 0 ≤ V)
    (gamma : ℝ) (gammaPositive : 0 < gamma) (gammaLeOne : gamma ≤ 1) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (clusterCap : ℝ))
    let nLayers := (Fintype.card (AtomLayer data.layers.bounds) : ℝ)
    let atomGaussian := Real.exp (64 * A ^ 3)
    let crossingGaussian := Real.exp ((2 * A) ^ 3 / (1 / (2 * nLayers)) ^ 2)
    let q := Fintype.card (CrossLayerBond data)
    ∃ removed : ∀ layer : AtomLayer data.layers.bounds,
        Finset (data.layerCutMoleculeData wellFormed layer).incidence.Atom,
      ∃ B Bfinal Bgamma : ℝ,
        let R := ∑ layer : AtomLayer data.layers.bounds, (removed layer).card
        ((∑ layer : AtomLayer data.layers.bounds, ((removed layer).card : ℤ)) ≤
          ∑ layer : AtomLayer data.layers.bounds, ∑ cluster : data.ExactLayerCluster layer,
            data.exactLayerClusterRecollisionNumber wellFormed layer cluster) ∧
        1 ≤ B ∧
        Bfinal = (1 + 2 * V) ^ R * atomGaussian ^ data.incidence.atomCount *
          crossingGaussian ^ q * B ∧
        1 ≤ Bfinal ∧
        Bgamma = ((Real.sqrt gamma)⁻¹) ^ data.incidence.atomCount * Bfinal ∧
        1 ≤ Bgamma ∧
        (∀ (d : ℕ) (velocity : data.incidence.Edge → Velocity d),
          (∀ edge : data.incidence.Edge, ‖velocity edge‖ ≤ V) →
          (∀ atom : data.incidence.Atom,
            ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
                ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
              ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
                ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
          (∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .O → ∀ slot : Fin 2,
            velocity ((presentations atom).bottomEdgeAtSlot slot) =
              velocity ((presentations atom).topEdgeAtSlot slot)) →
          (∏ atom : data.incidence.Atom,
            (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
              velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
            Bgamma * Real.exp (gamma *
              ∑ edge ∈ data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2)) ∧
        ∀ (L K : ℝ), 1 ≤ L → 0 ≤ K →
          (data.incidence.atomCount : ℝ) ≤ L ^ K → (tau.1 : ℝ)⁻¹ ≤ L →
          ∀ omitted : Finset data.incidence.Atom,
            ENNReal.ofReal Bgamma *
                volume (ActualProjectedClockDomain.projectedDomain data.layers tau omitted) ≤
              ENNReal.ofReal ((1 + 2 * V) ^ R * crossingGaussian ^ q *
                ((Real.sqrt gamma)⁻¹ * atomGaussian * c * (tau.1 : ℝ)) ^
                  data.incidence.atomCount * L ^ ((K + 1) * (omitted.card : ℝ))) := by
  classical
  dsimp only
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let A := c * (1 + 8 * (clusterCap : ℝ))
  let nLayers := (Fintype.card (AtomLayer data.layers.bounds) : ℝ)
  let atomGaussian := Real.exp (64 * A ^ 3)
  let crossingGaussian := Real.exp ((2 * A) ^ 3 / (1 / (2 * nLayers)) ^ 2)
  let q := Fintype.card (CrossLayerBond data)
  let inverseScale := (Real.sqrt gamma)⁻¹
  obtain ⟨removed, B, Bfinal, deletionBound, bOne, bFinalFormula,
      bFinalOne, velocityBound, clockBound⟩ :=
    ActualMultilayerGaussianClock.exists_multilayer_gaussian_clock_prefactor
      data wellFormed auxiliaryForest presentations clusterCap rankBound tau V vNonnegative
  let R := ∑ layer : AtomLayer data.layers.bounds, (removed layer).card
  have inverseOne : 1 ≤ inverseScale :=
    (one_le_inv₀ (Real.sqrt_pos.mpr gammaPositive)).mpr (Real.sqrt_le_one.mpr gammaLeOne)
  have powerOne : 1 ≤ inverseScale ^ data.incidence.atomCount := one_le_pow₀ inverseOne
  have powerNonnegative : 0 ≤ inverseScale ^ data.incidence.atomCount := zero_le_one.trans powerOne
  refine ⟨removed, B, Bfinal, inverseScale ^ data.incidence.atomCount * Bfinal,
    deletionBound, bOne, bFinalFormula, bFinalOne, rfl,
    one_le_mul_of_one_le_of_one_le powerOne bFinalOne, ?_, ?_⟩
  · intro d velocity speedBound localEnergy oCopy
    let scaled : data.incidence.Edge → Velocity d := fun edge => Real.sqrt gamma • velocity edge
    obtain ⟨scaledEnergy, scaledOCopy, scaledCutoff, bottomEnergy, productScaling⟩ :=
      ActualGaussianVelocityScaling.sqrt_scaling_preserves_original_inputs_and_product
        data.incidence presentations velocity localEnergy oCopy vNonnegative speedBound
          gammaPositive gammaLeOne
    have estimate := velocityBound d scaled scaledCutoff scaledEnergy scaledOCopy
    have energyReadback : (∑ edge ∈ data.incidence.bottomEndEdges, ‖scaled edge‖ ^ 2) =
        gamma * ∑ edge ∈ data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2 := bottomEnergy
    change (∏ atom : data.incidence.Atom,
      (1 + ‖scaled ((presentations atom).bottomEdgeAtSlot 0) -
        scaled ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
      Bfinal * Real.exp (∑ edge ∈ data.incidence.bottomEndEdges, ‖scaled edge‖ ^ 2) at estimate
    rw [energyReadback] at estimate
    calc
      _ ≤ inverseScale ^ data.incidence.atomCount * ∏ atom : data.incidence.Atom,
          (1 + ‖scaled ((presentations atom).bottomEdgeAtSlot 0) -
            scaled ((presentations atom).bottomEdgeAtSlot 1)‖) := productScaling
      _ ≤ inverseScale ^ data.incidence.atomCount *
          (Bfinal * Real.exp (gamma *
            ∑ edge ∈ data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left estimate powerNonnegative
      _ = _ := (mul_assoc _ _ _).symm
  · intro L K oneLeL kNonnegative countBound inverseWidth omitted
    change ENNReal.ofReal (inverseScale ^ data.incidence.atomCount * Bfinal) *
        volume (ActualProjectedClockDomain.projectedDomain data.layers tau omitted) ≤
      ENNReal.ofReal ((1 + 2 * V) ^ R * crossingGaussian ^ q *
        (inverseScale * atomGaussian * c * (tau.1 : ℝ)) ^ data.incidence.atomCount *
        L ^ ((K + 1) * (omitted.card : ℝ)))
    have estimate := clockBound L K oneLeL kNonnegative countBound inverseWidth omitted
    calc
      _ = ENNReal.ofReal (inverseScale ^ data.incidence.atomCount) *
          (ENNReal.ofReal Bfinal *
            volume (ActualProjectedClockDomain.projectedDomain data.layers tau omitted)) := by
        rw [ENNReal.ofReal_mul powerNonnegative, mul_assoc]
      _ ≤ ENNReal.ofReal (inverseScale ^ data.incidence.atomCount) *
          ENNReal.ofReal ((1 + 2 * V) ^ R * crossingGaussian ^ q *
            (atomGaussian * c * (tau.1 : ℝ)) ^ data.incidence.atomCount *
            L ^ ((K + 1) * (omitted.card : ℝ))) := mul_le_mul_right estimate _
      _ = ENNReal.ofReal (inverseScale ^ data.incidence.atomCount *
          ((1 + 2 * V) ^ R * crossingGaussian ^ q *
            (atomGaussian * c * (tau.1 : ℝ)) ^ data.incidence.atomCount *
            L ^ ((K + 1) * (omitted.card : ℝ)))) :=
        (ENNReal.ofReal_mul powerNonnegative).symm
      _ = _ := by
        apply congrArg ENNReal.ofReal
        simp only [mul_pow]
        ring

end

end Boltzmann.Molecule.ActualGammaMultilayerGaussianClock
