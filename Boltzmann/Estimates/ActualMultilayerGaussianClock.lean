module

public import Boltzmann.Estimates.ActualMultilayerFeedbackPrefactor
public import Boltzmann.Estimates.ActualMultilayerBoundaryGaussian

/-!
# One original multilayer Gaussian and clock prefactor

Locked arXiv:2408.07818v3, printed94, Proposition9.8 Part4. Choose the
actual layer deletions and their common clock prefactor once. The velocity
cutoff V is fixed before this choice; every original velocity assignment
and every omitted clock set are quantified afterwards. Apply the proved
original boundary Gaussian with delta=1, preserving ALL original bottom
ends in its energy, including isolated empty ends.

The resulting SAME Bfinal contains the explicit deletion factor, the
atom-count Gaussian factor and the DISTINCT original crossing-bond factor.
Its clock bound multiplies the already proved whole-original projection
estimate by those constants, folding only the atom-count factor into the
clock scale. No dependent clock carrier is rewritten by a scalar count.

The deletion budget remains the exact sum of original cluster ranks.
There is no assumed comparison with raw rho, no logarithmic replacement
of the crossing count, and no gamma scaling. This is the simultaneous
original Gaussian/clock consumer, not yet the final printed (9.85).
Local energy and literal O slot-copy identities remain explicit, exactly
as in the constructive multilayer input; no momentum premise is added.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMultilayerGaussianClock

open Classical MeasureTheory
open ActualLayerBoundaryCopyCount
open scoped ENNReal BigOperators

noncomputable section

/-- One explicitly constructed prefactor, chosen before all original
velocities and omitted clocks, gives both the bottom Gaussian and the
whole-original clock estimate with the exact deletion/crossing losses. -/
theorem exists_multilayer_gaussian_clock_prefactor
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (auxiliaryForest : ∀ layer : AtomLayer data.layers.bounds,
      data.ExactLayerClusterGraphIsForest wellFormed layer)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (clusterCap : ℕ)
    (rankBound : ∀ layer : AtomLayer data.layers.bounds,
      ∀ cluster : data.ExactLayerCluster layer,
        data.exactLayerClusterRecollisionNumber wellFormed layer cluster ≤ (clusterCap : ℤ))
    (tau : PositiveLayerWidth) (V : ℝ) (vNonnegative : 0 ≤ V) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (clusterCap : ℝ))
    let nLayers := (Fintype.card (AtomLayer data.layers.bounds) : ℝ)
    let atomGaussian := Real.exp (64 * A ^ 3)
    let crossingGaussian := Real.exp ((2 * A) ^ 3 / (1 / (2 * nLayers)) ^ 2)
    let q := Fintype.card (CrossLayerBond data)
    ∃ removed : ∀ layer : AtomLayer data.layers.bounds,
        Finset (data.layerCutMoleculeData wellFormed layer).incidence.Atom,
      ∃ B Bfinal : ℝ,
        let R := ∑ layer : AtomLayer data.layers.bounds, (removed layer).card
        ((∑ layer : AtomLayer data.layers.bounds, ((removed layer).card : ℤ)) ≤
          ∑ layer : AtomLayer data.layers.bounds, ∑ cluster : data.ExactLayerCluster layer,
            data.exactLayerClusterRecollisionNumber wellFormed layer cluster) ∧
        1 ≤ B ∧
        Bfinal = (1 + 2 * V) ^ R * atomGaussian ^ data.incidence.atomCount *
          crossingGaussian ^ q * B ∧
        1 ≤ Bfinal ∧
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
            Bfinal * Real.exp (∑ edge ∈ data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2)) ∧
        ∀ (L K : ℝ), 1 ≤ L → 0 ≤ K →
          (data.incidence.atomCount : ℝ) ≤ L ^ K → (tau.1 : ℝ)⁻¹ ≤ L →
          ∀ omitted : Finset data.incidence.Atom,
            ENNReal.ofReal Bfinal *
                volume (ActualProjectedClockDomain.projectedDomain data.layers tau omitted) ≤
              ENNReal.ofReal ((1 + 2 * V) ^ R * crossingGaussian ^ q *
                (atomGaussian * c * (tau.1 : ℝ)) ^ data.incidence.atomCount *
                L ^ ((K + 1) * (omitted.card : ℝ))) := by
  classical
  dsimp only
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let A := c * (1 + 8 * (clusterCap : ℝ))
  let nLayers := (Fintype.card (AtomLayer data.layers.bounds) : ℝ)
  let atomGaussian := Real.exp (64 * A ^ 3)
  let crossingGaussian := Real.exp ((2 * A) ^ 3 / (1 / (2 * nLayers)) ^ 2)
  let q := Fintype.card (CrossLayerBond data)
  obtain ⟨removed, B, deletionBound, bOne, velocityBound, clockBound⟩ :=
    ActualMultilayerFeedbackPrefactor.exists_multilayer_feedback_prefactor
      data wellFormed auxiliaryForest presentations clusterCap rankBound tau
  let R := ∑ layer : AtomLayer data.layers.bounds, (removed layer).card
  let factor := (1 + 2 * V) ^ R * atomGaussian ^ data.incidence.atomCount *
    crossingGaussian ^ q
  have cNonnegative : 0 ≤ c := by
    dsimp only [c]
    linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
  have aNonnegative : 0 ≤ A := by
    dsimp only [A]
    exact mul_nonneg cNonnegative (by positivity)
  have cutoffOne : 1 ≤ (1 + 2 * V) ^ R :=
    one_le_pow₀ (by linarith)
  have atomOne : 1 ≤ atomGaussian ^ data.incidence.atomCount :=
    one_le_pow₀ (Real.one_le_exp (mul_nonneg (by norm_num) (pow_nonneg aNonnegative _)))
  have crossingOne : 1 ≤ crossingGaussian ^ q :=
    one_le_pow₀ (Real.one_le_exp
      (div_nonneg (pow_nonneg (mul_nonneg (by norm_num) aNonnegative) _) (sq_nonneg _)))
  have factorOne : 1 ≤ factor :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le cutoffOne atomOne) crossingOne
  have factorNonnegative : 0 ≤ factor := zero_le_one.trans factorOne
  have bNonnegative : 0 ≤ B := zero_le_one.trans bOne
  refine ⟨removed, B, factor * B, deletionBound, bOne, rfl,
    one_le_mul_of_one_le_of_one_le factorOne bOne, ?_, ?_⟩
  · intro d velocity speedBound localEnergy oCopy
    let boundary :=
      ((∑ edge ∈ data.incidence.bottomEndEdges.filter (fun edge =>
          ∃ atom : data.incidence.Atom, data.incidence.EdgeAtAtomOnSide atom .bottom edge),
          ‖velocity edge‖ ^ (4 / 3 : ℝ)) +
        (∑ edge ∈ data.incidence.topEndEdges.filter (fun edge =>
          ∃ atom : data.incidence.Atom, data.incidence.EdgeAtAtomOnSide atom .top edge),
          ‖velocity edge‖ ^ (4 / 3 : ℝ))) +
        2 * ∑ edge : CrossLayerBond data, ‖velocity edge.1‖ ^ (4 / 3 : ℝ)
    let energy := ∑ edge ∈ data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2
    have numericHalf : 16 * A ^ 3 / ((1 : ℝ) / 2) ^ 2 = 64 * A ^ 3 := by ring
    have gaussian : Real.exp (A * boundary) ≤
        atomGaussian ^ data.incidence.atomCount * crossingGaussian ^ q * Real.exp energy := by
      have estimate := ActualMultilayerBoundaryGaussian.exp_original_boundary_fourThird_le_bottom_gaussian
        data wellFormed presentations velocity localEnergy (A := A) (delta := 1)
          aNonnegative (by norm_num)
      change Real.exp (A * boundary) ≤
        (Real.exp (16 * A ^ 3 / ((1 : ℝ) / 2) ^ 2)) ^ data.incidence.atomCount *
          crossingGaussian ^ q * Real.exp (1 * energy) at estimate
      simpa only [numericHalf, one_mul] using estimate
    have estimate := velocityBound d velocity V vNonnegative speedBound localEnergy oCopy
    change (∏ atom : data.incidence.Atom,
        (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
          velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
      (1 + 2 * V) ^ R * B * Real.exp (A * boundary) at estimate
    calc
      _ ≤ (1 + 2 * V) ^ R * B * Real.exp (A * boundary) := estimate
      _ ≤ (1 + 2 * V) ^ R * B *
          (atomGaussian ^ data.incidence.atomCount * crossingGaussian ^ q * Real.exp energy) :=
        mul_le_mul_of_nonneg_left gaussian
          (mul_nonneg (zero_le_one.trans cutoffOne) bNonnegative)
      _ = _ := by dsimp only [factor, energy]; ring
  · intro L K oneLeL kNonnegative countBound inverseWidth omitted
    change ENNReal.ofReal (factor * B) *
        volume (ActualProjectedClockDomain.projectedDomain data.layers tau omitted) ≤
      ENNReal.ofReal ((1 + 2 * V) ^ R * crossingGaussian ^ q *
        (atomGaussian * c * (tau.1 : ℝ)) ^ data.incidence.atomCount *
        L ^ ((K + 1) * (omitted.card : ℝ)))
    have estimate := clockBound L K oneLeL kNonnegative countBound inverseWidth omitted
    calc
      _ = ENNReal.ofReal factor *
          (ENNReal.ofReal B *
            volume (ActualProjectedClockDomain.projectedDomain data.layers tau omitted)) := by
        rw [ENNReal.ofReal_mul factorNonnegative, mul_assoc]
      _ ≤ ENNReal.ofReal factor *
          ENNReal.ofReal ((c * (tau.1 : ℝ)) ^ data.incidence.atomCount *
            L ^ ((K + 1) * (omitted.card : ℝ))) := mul_le_mul_right estimate _
      _ = ENNReal.ofReal (factor *
          ((c * (tau.1 : ℝ)) ^ data.incidence.atomCount *
            L ^ ((K + 1) * (omitted.card : ℝ)))) :=
        (ENNReal.ofReal_mul factorNonnegative).symm
      _ = _ := by
        apply congrArg ENNReal.ofReal
        dsimp only [factor]
        simp only [mul_pow]
        ring

end

end Boltzmann.Molecule.ActualMultilayerGaussianClock
