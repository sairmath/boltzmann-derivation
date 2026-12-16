module

public import Boltzmann.Estimates.ActualForestGaussianProduct
public import Boltzmann.Estimates.ActualForestCommonClockPrefactor

/-!
# One actual forest prefactor for velocities and projected clocks

Locked arXiv:2408.07818v3, printed90--93, Proposition9.8 in the
single-layer forest case, equations(9.84),(9.85),(9.96),(9.97).
The actual alternating partition is chosen ONCE by C1692. Its proved
original boundary and block geometry feed C1693, and its native clock
product bound feeds C1695. No partition, boundary invariant, clock law,
target well-formedness or alignment of prefactors is supplied as input.

The explicit B is the forestGaussianPrefactor of those same pieces.
It is chosen before dimension, velocities, real loss parameters and
omitted clocks, and is at least one. Local energy alone suffices for
the Gaussian; no momentum, velocity cutoff or O-kind premise is added.
The final energy is on ALL original bottom ends, including isolated
empty ends. Projection is the original clock-domain image, not a fixed
omitted-clock fiber. The exact real exponent (K+1)*|omitted| is retained.

The scale C/sqrt(gamma/2) records the factor two in the proved conversion
from both original end sides to bottom energy. C is explicit and universal.
This is the forest, single-layer implication; recollision removal,
multilayer assembly and the full Proposition9.8 remain outside its scope.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualForestCommonPrefactor

open Classical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

/-- A single constructed partition and explicit B work simultaneously
for every dimension and energy-conserving velocity assignment, and for
every original omitted set and real count/width loss parameters. -/
theorem exists_common_gaussian_projected_clock_prefactor
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (forest : data.incidence.NoBondCycle)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (layer : ℕ)
    (singleLayer : ∀ atom : data.incidence.Atom, (data.layers.atomLayer atom).1 = layer)
    {gamma : ℝ} (gammaPositive : 0 < gamma) (gammaLeOne : gamma ≤ 1) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let C := c * Real.exp (2 * c ^ 3)
    let scale := C / Real.sqrt (gamma / 2)
    ∃ pieces : Finset (Bool × Finset data.incidence.Atom),
      pieces.biUnion Prod.snd = Finset.univ ∧
      Set.PairwiseDisjoint (↑pieces : Set (Bool × Finset data.incidence.Atom)) Prod.snd ∧
      ∃ B : ℝ,
        B = ActualForestGaussianProduct.forestGaussianPrefactor data.incidence pieces gamma ∧
        1 ≤ B ∧
        (∀ (d : ℕ) (velocity : data.incidence.Edge → Velocity d),
          (∀ atom : data.incidence.Atom,
            ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
                ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
              ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
                ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
          (∏ atom : data.incidence.Atom,
            (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
              velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
            B * Real.exp (gamma *
              ∑ edge ∈ data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2)) ∧
        ∀ (L K : ℝ), 1 ≤ L → 0 ≤ K →
          (data.incidence.atomCount : ℝ) ≤ L ^ K → (tau.1 : ℝ)⁻¹ ≤ L →
          ∀ omitted : Finset data.incidence.Atom,
            ENNReal.ofReal B *
                volume (ActualProjectedClockDomain.projectedDomain data.layers tau omitted) ≤
              ENNReal.ofReal ((scale * (tau.1 : ℝ)) ^ data.incidence.atomCount *
                L ^ ((K + 1) * (omitted.card : ℝ))) := by
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let C := c * Real.exp (2 * c ^ 3)
  let scale := C / Real.sqrt (gamma / 2)
  have cOne : 1 ≤ c := by
    dsimp only [c]
    linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
  have cNonnegative : 0 ≤ c := zero_le_one.trans cOne
  have expOne : 1 ≤ Real.exp (2 * c ^ 3) :=
    Real.one_le_exp (mul_nonneg (by norm_num) (pow_nonneg cNonnegative _))
  have constantOne : 1 ≤ C := by
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ c * Real.exp (2 * c ^ 3) := mul_le_mul cOne expOne zero_le_one cNonnegative
  have halfPositive : 0 < gamma / 2 := by positivity
  have halfLeOne : gamma / 2 ≤ 1 := by linarith
  have scaleOne : 1 ≤ scale := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr halfPositive)).mpr
    simpa only [one_mul] using (Real.sqrt_le_one.mpr halfLeOne).trans constantOne
  obtain ⟨pieces, cover, disjoint, geometry, clockBound⟩ :=
    ActualForestProjectedClockProduct.exists_partition_projected_clock_product_bound
      data wellFormed forest tau layer singleLayer
  let B := ActualForestGaussianProduct.forestGaussianPrefactor data.incidence pieces gamma
  have clocks := ActualForestCommonClockPrefactor.same_prefactor_projected_volume_le_real_power_loss
    data tau pieces cover disjoint clockBound scale scaleOne
  refine ⟨pieces, cover, disjoint, B, rfl, clocks.1, ?_, ?_⟩
  · intro d velocity localEnergy
    exact (ActualForestGaussianProduct.gaussian_product_on_same_partition (d := d)
      data wellFormed forest pieces cover disjoint
      (fun entry member => (geometry entry member).1)
      (fun entry member => (geometry entry member).2)
      presentations gammaPositive gammaLeOne).2 velocity localEnergy
  · exact clocks.2

end

end Boltzmann.Molecule.ActualForestCommonPrefactor
