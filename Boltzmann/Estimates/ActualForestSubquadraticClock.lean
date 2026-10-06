module

public import Boltzmann.Estimates.ActualForestSubquadraticProduct
public import Boltzmann.Estimates.ActualForestCommonClockPrefactor

/-!
# One original forest prefactor before Gaussian absorption

Locked arXiv:2408.07818v3, printed92--94, equations(9.96)--(9.97).
Choose the actual alternating forest partition once. Its native clock
estimate and the literal 4/3 velocity estimate use precisely the same
count product. This constructs a common B BEFORE all dimensions, velocities,
omitted clocks and real loss parameters. No supplied partition or analytic
estimate is needed. The original 4/3 end powers are retained for the later
recollision and layer steps, rather than absorbed into an early Gaussian.
All original empty ends are retained. General recollisions and layers remain.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualForestSubquadraticClock

open Classical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

/-- The SAME explicitly constructed prefactor controls original velocity
and projected clock integrals, retaining the literal end exponent 4/3. -/
theorem exists_common_subquadratic_projected_clock_prefactor
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (forest : data.incidence.NoBondCycle)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (layer : ℕ)
    (singleLayer : ∀ atom : data.incidence.Atom, (data.layers.atomLayer atom).1 = layer) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    ∃ pieces : Finset (Bool × Finset data.incidence.Atom),
      pieces.biUnion Prod.snd = Finset.univ ∧
      Set.PairwiseDisjoint (↑pieces : Set (Bool × Finset data.incidence.Atom)) Prod.snd ∧
      ∃ B : ℝ,
        B = (∏ entry ∈ pieces,
          ActualForestGaussianProduct.blockClockFactor data.incidence entry) ^ (5 / 6 : ℝ) *
            c ^ data.incidence.atomCount ∧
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
            B * Real.exp (c *
              ((∑ edge ∈ data.incidence.bottomEndEdges, ‖velocity edge‖ ^ (4 / 3 : ℝ)) +
                ∑ edge ∈ data.incidence.topEndEdges, ‖velocity edge‖ ^ (4 / 3 : ℝ)))) ∧
        ∀ (L K : ℝ), 1 ≤ L → 0 ≤ K →
          (data.incidence.atomCount : ℝ) ≤ L ^ K → (tau.1 : ℝ)⁻¹ ≤ L →
          ∀ omitted : Finset data.incidence.Atom,
            ENNReal.ofReal B *
                volume (ActualProjectedClockDomain.projectedDomain data.layers tau omitted) ≤
              ENNReal.ofReal ((c * (tau.1 : ℝ)) ^ data.incidence.atomCount *
                L ^ ((K + 1) * (omitted.card : ℝ))) := by
  let M := data.incidence
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  have cOne : 1 ≤ c := by
    dsimp only [c]
    linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
  obtain ⟨pieces, cover, disjoint, geometry, clockBound⟩ :=
    ActualForestProjectedClockProduct.exists_partition_projected_clock_product_bound
      data wellFormed forest tau layer singleLayer
  let coefficient := ActualForestGaussianProduct.blockClockFactor M
  let B := ∏ entry ∈ pieces, coefficient entry ^ (5 / 6 : ℝ) * c ^ entry.2.card
  have countsNonnegative (entry : Bool × Finset M.Atom) : 0 ≤ coefficient entry :=
    Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  have atomCard : Fintype.card M.Atom = M.atomCount := by
    simpa only [RawIncidence.atomFinset, Finset.card_univ] using M.card_atomFinset
  have totalAtoms : (∑ entry ∈ pieces, entry.2.card) = M.atomCount := by
    rw [← Finset.card_biUnion disjoint, cover, Finset.card_univ, atomCard]
  have collected : B = (∏ entry ∈ pieces, coefficient entry) ^ (5 / 6 : ℝ) *
      c ^ M.atomCount := by
    dsimp only [B]
    rw [Finset.prod_mul_distrib,
      Real.finsetProd_rpow pieces coefficient (fun entry _ => countsNonnegative entry),
      Finset.prod_pow_eq_pow_sum, totalAtoms]
  have clocks := ActualForestCommonClockPrefactor.same_prefactor_projected_volume_le_real_power_loss
    data tau pieces cover disjoint clockBound c cOne
  refine ⟨pieces, cover, disjoint, B, collected, clocks.1, ?_, clocks.2⟩
  intro d velocity localEnergy
  rw [collected]
  exact ActualForestSubquadraticProduct.subquadratic_product_on_same_partition
    data wellFormed forest pieces cover disjoint
    (fun entry member => (geometry entry member).1)
    (fun entry member => (geometry entry member).2) presentations velocity localEnergy

end

end Boltzmann.Molecule.ActualForestSubquadraticClock
