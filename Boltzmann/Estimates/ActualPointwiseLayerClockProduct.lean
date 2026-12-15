module

public import Boltzmann.Estimates.ActualLayerClockPrefactorProduct

/-!
# Pointwise composition of the original layer clock estimates

Locked arXiv:2408.07818v3, printed93--94, (9.99)--(9.103).
For fixed real L,K, multiply already proved estimates on the actual
temporal pieces. There is no global atom-count or per-layer atom-count
premise. Such bounds belong only to the earlier local factorial argument.
The SAME B family and literal original omitted labels are used, with
the existing original-domain projection inequality and exact count sums.
No independent clock law, physical measure identity or target whole
estimate is assumed. The native inequalities are an explicit intermediate
premise supplied by the original-clause constructive consumer.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualPointwiseLayerClockProduct

open Classical MeasureTheory ActualLayerClockPrefactorProduct
open scoped ENNReal BigOperators

noncomputable section

/-- The actual whole-clock product argument uses only the already
proved pointwise layer estimates, not any bound on total atomCount. -/
theorem product_prefactors_mul_projected_volume_le_of_pointwise
    (data : MoleculeData) (h : data.WellFormed) (tau : PositiveLayerWidth)
    (c : ℝ) (cOne : 1 ≤ c)
    (B : AtomLayer data.layers.bounds → ℝ) (bOne : ∀ layer, 1 ≤ B layer)
    (L K : ℝ) (oneLeL : 1 ≤ L)
    (layerClockBound : ∀ (layer : AtomLayer data.layers.bounds)
      (omitted : Finset (data.layerCutMoleculeData h layer).incidence.Atom),
      ENNReal.ofReal (B layer) * volume (ActualProjectedClockDomain.projectedDomain
        (data.layerCutMoleculeData h layer).layers tau omitted) ≤
        ENNReal.ofReal ((c * (tau.1 : ℝ)) ^ (data.layers.atomsAt layer).card *
          L ^ ((K + 1) * (omitted.card : ℝ)))) :
    1 ≤ ∏ layer : AtomLayer data.layers.bounds, B layer ∧
      ∀ omitted : Finset data.incidence.Atom,
        ENNReal.ofReal (∏ layer : AtomLayer data.layers.bounds, B layer) *
          volume (ActualProjectedClockDomain.projectedDomain data.layers tau omitted) ≤
          ENNReal.ofReal ((c * (tau.1 : ℝ)) ^ data.incidence.atomCount *
            L ^ ((K + 1) * (omitted.card : ℝ))) := by
  have bNonnegative (layer : AtomLayer data.layers.bounds) : 0 ≤ B layer :=
    zero_le_one.trans (bOne layer)
  refine ⟨Finset.one_le_prod₀ (fun layer _ => bOne layer), ?_⟩
  intro omitted
  let mass := fun layer : AtomLayer data.layers.bounds =>
    volume (ActualProjectedClockDomain.projectedDomain
      (data.layerCutMoleculeData h layer).layers tau (nativeOmitted data h layer omitted))
  let count := fun layer : AtomLayer data.layers.bounds => (data.layers.atomsAt layer).card
  let omittedCount := fun layer : AtomLayer data.layers.bounds =>
    (nativeOmitted data h layer omitted).card
  let bound := fun layer : AtomLayer data.layers.bounds =>
    (c * (tau.1 : ℝ)) ^ count layer * L ^ ((K + 1) * (omittedCount layer : ℝ))
  have scaleNonnegative : 0 ≤ c * (tau.1 : ℝ) :=
    mul_nonneg (zero_le_one.trans cOne) (NNReal.coe_nonneg tau.1)
  have lPositive : 0 < L := zero_lt_one.trans_le oneLeL
  have boundNonnegative (layer : AtomLayer data.layers.bounds) : 0 ≤ bound layer :=
    mul_nonneg (pow_nonneg scaleNonnegative _) (Real.rpow_nonneg lPositive.le _)
  have countSum : (∑ layer : AtomLayer data.layers.bounds, count layer) =
      data.incidence.atomCount := by
    calc
      _ = ∑ layer : AtomLayer data.layers.bounds,
          (data.layerCutMoleculeData h layer).incidence.atomCount := by
        apply Finset.sum_congr rfl
        intro layer _
        change (data.layers.atomsAt layer).card = Fintype.card ↥(data.layers.atomsAt layer)
        exact (Fintype.card_coe _).symm
      _ = _ := (sum_native_clock_counts data h omitted).1
  have omittedSum : (∑ layer : AtomLayer data.layers.bounds, omittedCount layer) =
      omitted.card := (sum_native_clock_counts data h omitted).2
  have perLayer (layer : AtomLayer data.layers.bounds) :
      ENNReal.ofReal (B layer) * mass layer ≤ ENNReal.ofReal (bound layer) :=
    layerClockBound layer (nativeOmitted data h layer omitted)
  have scalar : (∏ layer : AtomLayer data.layers.bounds, bound layer) =
      (c * (tau.1 : ℝ)) ^ data.incidence.atomCount *
        L ^ ((K + 1) * (omitted.card : ℝ)) := by
    change (∏ layer : AtomLayer data.layers.bounds,
      (c * (tau.1 : ℝ)) ^ count layer * L ^ ((K + 1) * (omittedCount layer : ℝ))) = _
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, countSum]
    apply congrArg (fun factor : ℝ => (c * (tau.1 : ℝ)) ^ data.incidence.atomCount * factor)
    calc
      _ = L ^ (∑ layer : AtomLayer data.layers.bounds, (K + 1) * (omittedCount layer : ℝ)) :=
        (Real.rpow_sum_of_pos lPositive
          (fun layer => (K + 1) * (omittedCount layer : ℝ)) Finset.univ).symm
      _ = _ := by
        apply congrArg (fun exponent : ℝ => L ^ exponent)
        rw [← Finset.mul_sum, ← Nat.cast_sum, omittedSum]
  have volumeBound : volume (ActualProjectedClockDomain.projectedDomain data.layers tau omitted) ≤
      ∏ layer : AtomLayer data.layers.bounds, mass layer :=
    ActualLayerProjectedClockProduct.volume_projectedDomain_le_layerCut_product data h tau omitted
  calc
    _ ≤ ENNReal.ofReal (∏ layer : AtomLayer data.layers.bounds, B layer) *
        ∏ layer : AtomLayer data.layers.bounds, mass layer :=
      mul_le_mul_right volumeBound _
    _ = ∏ layer : AtomLayer data.layers.bounds, ENNReal.ofReal (B layer) * mass layer := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun layer _ => bNonnegative layer),
        Finset.prod_mul_distrib]
    _ ≤ ∏ layer : AtomLayer data.layers.bounds, ENNReal.ofReal (bound layer) :=
      Finset.prod_le_prod (fun layer _ => perLayer layer)
    _ = ENNReal.ofReal (∏ layer : AtomLayer data.layers.bounds, bound layer) :=
      (ENNReal.ofReal_prod_of_nonneg (fun layer _ => boundNonnegative layer)).symm
    _ = _ := congrArg ENNReal.ofReal scalar

end

end Boltzmann.Molecule.ActualPointwiseLayerClockProduct
