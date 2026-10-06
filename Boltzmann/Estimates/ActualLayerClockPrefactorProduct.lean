module

public import Boltzmann.Estimates.ActualLayerProjectedClockProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENNReal.BigOperators

/-!
# Multiplying the same actual layer clock prefactors

Locked paper, printed94, Proposition9.8 Part4. The actual original physical
layer sets partition the original atom identities. Literal native naming
therefore gives the exact sum of native atom counts and the exact sum of
native omitted counts, the latter counting each original omitted atom once.
Empty atom layers contribute zero to both counts and remain in the product.

Use the proved C1725 original projected-volume inequality, not independence
or equality of the original cross-layer constraints. Multiply by the SAME
supplied per-layer B values, apply their native projected-clock estimates,
and combine only the resulting scalar powers. All measure calculations are
in ENNReal, with no finite-mass or L1 premise. Atom-count equalities are
used only in scalar arithmetic, never to rewrite a dependent clock carrier.

The final theorem keeps the family B fixed before all L, K and original
omitted sets. The per-layer clock estimates are explicit inputs, supplied
by C1724 in the constructive assembly; they are not relabeled as a proved
full Proposition9.8 statement here. No source measure or physical operator
factorization is claimed.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLayerClockPrefactorProduct

open Classical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

/-- The exact original omitted labels pulled back to the actual native
layer atoms; no value is chosen for any omitted clock. -/
def nativeOmitted
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (omitted : Finset data.incidence.Atom) :
    Finset (data.layerCutMoleculeData h layer).incidence.Atom :=
  Finset.univ.filter fun atom =>
    ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ omitted

private theorem nativeOmitted_card
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (omitted : Finset data.incidence.Atom) :
    (nativeOmitted data h layer omitted).card = (data.layers.atomsAt layer ∩ omitted).card := by
  classical
  let e := data.layerCutAtomEquivIdentity layer
  symm
  apply Finset.card_bij
    (fun atom member => e ⟨atom, (Finset.mem_inter.mp member).1⟩)
  · intro atom member
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change (e.symm (e ⟨atom, (Finset.mem_inter.mp member).1⟩)).1 ∈ omitted
    rw [Equiv.symm_apply_apply]
    exact (Finset.mem_inter.mp member).2
  · intro first firstMember second secondMember equal
    exact congrArg Subtype.val (e.injective equal)
  · intro atom member
    refine ⟨(e.symm atom).1, Finset.mem_inter.mpr ⟨(e.symm atom).2, ?_⟩,
      e.apply_symm_apply atom⟩
    exact (Finset.mem_filter.mp member).2

private theorem sum_layer_inter_card
    (data : MoleculeData) (original : Finset data.incidence.Atom) :
    (∑ layer : AtomLayer data.layers.bounds, (data.layers.atomsAt layer ∩ original).card) =
      original.card := by
  classical
  let block := fun layer : AtomLayer data.layers.bounds => data.layers.atomsAt layer ∩ original
  have cover : (Finset.univ : Finset (AtomLayer data.layers.bounds)).biUnion block = original := by
    ext atom
    constructor
    · intro member
      obtain ⟨layer, _, inside⟩ := Finset.mem_biUnion.mp member
      exact (Finset.mem_inter.mp inside).2
    · intro member
      exact Finset.mem_biUnion.mpr ⟨data.layers.atomLayer atom, Finset.mem_univ _,
        Finset.mem_inter.mpr ⟨(data.layers.mem_atomsAt _ atom).mpr rfl, member⟩⟩
  have disjoint : Set.PairwiseDisjoint
      (↑(Finset.univ : Finset (AtomLayer data.layers.bounds))) block := by
    intro first _ second _ different
    apply Finset.disjoint_left.mpr
    intro atom firstMember secondMember
    exact different
      (((data.layers.mem_atomsAt first atom).mp (Finset.mem_inter.mp firstMember).1).symm.trans
        ((data.layers.mem_atomsAt second atom).mp (Finset.mem_inter.mp secondMember).1))
  calc
    _ = ((Finset.univ : Finset (AtomLayer data.layers.bounds)).biUnion block).card :=
      (Finset.card_biUnion disjoint).symm
    _ = original.card := congrArg Finset.card cover

/-- Literal native layer counts sum to the original counts, including
all empty physical layers and any original omitted set. -/
theorem sum_native_clock_counts
    (data : MoleculeData) (h : data.WellFormed) (omitted : Finset data.incidence.Atom) :
    (∑ layer : AtomLayer data.layers.bounds,
      (data.layerCutMoleculeData h layer).incidence.atomCount) = data.incidence.atomCount ∧
    (∑ layer : AtomLayer data.layers.bounds, (nativeOmitted data h layer omitted).card) =
      omitted.card := by
  classical
  have outputCount (layer : AtomLayer data.layers.bounds) :
      (data.layerCutMoleculeData h layer).incidence.atomCount =
        (data.layers.atomsAt layer).card := by
    change Fintype.card ↥(data.layers.atomsAt layer) = (data.layers.atomsAt layer).card
    exact Fintype.card_coe _
  constructor
  · calc
      _ = ∑ layer : AtomLayer data.layers.bounds, (data.layers.atomsAt layer).card := by
        apply Finset.sum_congr rfl
        intro layer _
        exact outputCount layer
      _ = (Finset.univ : Finset data.incidence.Atom).card := by
        simpa only [Finset.inter_univ] using sum_layer_inter_card data Finset.univ
      _ = _ := by
        simpa only [RawIncidence.atomFinset] using data.incidence.card_atomFinset
  · calc
      _ = ∑ layer : AtomLayer data.layers.bounds, (data.layers.atomsAt layer ∩ omitted).card := by
        apply Finset.sum_congr rfl
        intro layer _
        exact nativeOmitted_card data h layer omitted
      _ = _ := sum_layer_inter_card data omitted

/-- The same supplied layer prefactors give a whole-original clock bound.
The only analytic inputs here are the individual native clock estimates;
the actual product-volume inequality and all count identities are proved. -/
theorem product_prefactors_mul_projected_volume_le
    (data : MoleculeData) (h : data.WellFormed) (tau : PositiveLayerWidth)
    (c : ℝ) (cOne : 1 ≤ c)
    (B : AtomLayer data.layers.bounds → ℝ) (bOne : ∀ layer, 1 ≤ B layer)
    (layerClockBound : ∀ (layer : AtomLayer data.layers.bounds) (L K : ℝ),
      1 ≤ L → 0 ≤ K → ((data.layers.atomsAt layer).card : ℝ) ≤ L ^ K →
      (tau.1 : ℝ)⁻¹ ≤ L →
      ∀ omitted : Finset (data.layerCutMoleculeData h layer).incidence.Atom,
        ENNReal.ofReal (B layer) * volume (ActualProjectedClockDomain.projectedDomain
          (data.layerCutMoleculeData h layer).layers tau omitted) ≤
          ENNReal.ofReal ((c * (tau.1 : ℝ)) ^ (data.layers.atomsAt layer).card *
            L ^ ((K + 1) * (omitted.card : ℝ)))) :
    1 ≤ ∏ layer : AtomLayer data.layers.bounds, B layer ∧
    ∀ (L K : ℝ), 1 ≤ L → 0 ≤ K →
      (data.incidence.atomCount : ℝ) ≤ L ^ K → (tau.1 : ℝ)⁻¹ ≤ L →
      ∀ omitted : Finset data.incidence.Atom,
        ENNReal.ofReal (∏ layer : AtomLayer data.layers.bounds, B layer) *
          volume (ActualProjectedClockDomain.projectedDomain data.layers tau omitted) ≤
          ENNReal.ofReal ((c * (tau.1 : ℝ)) ^ data.incidence.atomCount *
            L ^ ((K + 1) * (omitted.card : ℝ))) := by
  classical
  have bNonnegative (layer : AtomLayer data.layers.bounds) : 0 ≤ B layer :=
    zero_le_one.trans (bOne layer)
  refine ⟨?_, ?_⟩
  · exact Finset.one_le_prod (fun layer _ => bOne layer)
  · intro L K oneLeL kNonnegative countBound inverseWidth omitted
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
      have original := sum_layer_inter_card data (Finset.univ : Finset data.incidence.Atom)
      calc
        _ = (Finset.univ : Finset data.incidence.Atom).card := by
          simpa only [Finset.inter_univ] using original
        _ = _ := by
          simpa only [RawIncidence.atomFinset] using data.incidence.card_atomFinset
    have omittedSum : (∑ layer : AtomLayer data.layers.bounds, omittedCount layer) =
        omitted.card := (sum_native_clock_counts data h omitted).2
    have perLayer (layer : AtomLayer data.layers.bounds) :
        ENNReal.ofReal (B layer) * mass layer ≤ ENNReal.ofReal (bound layer) := by
      have small : (data.layers.atomsAt layer).card ≤ data.incidence.atomCount := by
        calc
          _ ≤ (Finset.univ : Finset data.incidence.Atom).card :=
            Finset.card_le_card (Finset.subset_univ _)
          _ = _ := by
            simpa only [RawIncidence.atomFinset] using data.incidence.card_atomFinset
      have layerCount : ((data.layers.atomsAt layer).card : ℝ) ≤ L ^ K :=
        (by exact_mod_cast small : ((data.layers.atomsAt layer).card : ℝ) ≤
          (data.incidence.atomCount : ℝ)).trans countBound
      exact layerClockBound layer L K oneLeL kNonnegative layerCount inverseWidth
        (nativeOmitted data h layer omitted)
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
        Finset.prod_le_prod' (fun layer _ => perLayer layer)
      _ = ENNReal.ofReal (∏ layer : AtomLayer data.layers.bounds, bound layer) :=
        (ENNReal.ofReal_prod_of_nonneg (fun layer _ => boundNonnegative layer)).symm
      _ = _ := congrArg ENNReal.ofReal scalar

end

end Boltzmann.Molecule.ActualLayerClockPrefactorProduct
