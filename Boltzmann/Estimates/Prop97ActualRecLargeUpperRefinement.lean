module

public import Boltzmann.Estimates.Prop97ActualRecLargeLayerSource
public import Boltzmann.Estimates.Prop1213InitialGainActualSource
public import Boltzmann.Estimates.Prop1213InitialGainActualSourceSourceClauses
public import Boltzmann.Estimates.ActualUnselectedLayerGraph

/-!
# The actual upper-only prefix after the recLarge maximum layer

Choose the actual (12.15) layer once, then refine precisely the ORIGINAL
layers strictly above it once. The distinguished cyclic layer is unrefined;
its zero thin fiber is its entire actual final physical layer. Keep the
literal completed-list factorization and charge surgeries only to the
original upper tail. No full-total recSmall or successful thin split is input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Actual execution metadata on the SAME upper-only prefix. The old cyclic
bottom is kept; forest claims concern only layers strictly above it. -/
structure q97ActualRecLargeUpperThinSource
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (one : AtomLayer M.data.layers.bounds) (L Gamma : ℕ) (K : LayerSelectionConstants)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ) : Prop where
  completed : trace.IsCompletedOriginalLayerRefinement rfl
    ((Finset.univ : Finset (AtomLayer M.data.layers.bounds)).filter
      (fun layer => one.val < layer.val)).toList
  full : N.data.IsFull
  originalBudget : (trace.stepCount : ℤ) ≤
    ∑ layer ∈ (Finset.univ : Finset (AtomLayer M.data.layers.bounds)).filter
      (fun layer => one.val < layer.val),
        M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)
  tailBudget : (trace.stepCount : ℝ) ≤
    (L : ℝ) * (K.cSix⁻¹ *
      (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation one : ℝ))
  labels : ∀ line : M.data.incidence.Line, N.labels (trace.lineEquiv line) = M.labels line
  distinguishedRank : layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation
      (AtomLayer.cast trace.bounds_eq one) =
    layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation one
  empty : (actualGlobalThinRefinement N.data N.wellFormed indices).deleted = ∅
  cap : ∀ atom, (actualGlobalThinRefinement N.data N.wellFormed indices).index atom ≤ Gamma + 1
  partition : ∀ layer : AtomLayer N.data.layers.bounds,
    (Finset.range (Gamma + 2)).biUnion (fun k =>
      (actualGlobalThinRefinement N.data N.wellFormed indices).atomsAtThin ⟨layer, k⟩) =
        N.data.layers.atomsAt layer
  ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
    ((actualGlobalThinRefinement N.data N.wellFormed indices).thinLayer second).Le
      ((actualGlobalThinRefinement N.data N.wellFormed indices).thinLayer first)
  unrefined : ∀ layer : AtomLayer M.data.layers.bounds, layer.val ≤ one.val →
    (∀ atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom,
      indices (AtomLayer.cast trace.bounds_eq layer) atom = 0) ∧
    (actualGlobalThinRefinement N.data N.wellFormed indices).atomsAtThin
        ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩ =
      N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer) ∧
    ∀ k : ℕ, 1 ≤ k →
      (actualGlobalThinRefinement N.data N.wellFormed indices).atomsAtThin
        ⟨AtomLayer.cast trace.bounds_eq layer, k⟩ = ∅
  upperForest : ∀ layer : AtomLayer M.data.layers.bounds, one.val < layer.val → ∀ k : ℕ,
    N.data.incidence.IsForestIn N.wellFormed.bondOrientation
      ((actualGlobalThinRefinement N.data N.wellFormed indices).atomsAtThin
        ⟨AtomLayer.cast trace.bounds_eq layer, k⟩)
  upperPositive : ∀ layer : AtomLayer M.data.layers.bounds, one.val < layer.val →
    ∀ k : ℕ, 1 ≤ k →
      (N.data.incidence.bondComponentNumber
        ((actualGlobalThinRefinement N.data N.wellFormed indices).atomsAtThin
          ⟨AtomLayer.cast trace.bounds_eq layer, k⟩) : ℤ) ≤
        M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)
  zeroClosed : ∀ layer : AtomLayer M.data.layers.bounds,
    N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
      ((actualGlobalThinRefinement N.data N.wellFormed indices).atomsAtThin
        ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩)

private theorem original_layer_rank_real (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    (M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
      (M.data.layers.atomsAt layer) : ℝ) =
      (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation layer : ℝ) := by
  have integer :
      (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation layer : ℤ) =
        M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) := by
    exact Int.toNat_of_nonneg (M.data.incidence.recollisionNumber_nonneg M.wellFormed.bondOrientation _)
  exact_mod_cast integer.symm

/-- SAME original recLarge source, one maximum-layer selection and one
upper-only actual completed refinement. There is no second layer selector,
physical datum, desired component count, or presumed run/gain. -/
theorem q97_actual_recLarge_upper_refinement_source
    (source : InitialGainMolecule) (d L Gamma : ℕ) (K : LayerSelectionConstants)
    (full : source.molecule.data.IsFull)
    (lowest : source.molecule.data.layers.bounds.ellLo = 1)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ L)
    (forests : ∀ layer,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (caps : ∀ layer, ∀ cluster : source.molecule.data.ExactLayerCluster layer,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
        (Gamma : ℤ))
    (fiveThin : 10 * ((L * (Gamma + 2) : ℕ) : ℝ) ≤ K.cFive)
    (hierarchy : (3 * (Gamma : ℝ) + 14) * K.cFive ≤ K.cSix)
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (recLarge : ¬ (layerSelectionTotalRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation : ℝ) ≤
        K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) :
    0 < source.molecule.definition71Rho ∧ 0 < L ∧ 1 ≤ Gamma ∧
    ∃ one : AtomLayer source.molecule.data.layers.bounds,
      K.cSix⁻¹ ^ one.val * (K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) <
        (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation one : ℝ) ∧
      (∀ later : AtomLayer source.molecule.data.layers.bounds, one.val < later.val →
        (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation later : ℝ) ≤
          K.cSix⁻¹ ^ later.val * (K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) ∧
        K.cSix⁻¹ ^ later.val * (K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) <
          K.cSix⁻¹ * (layerSelectionLayerRecollisions source.molecule.data.layers
            source.molecule.wellFormed.bondOrientation one : ℝ)) ∧
      layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation one ≤
        Gamma * ((Finset.univ : Finset (source.molecule.data.ExactLayerCluster one)).filter fun cluster =>
          0 < source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed one cluster).card ∧
      ∃ N : LabeledMolecule, ∃ trace : ODeletionPrefix source.molecule.data N.data,
        ∃ indices : ∀ layer : AtomLayer N.data.layers.bounds,
          (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ,
          q97ActualRecLargeUpperThinSource source.molecule N trace one L Gamma K indices := by
  obtain ⟨rhoPositive, Lpositive, gammaPositive, one, lower, tail, cyclic⟩ :=
    q97_actual_recLarge_layer_source source d L Gamma K lowest highest forests caps
      fiveThin hierarchy gainSmall recLarge
  let M := source.molecule
  let chosen := (Finset.univ : Finset (AtomLayer M.data.layers.bounds)).filter
    (fun layer => one.val < layer.val)
  obtain ⟨N, trace, completed, targetFull, count, labels, indices, empty, cap,
    partition, _disjoint, ordered, unchosen, upperForest, upperPositive, _criterion,
    _bands, _convex, zero, _current, _positiveFibers⟩ :=
    q1213_exists_actual_selected_component_source_of_layer_caps M full Gamma chosen
      (fun layer _ => forests layer) (fun layer _ => caps layer)
  have layerCount : chosen.card ≤ L := by
    have wholeCount : Fintype.card (AtomLayer M.data.layers.bounds) ≤ L := by
      have lowestM : M.data.layers.bounds.ellLo = 1 := lowest
      have highestM : M.data.layers.bounds.ellHi ≤ L := highest
      rw [LayerBounds.card_atomLayer, lowestM]
      have nonempty := M.data.layers.bounds.nonempty
      omega
    have chosenCount : chosen.card ≤ Fintype.card (AtomLayer M.data.layers.bounds) := by
      simpa only [Finset.card_univ] using
        (Finset.card_le_card (Finset.subset_univ chosen))
    exact chosenCount.trans wholeCount
  have stepReal : (trace.stepCount : ℝ) ≤
      ∑ layer ∈ chosen, (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation layer : ℝ) := by
    have realCount : (trace.stepCount : ℝ) ≤
        ((∑ layer ∈ chosen, M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
          (M.data.layers.atomsAt layer) : ℤ) : ℝ) := by exact_mod_cast count
    simpa only [Int.cast_sum, original_layer_rank_real] using realCount
  have tailBudget : (trace.stepCount : ℝ) ≤
      (L : ℝ) * (K.cSix⁻¹ *
        (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation one : ℝ)) := by
    have tailNonnegative : 0 ≤ K.cSix⁻¹ *
        (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation one : ℝ) :=
      mul_nonneg (inv_nonneg.mpr (zero_le_one.trans K.one_le_cSix)) (Nat.cast_nonneg _)
    calc
      _ ≤ ∑ _layer ∈ chosen, K.cSix⁻¹ *
          (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation one : ℝ) :=
        stepReal.trans (Finset.sum_le_sum (fun layer member =>
          ((tail layer (Finset.mem_filter.mp member).2).1).trans
            ((tail layer (Finset.mem_filter.mp member).2).2).le))
      _ = (chosen.card : ℝ) * (K.cSix⁻¹ *
          (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation one : ℝ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr layerCount) tailNonnegative
  refine ⟨rhoPositive, Lpositive, gammaPositive, one, lower, tail, cyclic,
    N, trace, indices, completed, targetFull, count, tailBudget, labels,
    q1213_actual_prefix_layer_recollisions_eq M N trace one (forests one),
    empty, cap, partition, ordered, ?_, ?_, ?_, ?_⟩
  · intro layer before
    apply unchosen layer
    intro present
    exact (not_lt_of_ge before) (Finset.mem_filter.mp present).2
  · intro layer after k
    exact upperForest layer (Finset.mem_filter.mpr ⟨Finset.mem_univ _, after⟩) k
  · intro layer after k positive
    exact upperPositive layer (Finset.mem_filter.mpr ⟨Finset.mem_univ _, after⟩) k positive
  · intro layer
    exact (zero layer).1

end
end Boltzmann.HardSphere
