module

public import Boltzmann.Molecule.Cutting.ToyLayerSource

/-!
# Definition 11.23: upper maximum from the actual source

The maximum is the existing `ToyLayerSelection.choose`, now supplied with a
candidate-existence proof derived from Definition 7.1 and the layer forests.
The source root gap uses the canonical original root-label set. Constants
retain their order and dependence: `C` is at least the number of physical
layers, the lowest physical index is positive, and `C^ellHi * |H| < rho`.
These are explicit sufficient versions of the comparisons on printed p. 122.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

noncomputable section

/-- The first maximum in (11.20) has a candidate, derived from the actual
crossing sum. No selected-count or output-count conclusion is assumed. -/
theorem toy_upper_candidates_nonempty (M : LabeledMolecule)
    (hH0 : initialLinkLabelSet M = ∅)
    (hforests : ∀ layer, (M.data.incidence.inducedBondMultigraph
      M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)).IsForest)
    (hpositive : 1 ≤ M.data.layers.bounds.ellLo) {C : ℝ} (hC : 1 ≤ C)
    (hcount : ((M.data.layers.bounds.ellHi + 1 - M.data.layers.bounds.ellLo : ℕ) : ℝ) ≤ C) :
    (ToyLayerSelection.candidates Finset.univ M.data.layers.toyCrossingCount C
      M.definition71Rho).Nonempty := by
  obtain ⟨maximum, _, _, hmax⟩ := M.toy_crossing_maximum hH0 hforests
  have hpower : C ≤ C ^ maximum.1 := by
    calc
      C = C ^ 1 := (pow_one C).symm
      _ ≤ C ^ maximum.1 := pow_le_pow_right₀ hC
        (hpositive.trans (AtomLayer.lower_le maximum))
  have hcast : (M.definition71Rho : ℝ) ≤
      ((M.data.layers.bounds.ellHi + 1 - M.data.layers.bounds.ellLo : ℕ) : ℝ) *
        M.data.layers.toyCrossingCount maximum := by exact_mod_cast hmax
  refine ⟨maximum, (ToyLayerSelection.mem_candidates _ _ _ _ _).mpr
    ⟨Finset.mem_univ _, hcast.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (hcount.trans hpower) (Nat.cast_nonneg _)

/-- The top crossing count is exactly the cardinality of the original
canonical root labels, by their existing injective labeling map. -/
theorem toy_top_crossing_eq_rootLabels (M : LabeledMolecule) :
    M.data.layers.toyCrossingCount M.data.layers.bounds.top =
      (M.labels.rootLabelSet M.data.layers).card := by
  rw [M.data.layers.toyCrossingCount_top, M.labels.card_rootLabelSet]
  rfl

/-- The source hypothesis `C^ellHi * |H| < rho` rules out the physical top
from the first threshold set. -/
theorem toy_top_below_threshold (M : LabeledMolecule) {C : ℝ}
    (hroot : C ^ M.data.layers.bounds.ellHi *
      (M.labels.rootLabelSet M.data.layers).card < M.definition71Rho) :
    C ^ M.data.layers.bounds.ellHi *
      M.data.layers.toyCrossingCount M.data.layers.bounds.top < M.definition71Rho := by
  rw [M.toy_top_crossing_eq_rootLabels]
  exact hroot

/-- Equations (11.18) and the first maximum of (11.20), with all constants
explicit and the actual source parameter attached. The selected predecessor
is comparable both to every original layer crossing and to Definition 7.1
`rho`. Every layer at or above its actual successor has the strict `C` gap. -/
theorem toy_equation1118_from_source (M : LabeledMolecule)
    (hH0 : initialLinkLabelSet M = ∅)
    (hforests : ∀ layer, (M.data.incidence.inducedBondMultigraph
      M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)).IsForest)
    (hpositive : 1 ≤ M.data.layers.bounds.ellLo) {C : ℝ} (hC : 1 ≤ C)
    (hcount : ((M.data.layers.bounds.ellHi + 1 - M.data.layers.bounds.ellLo : ℕ) : ℝ) ≤ C)
    (hroot : C ^ M.data.layers.bounds.ellHi *
      (M.labels.rootLabelSet M.data.layers).card < M.definition71Rho) :
    let hne := M.toy_upper_candidates_nonempty hH0 hforests hpositive hC hcount
    let previous := ToyLayerSelection.choose Finset.univ M.data.layers.toyCrossingCount
      C M.definition71Rho hne
    let upper := ToyLayerSelection.upperSuccessor M.data.layers C M.definition71Rho hne
      (M.toy_top_below_threshold hroot)
    upper.1 = previous.1 + 1 ∧ M.data.layers.bounds.ellLo < upper.1 ∧
      M.data.layers.toyCrossingCount previous ≤ M.definition71Rho ∧
      (M.definition71Rho : ℝ) ≤ C ^ previous.1 * M.data.layers.toyCrossingCount previous ∧
      (M.definition71Rho : ℝ) ≤ C ^ M.data.layers.bounds.ellHi *
        M.data.layers.toyCrossingCount previous ∧
      (∀ layer, (M.data.layers.toyCrossingCount layer : ℝ) ≤
        C ^ M.data.layers.bounds.ellHi * M.data.layers.toyCrossingCount previous) ∧
      (∀ layer : AtomLayer M.data.layers.bounds, upper.1 ≤ layer.1 →
        C * M.data.layers.toyCrossingCount layer < M.data.layers.toyCrossingCount previous) := by
  dsimp only
  let hne := M.toy_upper_candidates_nonempty hH0 hforests hpositive hC hcount
  let previous := ToyLayerSelection.choose Finset.univ M.data.layers.toyCrossingCount
    C M.definition71Rho hne
  let upper := ToyLayerSelection.upperSuccessor M.data.layers C M.definition71Rho hne
    (M.toy_top_below_threshold hroot)
  have hsuccessor : upper.1 = previous.1 + 1 := rfl
  have hglobal := ToyLayerSelection.rho_le_global_factor_choose Finset.univ
    M.data.layers.toyCrossingCount hC hne
  refine ⟨hsuccessor, ?_, M.toy_crossingCount_le_definition71Rho hH0 hforests previous,
    ToyLayerSelection.choose_threshold _ _ _ _ hne, hglobal, ?_, ?_⟩
  · rw [hsuccessor]
    exact Nat.lt_succ_of_le (AtomLayer.lower_le previous)
  · intro layer
    have hs : (M.data.layers.toyCrossingCount layer : ℝ) ≤ M.definition71Rho := by
      exact_mod_cast M.toy_crossingCount_le_definition71Rho hH0 hforests layer
    exact hs.trans hglobal
  · intro layer hlayer
    apply ToyLayerSelection.above_choose_gap Finset.univ M.data.layers.toyCrossingCount
      hC hne (Finset.mem_univ _)
    change previous.1 < layer.1
    rw [hsuccessor] at hlayer
    omega

end
end Boltzmann.Molecule.LabeledMolecule
