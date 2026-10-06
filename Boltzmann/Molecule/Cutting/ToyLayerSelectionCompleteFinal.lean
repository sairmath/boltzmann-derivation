module

public import Boltzmann.Molecule.Cutting.ToyLayerSelectionCompleteLower
public import Boltzmann.Molecule.Cutting.ToyLayerSelectionCompleteExceptional

/-!
# Source-attached structural layer selection

The two indices below are the actual successive maxima in (11.20). Their
candidate sets are inhabited from the existing Definition 7.1 parameter,
canonical H0 support, original layer forests, and source clauses B/D.
The source root gap and `K * (C')^ellHi ≤ C` give the exact component bound.
Only the upper-forest assertion needs zero exceptional middle components.
The separate paired-bond conclusion of Proposition 11.24 remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

noncomputable section

/-- The structural conclusions of Proposition 11.24 for the actual source
choices. Every input concerns the original molecule or explicit constants;
no selected count, component bound, or output shape is an input. -/
theorem toy_proposition1124_structure_from_source (M : LabeledMolecule)
    (hH0 : initialLinkLabelSet M = ∅) (hfull : M.data.incidence.IsFull)
    (hB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (hD : ∀ layer, M.data.Definition320ClauseDAt M.wellFormed layer)
    (hforests : ∀ layer, (M.data.incidence.inducedBondMultigraph
      M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)).IsForest)
    (hpositive : 1 ≤ M.data.layers.bounds.ellLo)
    {C C' K : ℝ} (hC : 1 ≤ C) (hC' : 1 ≤ C') (hK : 0 ≤ K)
    (hcount : ((M.data.layers.bounds.ellHi + 1 - M.data.layers.bounds.ellLo : ℕ) : ℝ) ≤ C)
    (hroot : C ^ M.data.layers.bounds.ellHi *
      (M.labels.rootLabelSet M.data.layers).card < M.definition71Rho)
    (hfactor : K * C' ^ M.data.layers.bounds.ellHi ≤ C) :
    let hneUpper := M.toy_upper_candidates_nonempty hH0 hforests hpositive hC hcount
    let previous := ToyLayerSelection.choose Finset.univ M.data.layers.toyCrossingCount
      C M.definition71Rho hneUpper
    let upper := ToyLayerSelection.upperSuccessor M.data.layers C M.definition71Rho hneUpper
      (M.toy_top_below_threshold hroot)
    let hneLower := M.toy_lower_candidates_nonempty_from_source hH0 hB hD previous upper rfl hC'
    let lower := ToyLayerSelection.choose (ToyLayerSelection.belowUpper upper)
      (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper) C'
      (M.data.layers.toyCrossingCount previous) hneLower
    upper.1 = previous.1 + 1 ∧ lower.1 < upper.1 ∧
    C * M.data.layers.toyCrossingCount upper < C' ^ M.data.layers.bounds.ellHi *
      M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower ∧
    M.data.incidence.bondComponentNumber (M.data.layers.toyUpperAtoms lower upper) ≤
      M.data.layers.toyCrossingCount upper ∧
    K * M.data.incidence.bondComponentNumber (M.data.layers.toyUpperAtoms lower upper) <
      M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower ∧
    C' * (M.data.layers.toyExceptionalComponents M.wellFormed.bondOrientation
      (M.data.layers.toyMiddleAtoms lower upper) (M.data.layers.linesCrossingAt previous)).card <
      M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower ∧
    (M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation
      (M.data.layers.atomsAt lower)).IsForest ∧
    (∀ p : M.data.incidence.Port,
      M.data.incidence.portAtom p ∈ M.data.layers.toyUpperAtoms lower upper →
      M.data.incidence.piecePortForm Finset.univ (M.data.layers.toyUpperAtoms lower upper) p ≠
        .nonemptyEnd .fixed) ∧
    (∀ p : M.data.incidence.Port,
      M.data.incidence.portAtom p ∈ M.data.layers.atomsAt lower →
      M.data.incidence.piecePortForm Finset.univ (M.data.layers.atomsAt lower) p ≠
        .nonemptyEnd .fixed) ∧
    (∀ parent ∈ M.data.layers.atomsAt lower,
      ∀ child ∈ M.data.layers.toyUpperAtoms lower upper, ¬ M.data.incidence.Parent parent child) ∧
    M.data.layers.toySelectedAtoms lower upper =
      M.data.layers.toyUpperAtoms lower upper ∪ M.data.layers.atomsAt lower ∧
    Disjoint (M.data.layers.toyUpperAtoms lower upper) (M.data.layers.atomsAt lower) ∧
    (M.data.layers.toyExceptionalComponents M.wellFormed.bondOrientation
        (M.data.layers.toyMiddleAtoms lower upper) (M.data.layers.linesCrossingAt previous) = ∅ →
      (M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation
        (M.data.layers.toyUpperAtoms lower upper)).IsForest) := by
  dsimp only
  let hneUpper := M.toy_upper_candidates_nonempty hH0 hforests hpositive hC hcount
  let previous := ToyLayerSelection.choose Finset.univ M.data.layers.toyCrossingCount
    C M.definition71Rho hneUpper
  let upper := ToyLayerSelection.upperSuccessor M.data.layers C M.definition71Rho hneUpper
    (M.toy_top_below_threshold hroot)
  let hneLower := M.toy_lower_candidates_nonempty_from_source hH0 hB hD previous upper rfl hC'
  let lower := ToyLayerSelection.choose (ToyLayerSelection.belowUpper upper)
    (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper) C'
    (M.data.layers.toyCrossingCount previous) hneLower
  have horder : lower.1 < upper.1 := (ToyLayerSelection.mem_belowUpper _ _).mp
    (ToyLayerSelection.choose_mem_allowed _ _ _ _ hneLower)
  have hseparation := ToyLayerSelection.two_stage_separation M.data.layers hC hC' hneUpper
    (M.toy_top_below_threshold hroot)
    (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper) hneLower
  have hKseparation := ToyLayerSelection.two_stage_separation_factor M.data.layers hC hC' hneUpper
    (M.toy_top_below_threshold hroot)
    (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper) hneLower hfactor
  have hcomponent := M.data.toyUpper_componentNumber_le_crossingCount M.wellFormed hB lower upper
  have hcomponentR : (M.data.incidence.bondComponentNumber
      (M.data.layers.toyUpperAtoms lower upper) : ℝ) ≤ M.data.layers.toyCrossingCount upper := by
    exact_mod_cast hcomponent
  have hcompGap := (mul_le_mul_of_nonneg_left hcomponentR hK).trans_lt hKseparation
  have hrho : (0 : ℝ) < M.definition71Rho :=
    (mul_nonneg (pow_nonneg (le_trans zero_le_one hC) _)
      (Nat.cast_nonneg _)).trans_lt hroot
  have hcross : 0 < M.data.layers.toyCrossingCount previous := by
    by_contra hn
    have hz : M.data.layers.toyCrossingCount previous = 0 := by omega
    have hthreshold := ToyLayerSelection.choose_threshold Finset.univ
      M.data.layers.toyCrossingCount C M.definition71Rho hneUpper
    change (M.definition71Rho : ℝ) ≤ C ^ previous.1 *
      M.data.layers.toyCrossingCount previous at hthreshold
    rw [hz, Nat.cast_zero, mul_zero] at hthreshold
    exact (not_le_of_gt hrho) hthreshold
  have hexceptional := M.data.toy_exceptional_gap_at_chosen_lower M.wellFormed hB
    M.wellFormed.bondOrientation previous upper rfl hcross hC' hneLower
  refine ⟨rfl, horder, hseparation, hcomponent, hcompGap, hexceptional, hforests lower,
    fun p _ => M.data.incidence.toy_initial_piecePortForm_ne_fixed hfull _ p,
    fun p _ => M.data.incidence.toy_initial_piecePortForm_ne_fixed hfull _ p,
    fun _ hp _ hc => M.data.layers.toyLower_not_parent_upper
      M.wellFormed.layerWellFormed.parentLayersMonotone lower upper hp hc,
    M.data.layers.toySelectedAtoms_eq_upper_union_lower lower upper (Nat.le_of_lt horder),
    M.data.layers.toyUpperAtoms_disjoint_lower lower upper, ?_⟩
  intro hzero
  exact M.data.toyUpper_forest_of_no_exceptional M.wellFormed M.wellFormed.bondOrientation
    lower previous upper horder rfl (hforests upper) hzero

end
end Boltzmann.Molecule.LabeledMolecule
