module

public import Boltzmann.Molecule.Cutting.ToyLayerProposition
public import Boltzmann.Molecule.Cutting.ToyLayerTemporalComponents

/-!
# Source layer selection with complete temporal component bounds

The component count now includes every original line occurring in the
upper temporal interval, including induced empty-line components. The
existing actual two-stage choices and the same C, C', K inequalities are
reused. No atom-incidence or counting hypothesis is needed for this new
component bound.

The combined Proposition 11.24 package retains the existing additional
upper-atom incidence hypothesis for its literal paired-bond conclusion.
This file does not derive that hypothesis, NoTwoOvSegments, or the full
Proposition 10.4 from exact F membership. The component bound itself is
independent of those missing source bridges.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

noncomputable section

/-- The complete temporal upper component count satisfies the original
root bound and the same K separation at the actual successive source
choices. Empty occurrences are included, and no upper-incidence, zero-
exception, or desired count assumption is used for these conclusions. -/
theorem toy_proposition1124_temporal_component_bounds_of_exactF
    (M : LabeledMolecule) {parameters : MoleculeData.Definition320Parameters}
    (hF : MoleculeData.ExactIsFRepresentative parameters M)
    (hH0 : initialLinkLabelSet M = ∅)
    (hforests : ∀ layer, (M.data.incidence.inducedBondMultigraph
      M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)).IsForest)
    {C C' K : ℝ} (hC : 1 ≤ C) (hC' : 1 ≤ C') (hK : 0 ≤ K)
    (hell : (parameters.ell : ℝ) ≤ C)
    (hroot : C ^ parameters.ell *
      (M.labels.rootLabelSet M.data.layers).card < M.definition71Rho)
    (hfactor : K * C' ^ parameters.ell ≤ C) :
    let hneUpper := M.toy_upper_candidates_nonempty_of_exactF hF hH0 hforests hC hell
    let previous := ToyLayerSelection.choose Finset.univ M.data.layers.toyCrossingCount
      C M.definition71Rho hneUpper
    let upper := ToyLayerSelection.upperSuccessor M.data.layers C M.definition71Rho hneUpper
      (M.toy_top_below_threshold (by rw [hF.2.1]; exact hroot))
    let hneLower := M.toy_lower_candidates_nonempty_of_exactF hF hH0 previous upper rfl hC'
    let lower := ToyLayerSelection.choose (ToyLayerSelection.belowUpper upper)
      (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper) C'
      (M.data.layers.toyCrossingCount previous) hneLower
    Fintype.card (M.data.ToyTemporalUpperComponent lower upper) ≤
      M.data.layers.toyCrossingCount upper ∧
    K * Fintype.card (M.data.ToyTemporalUpperComponent lower upper) <
      M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower := by
  dsimp only
  let hneUpper := M.toy_upper_candidates_nonempty_of_exactF hF hH0 hforests hC hell
  let previous := ToyLayerSelection.choose Finset.univ M.data.layers.toyCrossingCount
    C M.definition71Rho hneUpper
  let upper := ToyLayerSelection.upperSuccessor M.data.layers C M.definition71Rho hneUpper
    (M.toy_top_below_threshold (by rw [hF.2.1]; exact hroot))
  let hneLower := M.toy_lower_candidates_nonempty_of_exactF hF hH0 previous upper rfl hC'
  let lower := ToyLayerSelection.choose (ToyLayerSelection.belowUpper upper)
    (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper) C'
    (M.data.layers.toyCrossingCount previous) hneLower
  have hcomponent := M.data.card_toyTemporalUpperComponent_le_card_linesCrossingAt
    M.wellFormed (M.toy_clauseB_of_exactF hF) lower upper
  have hcomponentR : (Fintype.card (M.data.ToyTemporalUpperComponent lower upper) : ℝ) ≤
      M.data.layers.toyCrossingCount upper := by
    exact_mod_cast hcomponent
  have hfactor' : K * C' ^ M.data.layers.bounds.ellHi ≤ C := by
    rw [hF.2.1]
    exact hfactor
  have hgap := ToyLayerSelection.two_stage_separation_factor M.data.layers hC hC' hneUpper
    (M.toy_top_below_threshold (by rw [hF.2.1]; exact hroot))
    (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper) hneLower hfactor'
  exact ⟨hcomponent, (mul_le_mul_of_nonneg_left hcomponentR hK).trans_lt hgap⟩

/-- The existing conditional Proposition 11.24 package, augmented by the
complete temporal upper component bound with its original constants. The
paired-bond assertion still requires the displayed actual upper atom for
each original counted line; this theorem does not prove that source bridge. -/
theorem toy_proposition1124_temporal_of_exactF_with_upper_incidence
    (M : LabeledMolecule) {parameters : MoleculeData.Definition320Parameters}
    (hF : MoleculeData.ExactIsFRepresentative parameters M)
    (hH0 : initialLinkLabelSet M = ∅) (hfull : M.data.incidence.IsFull)
    (hforests : ∀ layer, (M.data.incidence.inducedBondMultigraph
      M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)).IsForest)
    {C C' K : ℝ} (hC : 1 ≤ C) (hC' : 1 ≤ C') (hK : 0 ≤ K)
    (hell : (parameters.ell : ℝ) ≤ C)
    (hroot : C ^ parameters.ell *
      (M.labels.rootLabelSet M.data.layers).card < M.definition71Rho)
    (hfactor : K * C' ^ parameters.ell ≤ C) :
    let hneUpper := M.toy_upper_candidates_nonempty_of_exactF hF hH0 hforests hC hell
    let previous := ToyLayerSelection.choose Finset.univ M.data.layers.toyCrossingCount
      C M.definition71Rho hneUpper
    let upper := ToyLayerSelection.upperSuccessor M.data.layers C M.definition71Rho hneUpper
      (M.toy_top_below_threshold (by rw [hF.2.1]; exact hroot))
    let hneLower := M.toy_lower_candidates_nonempty_of_exactF hF hH0 previous upper rfl hC'
    let lower := ToyLayerSelection.choose (ToyLayerSelection.belowUpper upper)
      (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper) C'
      (M.data.layers.toyCrossingCount previous) hneLower
    M.data.layers.toyExceptionalComponents M.wellFormed.bondOrientation
        (M.data.layers.toyMiddleAtoms lower upper) (M.data.layers.linesCrossingAt previous) = ∅ →
    (∀ line ∈ M.data.layers.toyConnectedCrossings M.wellFormed.bondOrientation
        (M.data.layers.toyConnectionAtoms lower upper) (M.data.layers.linesCrossingAt previous),
      ∃ atom : M.data.incidence.AtomIn (M.data.layers.toyUpperAtoms lower upper),
        M.data.incidence.AtomOnLine atom.1 line) →
    upper.1 = previous.1 + 1 ∧ lower.1 < upper.1 ∧
    C * M.data.layers.toyCrossingCount upper < C' ^ parameters.ell *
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
    (M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation
      (M.data.layers.toyUpperAtoms lower upper)).IsForest ∧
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
    M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower ≤
      (M.data.layers.toyPairedCrossBonds M.wellFormed.bondOrientation lower upper).card ∧
    Fintype.card (M.data.ToyTemporalUpperComponent lower upper) ≤
      M.data.layers.toyCrossingCount upper ∧
    K * Fintype.card (M.data.ToyTemporalUpperComponent lower upper) <
      M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower := by
  dsimp only
  intro hzero hcoverage
  obtain ⟨hprevious, horder, hseparation, hcomponent, hcomponentGap, hexceptionGap,
    hDforest, hUforest, hUfree, hDfree, hdirection, hselected, hdisjoint, hpaired⟩ :=
    M.toy_proposition1124_of_exactF_with_upper_incidence hF hH0 hfull hforests
      hC hC' hK hell hroot hfactor hzero hcoverage
  obtain ⟨hcomplete, hcompleteGap⟩ :=
    M.toy_proposition1124_temporal_component_bounds_of_exactF hF hH0 hforests
      hC hC' hK hell hroot hfactor
  exact ⟨hprevious, horder, hseparation, hcomponent, hcomponentGap, hexceptionGap,
    hDforest, hUforest, hUfree, hDfree, hdirection, hselected, hdisjoint, hpaired,
    hcomplete, hcompleteGap⟩

end
end Boltzmann.Molecule.LabeledMolecule
