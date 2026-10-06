module

public import Boltzmann.Molecule.Cutting.ToyLayerFSource
public import Boltzmann.Molecule.Cutting.ToyLayerEntryComplete

/-!
# Source layer selection with an explicit upper-incidence bridge

The two layer indices are the actual successive maxima of Definition
11.23, on its original crossing-line carriers and existing Definition 7.1
parameter. The structural source theorem and the actual first-entry and
first-exit construction are combined here.

The upper-atom incidence of every original counted line remains an extra
hypothesis. Its derivation from the complete physical source is not proved
here; this is consequently a conditional realization of Proposition 11.24,
not an unconditional theorem about all exact F representatives.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

noncomputable section

/-- Proposition 11.24 on the actual source choices, conditional on the
unclosed upper-incidence bridge. The extra input is a literal atom-on-line
witness for each original line counted by v*, not a route or count premise.
The displayed empty-H0, fullness, layer-forest, constant-order and zero-
exception hypotheses are the source simplifications. -/
theorem toy_proposition1124_of_exactF_with_upper_incidence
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
      (M.data.layers.toyPairedCrossBonds M.wellFormed.bondOrientation lower upper).card := by
  dsimp only
  intro hzero hcoverage
  obtain ⟨hprevious, horder, hseparation, hcomponent, hcomponentGap, hexceptionGap,
    hDforest, hUfree, hDfree, hdirection, hselected, hdisjoint, hUforest⟩ :=
    M.toy_proposition1124_structure_of_exactF hF hH0 hfull hforests
      hC hC' hK hell hroot hfactor
  exact ⟨hprevious, horder, hseparation, hcomponent, hcomponentGap, hexceptionGap,
    hDforest, hUforest hzero, hUfree, hDfree, hdirection, hselected, hdisjoint,
    M.data.layers.toyPairedCrossBonds_count_of_upper_atom_coverage
      M.wellFormed.layerWellFormed M.wellFormed.linePathWellFormed
      M.wellFormed.bondOrientation _ _ _ horder hzero hDforest hcoverage⟩

end
end Boltzmann.Molecule.LabeledMolecule
