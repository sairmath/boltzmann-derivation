module

public import Boltzmann.Molecule.Cutting.ToyLayerFSource
public import Boltzmann.Molecule.Cutting.ToyLayerPairedLoss

/-!
# A separate quantitative loss bound at the actual source layer choices

The two maxima, the original crossing-line carriers, and the original
`rho''` of Definition 11.23 are unchanged. The conclusion retains the
actual paired-bond count and an explicit additive loss `2 * s_upper`.
It follows from exact F and the displayed source simplifications without
an upper-atom coverage hypothesis.

This is a separate diagnostic estimate. It does not replace or close the
printed Proposition 11.24 assertion of at least `rho''` paired bonds, and
it makes no new claim about physical support or Proposition 10.4.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

noncomputable section

/-- The actual successive source maxima satisfy their original separation
and the independently proved additive loss bound. No upper-atom incidence
is assumed for the original counted lines; their possible loss is retained
explicitly as twice the original upper crossing count. -/
theorem toy_selected_paired_loss_of_exactF
    (M : LabeledMolecule) {parameters : MoleculeData.Definition320Parameters}
    (hF : MoleculeData.ExactIsFRepresentative parameters M)
    (hH0 : initialLinkLabelSet M = ∅)
    (hforests : ∀ layer, (M.data.incidence.inducedBondMultigraph
      M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)).IsForest)
    {C C' : ℝ} (hC : 1 ≤ C) (hC' : 1 ≤ C')
    (hell : (parameters.ell : ℝ) ≤ C)
    (hroot : C ^ parameters.ell *
      (M.labels.rootLabelSet M.data.layers).card < M.definition71Rho) :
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
    upper.1 = previous.1 + 1 ∧ lower.1 < upper.1 ∧
    C * M.data.layers.toyCrossingCount upper < C' ^ parameters.ell *
      M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower ∧
    M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower ≤
      (M.data.layers.toyPairedCrossBonds M.wellFormed.bondOrientation lower upper).card +
        2 * M.data.layers.toyCrossingCount upper := by
  dsimp only
  intro hzero
  let hneUpper := M.toy_upper_candidates_nonempty_of_exactF hF hH0 hforests hC hell
  let previous := ToyLayerSelection.choose Finset.univ M.data.layers.toyCrossingCount
    C M.definition71Rho hneUpper
  let upper := ToyLayerSelection.upperSuccessor M.data.layers C M.definition71Rho hneUpper
    (M.toy_top_below_threshold (by rw [hF.2.1]; exact hroot))
  let hneLower := M.toy_lower_candidates_nonempty_of_exactF hF hH0 previous upper rfl hC'
  let lower := ToyLayerSelection.choose (ToyLayerSelection.belowUpper upper)
    (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper) C'
    (M.data.layers.toyCrossingCount previous) hneLower
  have horder : lower.1 < upper.1 :=
    (ToyLayerSelection.mem_belowUpper _ _).mp
      (ToyLayerSelection.choose_mem_allowed _ _ _ _ hneLower)
  have hseparation := ToyLayerSelection.two_stage_separation M.data.layers hC hC' hneUpper
    (M.toy_top_below_threshold (by rw [hF.2.1]; exact hroot))
    (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper) hneLower
  have hseparation' : C * M.data.layers.toyCrossingCount upper < C' ^ parameters.ell *
      M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower := by
    simpa only [hF.2.1] using hseparation
  exact ⟨rfl, horder, hseparation',
    M.data.toyConnectionCount_le_paired_add_twice_upperCrossing M.wellFormed
      M.wellFormed.bondOrientation lower previous upper (M.toy_clauseB_of_exactF hF upper)
      rfl horder hzero (hforests lower)⟩

end
end Boltzmann.Molecule.LabeledMolecule
