module

public import Boltzmann.Molecule.Cutting.ToyLayerSelectedLoss

/-!
# A retained proportion of paired bonds at the original source maxima

The actual successive choices of Definition 11.23 and its original v-star
carrier are unchanged. The source separation and the proved additive loss
give a strict quantitative lower bound on the original paired-bond count.
An explicit constant condition also gives a strict one-half bound.

These are separate positive estimates on the original carriers. Neither
redefines rho-double-prime nor replaces the unit-coefficient assertion of
Proposition 11.24. No upper-atom incidence premise is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

noncomputable section

private theorem selected_count_arithmetic {v b s : ℕ} {C q : ℝ}
    (hC : 0 < C) (hseparation : C * s < q * v) (hloss : v ≤ b + 2 * s) :
    (C - 2 * q) * (v : ℝ) < C * (b : ℝ) ∧
      (4 * q ≤ C → v < 2 * b) := by
  have hlossReal : (v : ℝ) ≤ (b : ℝ) + 2 * (s : ℝ) := by
    exact_mod_cast hloss
  have hscaled := mul_le_mul_of_nonneg_left hlossReal hC.le
  have hquantitative : (C - 2 * q) * (v : ℝ) < C * (b : ℝ) := by
    nlinarith
  refine ⟨hquantitative, ?_⟩
  intro hfour
  by_contra hnot
  have hcard : 2 * (b : ℝ) ≤ (v : ℝ) := by
    exact_mod_cast (Nat.le_of_not_gt hnot)
  have hscaledCard := mul_le_mul_of_nonneg_left hcard hC.le
  have hscaledFour := mul_le_mul_of_nonneg_right hfour (Nat.cast_nonneg v : (0 : ℝ) ≤ v)
  nlinarith

/-- At the exact original successive maxima, the original paired-bond count
has the displayed strict lower bound. If `4 * C'^ell ≤ C`, it is strictly
larger than half of the unchanged original v-star count. All source
hypotheses are those of the existing selected loss theorem; no incidence,
route, or output-count certificate is supplied as a new input. -/
theorem toy_selected_paired_quantitative_of_exactF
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
    (C - 2 * C' ^ parameters.ell) *
        (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower : ℝ) <
      C * ((M.data.layers.toyPairedCrossBonds M.wellFormed.bondOrientation lower upper).card : ℝ) ∧
    (4 * C' ^ parameters.ell ≤ C →
      M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower <
        2 * (M.data.layers.toyPairedCrossBonds M.wellFormed.bondOrientation lower upper).card) := by
  dsimp only
  intro hzero
  obtain ⟨_, _, hseparation, hloss⟩ :=
    M.toy_selected_paired_loss_of_exactF hF hH0 hforests hC hC' hell hroot hzero
  exact selected_count_arithmetic (lt_of_lt_of_le zero_lt_one hC) hseparation hloss

end

end Boltzmann.Molecule.LabeledMolecule
