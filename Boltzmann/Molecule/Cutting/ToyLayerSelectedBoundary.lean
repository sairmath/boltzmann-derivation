module

public import Boltzmann.Molecule.Cutting.ToyCrossCapacity
public import Boltzmann.Molecule.Cutting.ToyLayerSelectedQuantitative

/-!
# Quantitative boundary size at the unchanged source layer choices

The source maxima, original Definition 7.1 rho, v-star, paired bonds, and
upper set X remain unchanged. An explicit separation constant gives the
comparable boundary and component scales used by the toy models. This is
an additional quantitative interface; it does not assert the missing
unit-coefficient paired-bond conclusion of Proposition 11.24.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

noncomputable section

private theorem component_boundary_arithmetic {component s v p x : ℕ} {C q K : ℝ}
    (hq : 0 < q) (hK : 0 ≤ K) (hcomponent : component ≤ s)
    (hseparation : C * s < q * v) (hloss : v ≤ p + 2 * s)
    (hcapacity : p ≤ 2 * x) (hfactor : (2 * K + 2) * q ≤ C) :
    K * (component : ℝ) < (x : ℝ) := by
  have hcomponentR : (component : ℝ) ≤ s := by exact_mod_cast hcomponent
  have hlossR : (v : ℝ) ≤ (p : ℝ) + 2 * s := by exact_mod_cast hloss
  have hcapacityR : (p : ℝ) ≤ 2 * x := by exact_mod_cast hcapacity
  have hcount : (v : ℝ) ≤ 2 * x + 2 * s := by linarith
  have hstrict : q * ((2 * K + 2) * (s : ℝ)) < q * (2 * x + 2 * s) := by
    calc
      q * ((2 * K + 2) * (s : ℝ)) = ((2 * K + 2) * q) * s := by ring
      _ ≤ C * s := mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg s)
      _ < q * v := hseparation
      _ ≤ q * (2 * x + 2 * s) := mul_le_mul_of_nonneg_left hcount hq.le
  have hcancel : K * (s : ℝ) < (x : ℝ) := by
    have := (mul_lt_mul_iff_right₀ hq).mp hstrict
    linarith
  exact (mul_le_mul_of_nonneg_left hcomponentR hK).trans_lt hcancel

/-- The actual source layer choices give boundary size comparable to the
unchanged v-star and global rho, with the original upper component count
small relative to the original X. The two forests, free forms, direction,
and atom partition are retained. No upper-atom coverage assumption is used;
the unit-coefficient assertion of Proposition 11.24 remains separate. -/
theorem toy_selected_boundary_of_exactF
    (M : LabeledMolecule) {parameters : MoleculeData.Definition320Parameters}
    (hF : MoleculeData.ExactIsFRepresentative parameters M)
    (hH0 : initialLinkLabelSet M = ∅) (hfull : M.data.incidence.IsFull)
    (hforests : ∀ layer, (M.data.incidence.inducedBondMultigraph
      M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)).IsForest)
    {C C' K : ℝ} (hC : 1 ≤ C) (hC' : 1 ≤ C') (hK : 1 ≤ K)
    (hell : (parameters.ell : ℝ) ≤ C)
    (hroot : C ^ parameters.ell *
      (M.labels.rootLabelSet M.data.layers).card < M.definition71Rho)
    (hfactor : (2 * K + 2) * C' ^ parameters.ell ≤ C) :
    let hneUpper := M.toy_upper_candidates_nonempty_of_exactF hF hH0 hforests hC hell
    let previous := ToyLayerSelection.choose Finset.univ M.data.layers.toyCrossingCount
      C M.definition71Rho hneUpper
    let upper := ToyLayerSelection.upperSuccessor M.data.layers C M.definition71Rho hneUpper
      (M.toy_top_below_threshold (by rw [hF.2.1]; exact hroot))
    let hneLower := M.toy_lower_candidates_nonempty_of_exactF hF hH0 previous upper rfl hC'
    let lower := ToyLayerSelection.choose (ToyLayerSelection.belowUpper upper)
      (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper) C'
      (M.data.layers.toyCrossingCount previous) hneLower
    let X := M.data.incidence.toyX M.wellFormed.bondOrientation
      (M.data.layers.toyUpperAtoms lower upper) (M.data.layers.atomsAt lower)
    M.data.layers.toyExceptionalComponents M.wellFormed.bondOrientation
        (M.data.layers.toyMiddleAtoms lower upper) (M.data.layers.linesCrossingAt previous) = ∅ →
    upper.1 = previous.1 + 1 ∧ lower.1 < upper.1 ∧
    (M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation
      (M.data.layers.toyUpperAtoms lower upper)).IsForest ∧
    (M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation
      (M.data.layers.atomsAt lower)).IsForest ∧
    (∀ port : M.data.incidence.Port,
      M.data.incidence.portAtom port ∈ M.data.layers.toyUpperAtoms lower upper →
      M.data.incidence.piecePortForm Finset.univ (M.data.layers.toyUpperAtoms lower upper) port ≠
        .nonemptyEnd .fixed) ∧
    (∀ port : M.data.incidence.Port,
      M.data.incidence.portAtom port ∈ M.data.layers.atomsAt lower →
      M.data.incidence.piecePortForm Finset.univ (M.data.layers.atomsAt lower) port ≠
        .nonemptyEnd .fixed) ∧
    (∀ parent ∈ M.data.layers.atomsAt lower,
      ∀ child ∈ M.data.layers.toyUpperAtoms lower upper, ¬ M.data.incidence.Parent parent child) ∧
    M.data.layers.toySelectedAtoms lower upper =
      M.data.layers.toyUpperAtoms lower upper ∪ M.data.layers.atomsAt lower ∧
    Disjoint (M.data.layers.toyUpperAtoms lower upper) (M.data.layers.atomsAt lower) ∧
    M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower <
      2 * (M.data.layers.toyPairedCrossBonds M.wellFormed.bondOrientation lower upper).card ∧
    M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower <
      4 * X.card ∧
    K * (M.data.incidence.bondComponentNumber (M.data.layers.toyUpperAtoms lower upper) : ℝ) <
      (X.card : ℝ) ∧
    (M.definition71Rho : ℝ) < 4 * (C * C') ^ parameters.ell * (X.card : ℝ) := by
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
  let X := M.data.incidence.toyX M.wellFormed.bondOrientation
    (M.data.layers.toyUpperAtoms lower upper) (M.data.layers.atomsAt lower)
  have hq : 0 < C' ^ parameters.ell := pow_pos (lt_of_lt_of_le zero_lt_one hC') _
  have hKnonneg : 0 ≤ K := le_trans zero_le_one hK
  have hfactorK : K * C' ^ parameters.ell ≤ C := by
    have hle : K ≤ 2 * K + 2 := by linarith
    exact (mul_le_mul_of_nonneg_right hle hq.le).trans hfactor
  have hfour : 4 * C' ^ parameters.ell ≤ C := by
    have hle : 4 ≤ 2 * K + 2 := by linarith
    exact (mul_le_mul_of_nonneg_right hle hq.le).trans hfactor
  obtain ⟨hsuccessor, horder, hseparation, hcomponent, _, _, hforestD,
      hfreeU, hfreeD, hdirection, hpartition, hdisjoint, hforestU⟩ :=
    M.toy_proposition1124_structure_of_exactF hF hH0 hfull hforests hC hC' hKnonneg
      hell hroot hfactorK
  have hhalf := (M.toy_selected_paired_quantitative_of_exactF
    hF hH0 hforests hC hC' hell hroot hzero).2 hfour
  change M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower <
    2 * (M.data.layers.toyPairedCrossBonds M.wellFormed.bondOrientation lower upper).card at hhalf
  have hloss := (M.toy_selected_paired_loss_of_exactF
    hF hH0 hforests hC hC' hell hroot hzero).2.2.2
  have hcapacity := M.data.layers.toyPairedCrossBonds_card_le_twice_X_card
    M.wellFormed.bondOrientation M.wellFormed.atomsHaveTwoBottomPorts lower upper
  have hX : M.data.layers.toyConnectionCount M.wellFormed.bondOrientation
      previous upper lower < 4 * X.card := by
    change (M.data.layers.toyPairedCrossBonds M.wellFormed.bondOrientation lower upper).card ≤
      2 * X.card at hcapacity
    omega
  have hcomponentX : K * (M.data.incidence.bondComponentNumber
      (M.data.layers.toyUpperAtoms lower upper) : ℝ) < (X.card : ℝ) :=
    component_boundary_arithmetic hq hKnonneg hcomponent hseparation hloss hcapacity hfactor
  have hglobalUpper := ToyLayerSelection.rho_le_global_factor_choose Finset.univ
    M.data.layers.toyCrossingCount hC hneUpper
  have hglobalLower := ToyLayerSelection.rho_le_global_factor_choose
    (ToyLayerSelection.belowUpper upper)
    (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper) hC' hneLower
  change (M.definition71Rho : ℝ) ≤ C ^ M.data.layers.bounds.ellHi *
    (M.data.layers.toyCrossingCount previous : ℝ) at hglobalUpper
  change (M.data.layers.toyCrossingCount previous : ℝ) ≤ C' ^ M.data.layers.bounds.ellHi *
    (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower : ℝ)
      at hglobalLower
  rw [hF.2.1] at hglobalUpper hglobalLower
  have hglobal : (M.definition71Rho : ℝ) ≤ (C * C') ^ parameters.ell *
      (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower : ℝ) := by
    calc
      _ ≤ C ^ parameters.ell * (M.data.layers.toyCrossingCount previous : ℝ) := hglobalUpper
      _ ≤ C ^ parameters.ell * (C' ^ parameters.ell *
          (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower : ℝ)) :=
        mul_le_mul_of_nonneg_left hglobalLower (pow_nonneg (le_trans zero_le_one hC) _)
      _ = _ := by rw [mul_pow]; ring
  have hXReal :
      (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower : ℝ) <
        4 * (X.card : ℝ) := by exact_mod_cast hX
  have hglobalX : (M.definition71Rho : ℝ) <
      4 * (C * C') ^ parameters.ell * (X.card : ℝ) := by
    calc
      _ ≤ _ := hglobal
      _ < (C * C') ^ parameters.ell * (4 * (X.card : ℝ)) :=
        mul_lt_mul_of_pos_left hXReal (pow_pos
          (mul_pos (lt_of_lt_of_le zero_lt_one hC) (lt_of_lt_of_le zero_lt_one hC')) _)
      _ = _ := by ring
  exact ⟨hsuccessor, horder, hforestU hzero, hforestD, hfreeU, hfreeD, hdirection,
    hpartition, hdisjoint, hhalf, hX, hcomponentX, hglobalX⟩

end
end Boltzmann.Molecule.LabeledMolecule
