module

public import Boltzmann.Estimates.Prop97C12RecLargeCaseBPlanOutput
public import Boltzmann.Estimates.Prop97C12RecLargeCaseBJOneChoiceTwo
public import Boltzmann.Estimates.Prop97C12RecLargeCaseBJOneChoiceOneThree
public import Boltzmann.Estimates.Prop97C12RecLargeCaseBJUp
public import Boltzmann.Estimates.Prop97C12RecLargeBandComplement
public import Boltzmann.Estimates.Prop97C12RecLargeSameSelectedOwnerWord
public import Boltzmann.Estimates.Prop97C12RecLargeSameOwnerHistoryGoodReadback
public import Boltzmann.Estimates.Prop97C12RecLargeSameOwnerOptionalComplementBadBound
public import Boltzmann.Estimates.Prop97ActualSomeEmptySupportCharge
public import Boltzmann.Estimates.Prop97C12GlobalComplementaryOfCaseB
public import Boltzmann.Estimates.Prop97ActualPrimitivePortRetainedChoice13
public import Boltzmann.Estimates.Prop97C12NoThirtyThreeB

/-!
# Case B of Proposition 12.11 (cc, Reduction 1)

Locked arXiv:2408.07818v3, proof of Proposition 12.11, second case (printed
pp. 141-142), with the exceptional `{33A}` pairs of Reduction 1 (printed
p. 135) paid by Proposition 12.5 (printed pp. 132-135) on the same leaf.

On the selected layer `ℓ1`, its upper-only prefix and thin refinement, with
many cyclic bottom components, the same selected owner word
(`c12_recLarge_same_selected_owner_word_of_forests`) cuts the marked union
`Y` of the printed maximal thin layer; on each of its leaves
`#{33A} ≤ #good + |J|` with `J = J_1 ∪ J_up` the strongly degenerate primitive
pairs of the leaf.  Each leaf is then continued or replaced
(`c12LeafContinuationWord`):

* `2 #good ≥ #{33A}`: the complement of `Y` is cut by UP/DOWN after the kept
  history (`c12_band_complement_tally`), with the history good positions
  read back (`c12_recLarge_same_owner_history_good_readback`);
* otherwise `|J| > #{33A}/2`; if `J_1` carries half of `J`, the better of
  Choices 1/3 (`c12_recLarge_jOne_choice13_completion`) and Choice 2
  (`c12_recLarge_jOne_choice_two_chain`) on the components carrying `J_1`;
  else the Choice13 completion of `J_up` (`c12_recLarge_jUp_completion`).

Every new leaf pays (9.51) with the common constants
(`C12ChoiceTwo.caseB_common`).  The result is `C12RecLargeCaseBProducer` for
every threshold.

Nonclaims: no other branch of Reduction 1 is touched here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open Boltzmann.Molecule.ActualProfileCutTree.P818 Boltzmann.Molecule.RawIncidence.OperationTree.P818
open Boltzmann.HardSphere.Proposition97ErrorFinale
open scoped BigOperators

noncomputable section

/-- A splitting datum carrying only the given scale. -/
private def caseBScaleData (M : RawIncidence) (d : ℕ) (epsilon : ℝ)
    (positive : 0 < epsilon) : M.SplittingData d where
  eps := epsilon
  eps_pos := positive
  x := fun _ => 0
  v := fun _ => 0
  t := fun _ => 0
  initialLink := fun _ _ => False
  initialLink_symm := fun _ _ link => link
  precedesCut := fun _ _ => False
  freeEndOrBondIn := fun _ _ => False
  layer := fun _ => 0

/-- The recollision rank of a layer is at most `Γ` times its positive clusters. -/
private theorem caseB_rank_credit
    {parameters : MoleculeData.Definition320Parameters}
    (source : InitialGainMolecule)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (caps : ∀ cluster : source.molecule.data.ExactLayerCluster one,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed one cluster ≤
        (parameters.recollisionCap : ℤ))
    (forest : source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed one) :
    layerSelectionLayerRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation one ≤
      parameters.recollisionCap * (C12ChoiceTwo.positiveClusters source.molecule one).card := by
  let M := source.molecule
  have castRank :
      (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation one : ℤ) =
        ∑ cluster : M.data.ExactLayerCluster one,
          M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster := by
    rw [layerSelectionLayerRecollisions,
      Int.toNat_of_nonneg (M.data.incidence.recollisionNumber_nonneg M.wellFormed.bondOrientation _)]
    exact q1213_physical_recollision_eq_cluster_sum M one forest
  have indicator : ((C12ChoiceTwo.positiveClusters M one).card : ℤ) =
      ∑ cluster : M.data.ExactLayerCluster one,
        if 0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster
        then (1 : ℤ) else 0 := Finset.natCast_card_filter _ _
  have bound :
      (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation one : ℤ) ≤
        (parameters.recollisionCap : ℤ) * ((C12ChoiceTwo.positiveClusters M one).card : ℤ) := by
    rw [castRank, indicator, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro cluster _
    by_cases live : 0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster
    · simpa only [ite_eq_left live, mul_one] using caps cluster
    · rw [ite_eq_right live, mul_zero]
      have nonnegative := M.data.exactLayerClusterRecollisionNumber_nonneg M.wellFormed one cluster
      omega
  exact_mod_cast bound

private def caseB_layer_equiv {M N : MoleculeData} (trace : ODeletionPrefix M N) :
    AtomLayer M.layers.bounds ≃ AtomLayer N.layers.bounds where
  toFun := AtomLayer.cast trace.bounds_eq
  invFun := AtomLayer.cast trace.bounds_eq.symm
  left_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]
  right_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]

/-- The upper ranks read on the prefix are the original upper ranks. -/
private theorem caseB_upper_rank
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (one : AtomLayer M.data.layers.bounds) :
    (∑ layer : AtomLayer N.data.layers.bounds,
      if one.val < layer.val then
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer else 0) =
      ∑ layer ∈ (Finset.univ : Finset (AtomLayer M.data.layers.bounds)).filter
        (fun layer => one.val < layer.val),
          layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation layer := by
  classical
  calc
    _ = ∑ layer : AtomLayer M.data.layers.bounds,
        if one.val < layer.val then
          layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation layer else 0 := by
      symm
      apply Fintype.sum_equiv (caseB_layer_equiv trace)
      intro layer
      simp only [caseB_layer_equiv, Equiv.coe_fn_mk, AtomLayer.val_cast]
      by_cases above : one.val < layer.val
      · simp only [ite_eq_left above]
        exact (q1213_actual_prefix_layer_recollisions_eq M N trace layer (forests layer)).symm
      · simp only [ite_eq_right above]
    _ = _ := by simp only [Finset.sum_filter]

/-- The original upper ranks are at most `L C6⁻¹ R_{ℓ1}`. -/
private theorem caseB_upper_sum_le
    (source : InitialGainMolecule) (one : AtomLayer source.molecule.data.layers.bounds)
    (L : ℕ) (K : LayerSelectionConstants)
    (lowest : source.molecule.data.layers.bounds.ellLo = 1)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ L)
    (tail : ∀ later : AtomLayer source.molecule.data.layers.bounds, one.val < later.val →
      (layerSelectionLayerRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation later : ℝ) ≤
        K.cSix⁻¹ * (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation one : ℝ)) :
    ((∑ layer ∈ (Finset.univ : Finset
        (AtomLayer source.molecule.data.layers.bounds)).filter
          (fun layer => one.val < layer.val),
      layerSelectionLayerRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation layer : ℕ) : ℝ) ≤
      (L : ℝ) * (K.cSix⁻¹ *
        (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation one : ℝ)) := by
  classical
  let chosen := (Finset.univ : Finset (AtomLayer source.molecule.data.layers.bounds)).filter
    (fun layer => one.val < layer.val)
  have layerCount : chosen.card ≤ L := by
    have wholeCount : Fintype.card (AtomLayer source.molecule.data.layers.bounds) ≤ L := by
      rw [LayerBounds.card_atomLayer, lowest]
      have nonempty := source.molecule.data.layers.bounds.nonempty
      omega
    have chosenCount : chosen.card ≤ Fintype.card (AtomLayer source.molecule.data.layers.bounds) := by
      simpa only [Finset.card_univ] using
        (Finset.card_le_card (Finset.subset_univ chosen))
    exact chosenCount.trans wholeCount
  have tailNonnegative : 0 ≤ K.cSix⁻¹ *
      (layerSelectionLayerRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation one : ℝ) :=
    mul_nonneg (inv_nonneg.mpr (zero_le_one.trans K.one_le_cSix)) (Nat.cast_nonneg _)
  calc
    _ = ∑ layer ∈ chosen,
        (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation layer : ℝ) := by
      simp only [chosen, Nat.cast_sum]
    _ ≤ ∑ _layer ∈ chosen, K.cSix⁻¹ *
        (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation one : ℝ) :=
      Finset.sum_le_sum (fun layer member => tail layer (Finset.mem_filter.mp member).2)
    _ = (chosen.card : ℝ) * (K.cSix⁻¹ *
        (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation one : ℝ)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr layerCount) tailNonnegative

/-- The atoms strictly above the unrefined layer `ℓ1` are the thin region
strictly above its bottom thin layer. -/
private theorem caseB_upper_layer_thin (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (one : AtomLayer M.data.layers.bounds)
    (L Gamma : ℕ) (K : LayerSelectionConstants)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource M N trace one L Gamma K indices) :
    Finset.univ.filter (fun a : N.data.incidence.Atom =>
        (AtomLayer.cast trace.bounds_eq one).1 < (N.data.layers.atomLayer a).1) =
      (actualGlobalThinRefinement N.data N.wellFormed indices).atomsThinIoi
        ⟨AtomLayer.cast trace.bounds_eq one, 0⟩ := by
  classical
  let R := actualGlobalThinRefinement N.data N.wellFormed indices
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    (actualGlobalThinRefinement N.data N.wellFormed indices).mem_atomsThinIoi]
  have survives : a ∉ R.deleted := by
    rw [actual.empty]
    exact Finset.notMem_empty a
  have layerOf : (R.thinLayer a).layer = N.data.layers.atomLayer a := rfl
  have indexOf : (R.thinLayer a).index = R.index a := rfl
  constructor
  · intro high
    refine ⟨survives, Or.inl ?_⟩
    rw [layerOf]
    exact high
  · rintro ⟨_, strict | ⟨same, index⟩⟩
    · rw [layerOf] at strict
      exact strict
    · exfalso
      have positive : 1 ≤ R.index a := by
        rw [← indexOf]
        change 0 < (R.thinLayer a).index at index
        omega
      have zero := (actual.unrefined one (Nat.le_refl _)).2.2 (R.index a) positive
      have thin : R.thinLayer a = ⟨AtomLayer.cast trace.bounds_eq one, R.index a⟩ := by
        change (⟨N.data.layers.atomLayer a, R.index a⟩ : ThinLayer N.data.layers.bounds) = _
        congr 1
        apply Subtype.ext
        rw [← layerOf]
        exact same.symm
      have member : a ∈ R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq one, R.index a⟩ :=
        (R.mem_atomsAtThin _ a).mpr ⟨survives, thin⟩
      rw [zero] at member
      exact Finset.notMem_empty a member

/-- The parent pieces read with the output embedding or with the decoder. -/
private theorem caseB_parent_image (data : MoleculeData) (wf : data.WellFormed)
    (Y : Finset data.incidence.Atom)
    (steps : List (Finset (generalCutOutputData data wf Y true).incidence.Atom ×
      Finset (generalCutOutputData data wf Y true).incidence.Atom)) :
    steps.map (fun sa => (CutComponent.remainderOf data.incidence
        (Finset.univ \ (Y \ sa.1.map (outputAtomEmbedding data wf Y true)))).piece
          (sa.2.map (outputAtomEmbedding data wf Y true))) =
      steps.map (fun sa => (CutComponent.remainderOf data.incidence
        (Finset.univ \ (Y \ sa.1.image (fun a : (generalCutOutputData data wf Y true).incidence.Atom =>
          (generalCutOutputAtomEquiv data wf Y true a).val)))).piece
          (sa.2.image (fun a : (generalCutOutputData data wf Y true).incidence.Atom =>
            (generalCutOutputAtomEquiv data wf Y true a).val))) := by
  apply List.map_congr_left
  intro sa _
  have one : sa.1.map (outputAtomEmbedding data wf Y true) =
      sa.1.image (fun a => (generalCutOutputAtomEquiv data wf Y true a).val) := by
    rw [Finset.map_eq_image]
    rfl
  have two : sa.2.map (outputAtomEmbedding data wf Y true) =
      sa.2.image (fun a => (generalCutOutputAtomEquiv data wf Y true a).val) := by
    rw [Finset.map_eq_image]
    rfl
  rw [one, two]

/-- The leaf count of Case B. -/
private theorem caseB_leaf_count {caseBase cStar : ℝ} (base : 16 ≤ caseBase) (star : 0 ≤ cStar)
    {epsilon : ℝ} (hlog : 1 ≤ |Real.log epsilon|) {card b m : ℕ} (hcard : card ≤ 8 ^ m)
    (hb : b ≤ m) (rho : ℕ) :
    ((card * 2 ^ b : ℕ) : ℝ) ≤ caseBase ^ m * Real.rpow |Real.log epsilon| (cStar * (rho : ℝ)) := by
  have natural : card * 2 ^ b ≤ 16 ^ m := by
    calc
      card * 2 ^ b ≤ 8 ^ m * 2 ^ m :=
        Nat.mul_le_mul hcard (Nat.pow_le_pow_right (by norm_num) hb)
      _ = 16 ^ m := by rw [← mul_pow]; norm_num
  have h1 : ((card * 2 ^ b : ℕ) : ℝ) ≤ (16 : ℝ) ^ m := by exact_mod_cast natural
  have h2 : (16 : ℝ) ^ m ≤ caseBase ^ m := pow_le_pow_left₀ (by norm_num) base m
  have h3 : caseBase ^ m ≤ caseBase ^ m * Real.rpow |Real.log epsilon| (cStar * (rho : ℝ)) :=
    le_mul_of_one_le_right (pow_nonneg (by linarith) m)
      (Real.one_le_rpow hlog (mul_nonneg star (Nat.cast_nonneg rho)))
  linarith


/-- The parent piece of a native elementary piece that is neither a `{33B}`
nor a `{44}` is a `{2}`, `{3}`, `{4}` or `{33A}` (copied from the private
`sameOwner_parent_shape` of the history good readback). -/
private theorem caseB_parent_shape
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (A : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf A true
    ∀ (V B : Finset F.incidence.Atom) (_inside : B ⊆ V),
      ((CutComponent.remainderOf F.incidence V).piece B).IsElementary →
      ¬ ((CutComponent.remainderOf F.incidence V).piece B).IsThirtyThreeB →
      ¬ ((CutComponent.remainderOf F.incidence V).piece B).IsFortyFour →
    let decode := fun a : F.incidence.Atom => (generalCutOutputAtomEquiv data wf A true a).val
    let parent := (CutComponent.remainderOf data.incidence
      (Finset.univ \ (A \ V.image decode))).piece (B.image decode)
    parent.IsTwo ∨ parent.IsThree ∨ parent.IsFour ∨ parent.IsThirtyThreeA := by
  intro F V B inside elementary noB no44 decode parent
  let atoms := generalCutOutputAtomEquiv data wf A true
  let wfF : F.WellFormed := generalCutOutputData_wellFormed data wf A true
  have regularF : F.incidence.IsRegular :=
    generalCutOutputData_isRegular data wf A regular true
  have injective : Function.Injective decode := fun _ _ same =>
    atoms.injective (Subtype.ext same)
  let D := A \ V.image decode
  have state : (Finset.univ.filter fun a : F.incidence.Atom => decode a ∉ D) = V := by
    ext a
    have selected : decode a ∈ A := of_decide_eq_true (atoms a).property
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      selected, true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
  have comparison := p1218_lower_actual_free_piece_shapes data wf regular A D
    Finset.sdiff_subset B (by rw [state]; exact inside)
  rw [state] at comparison
  have singleRead
      (shape : ((CutComponent.remainderOf F.incidence V).piece B).IsThree ∨
        ((CutComponent.remainderOf F.incidence V).piece B).IsFour) :
      parent.IsThree ∨ parent.IsFour := by
    have raw : F.incidence.PieceIsThree V B ∨ F.incidence.PieceIsFour V B := by
      rcases shape with three | four
      · exact Or.inl ((CutComponent.piece_remainderOf_isThree_iff F.incidence
          wfF.linePathWellFormed wfF.parentAcyclic regularF V B).mp three)
      · exact Or.inr ((CutComponent.piece_remainderOf_isFour_iff F.incidence
          wfF.linePathWellFormed wfF.parentAcyclic regularF V B).mp four)
    have one : B.card = 1 := by
      rcases shape with ⟨a, single, _degree⟩ | ⟨a, single, _degree⟩
      · rw [CutComponent.piece_atoms] at single
        rw [single, Finset.card_singleton]
      · rw [CutComponent.piece_atoms] at single
        rw [single, Finset.card_singleton]
    have original := comparison.2 (raw.elim Or.inl (fun h => Or.inr (Or.inl h)))
    rcases original with three | four | pair
    · exact Or.inl ((CutComponent.piece_remainderOf_isThree_iff data.incidence
        wf.linePathWellFormed wf.parentAcyclic regular (Finset.univ \ D)
        (B.image decode)).mpr three)
    · exact Or.inr ((CutComponent.piece_remainderOf_isFour_iff data.incidence
        wf.linePathWellFormed wf.parentAcyclic regular (Finset.univ \ D)
        (B.image decode)).mpr four)
    · obtain ⟨m, n, different, pairAtoms, _bond, _firstDegree, _secondDegree⟩ := pair
      have two : (B.image decode).card = 2 := by
        rw [pairAtoms, Finset.card_pair different]
      have card := Finset.card_image_of_injective B injective
      omega
  rcases elementary with two | three | four | pair | fortyFour
  · have raw := (CutComponent.piece_remainderOf_isTwo_iff F.incidence
      wfF.linePathWellFormed wfF.parentAcyclic regularF V B).mp two
    obtain ⟨a, single, atTwo⟩ := raw
    have nativeTwo : F.incidence.PieceIsTwoAt V {a} a := by
      rwa [single] at atTwo
    have member : a ∈ V := inside (by rw [single]; exact Finset.mem_singleton_self a)
    have survives : decode a ∉ D := by
      intro deleted
      exact (Finset.mem_sdiff.mp deleted).2 (Finset.mem_image.mpr ⟨a, member, rfl⟩)
    have originalTwo := p1218_actual_free_twoAt data wf regular A D Finset.sdiff_subset
      a survives (by rwa [state])
    have original : data.incidence.PieceIsTwo (Finset.univ \ D) (B.image decode) := by
      refine ⟨decode a, ?_, ?_⟩
      · rw [single, Finset.image_singleton]
      · simpa only [single, Finset.image_singleton] using originalTwo
    exact Or.inl ((CutComponent.piece_remainderOf_isTwo_iff data.incidence
      wf.linePathWellFormed wf.parentAcyclic regular (Finset.univ \ D)
      (B.image decode)).mpr original)
  · rcases singleRead (Or.inl three) with parentThree | parentFour
    · exact Or.inr (Or.inl parentThree)
    · exact Or.inr (Or.inr (Or.inl parentFour))
  · exact Or.inr (Or.inr (Or.inl ((CutComponent.piece_remainderOf_isFour_iff
      data.incidence wf.linePathWellFormed wf.parentAcyclic regular
      (Finset.univ \ D) (B.image decode)).mpr (comparison.1.mp
        ((CutComponent.piece_remainderOf_isFour_iff F.incidence wfF.linePathWellFormed
          wfF.parentAcyclic regularF V B).mp four)))))
  · have nativeA : ((CutComponent.remainderOf F.incidence V).piece B).IsThirtyThreeA := by
      by_contra notA
      exact noB ⟨pair, notA⟩
    have rawA := (CutComponent.piece_remainderOf_isThirtyThreeA_iff F.incidence
      wfF.linePathWellFormed wfF.parentAcyclic regularF V B).mp nativeA
    have originalA := p1218_actual_free_thirtyThreeA data wf regular A D Finset.sdiff_subset
      B (by rw [state]; exact inside) (by rwa [state])
    exact Or.inr (Or.inr (Or.inr ((CutComponent.piece_remainderOf_isThirtyThreeA_iff
      data.incidence wf.linePathWellFormed wf.parentAcyclic regular
      (Finset.univ \ D) (B.image decode)).mpr originalA)))
  · exact False.elim (no44 fortyFour)

/-- **The better of Choices 1/3 and Choice 2 on `J_1` pays the target.** -/
private theorem caseB_jOne_choose (u D c n target g emptyR cost : ℝ)
    (B X Y r good13 four13 Q four2 S13 upperC univC : ℕ)
    (uPos : 0 < u) (DNonneg : 0 ≤ D) (gNonneg : 0 ≤ g) (nPos : 0 < n)
    (one : u / 2 * (X : ℝ) - D * (S13 : ℝ) ≤ u / 2 * (good13 : ℝ) - D * (four13 : ℝ))
    (three : u / 2 * ((B : ℝ) - 2 * ((X : ℝ) + g * (Y : ℝ))) - D * (X : ℝ) - D * (S13 : ℝ) ≤
      u / 2 * (good13 : ℝ) - D * (four13 : ℝ))
    (S13le : S13 ≤ upperC + univC)
    (Qeq : Q + r = Y) (rLe : r ≤ X) (four2Le : four2 ≤ r + upperC + univC)
    (BLower : n / 16 ≤ (B : ℝ))
    (cLe : c ≤ u ^ 2 / (2 * (1 + 2 * g) * (3 * u + 2 * D)) / 16)
    (XLe : (upperC : ℝ) + (univC : ℝ) + emptyR ≤ cost)
    (costPaid : D * cost ≤ c / 2 * n) (targetPaid : target < c / 2 * n) :
    target ≤ u / 2 * (good13 : ℝ) - D * ((four13 : ℝ) + emptyR) ∨
      target ≤ u / 2 * (Q : ℝ) - D * ((four2 : ℝ) + emptyR) := by
  have S13R : (S13 : ℝ) ≤ (upperC : ℝ) + (univC : ℝ) := by exact_mod_cast S13le
  have DS := mul_le_mul_of_nonneg_left S13R DNonneg
  have one' : u / 2 * (X : ℝ) - D * ((upperC : ℝ) + (univC : ℝ)) ≤
      u / 2 * (good13 : ℝ) - D * (four13 : ℝ) := by linarith only [one, DS]
  have three' : u / 2 * ((B : ℝ) - 2 * ((X : ℝ) + g * (Y : ℝ))) - D * (X : ℝ) -
      D * ((upperC : ℝ) + (univC : ℝ)) ≤ u / 2 * (good13 : ℝ) - D * (four13 : ℝ) := by
    linarith only [three, DS]
  have QR : (Q : ℝ) + (r : ℝ) = (Y : ℝ) := by exact_mod_cast Qeq
  have fourR : (four2 : ℝ) ≤ (r : ℝ) + ((upperC : ℝ) + (univC : ℝ)) := by
    have : ((four2 : ℕ) : ℝ) ≤ ((r + upperC + univC : ℕ) : ℝ) := by exact_mod_cast four2Le
    push_cast at this
    linarith only [this]
  have two' : u / 2 * ((Y : ℝ) - (r : ℝ)) - D * (r : ℝ) - D * ((upperC : ℝ) + (univC : ℝ)) ≤
      u / 2 * (Q : ℝ) - D * (four2 : ℝ) := by
    have DF := mul_le_mul_of_nonneg_left fourR DNonneg
    have QY : (Y : ℝ) - (r : ℝ) = (Q : ℝ) := by linarith only [QR]
    rw [QY]
    linarith only [DF]
  have rR : (r : ℝ) ≤ (X : ℝ) := by exact_mod_cast rLe
  have best := C12ChoiceTwo.caseB_jOne_three_way u D g (B : ℝ) (X : ℝ) (Y : ℝ) (r : ℝ)
    ((upperC : ℝ) + (univC : ℝ)) (u / 2 * (good13 : ℝ) - D * (four13 : ℝ))
    (u / 2 * (Q : ℝ) - D * (four2 : ℝ)) uPos DNonneg gNonneg (Nat.cast_nonneg _) rR one' three' two'
  have kappaNonneg : 0 ≤ u ^ 2 / (2 * (1 + 2 * g) * (3 * u + 2 * D)) := by positivity
  rcases le_max_iff.mp best with first | second
  · left
    apply C12ChoiceTwo.caseB_J_pay D c n target _ _ (B : ℝ) ((upperC : ℝ) + (univC : ℝ) + emptyR)
      cost nPos kappaNonneg DNonneg _ BLower cLe XLe costPaid targetPaid
    linarith only [first]
  · right
    apply C12ChoiceTwo.caseB_J_pay D c n target _ _ (B : ℝ) ((upperC : ℝ) + (univC : ℝ) + emptyR)
      cost nPos kappaNonneg DNonneg _ BLower cLe XLe costPaid targetPaid
    linarith only [second]

/-- The Case B target of Proposition 12.11 with the lower no-weak export of
its Output. -/
def C12RecLargeCaseBProducerExport (d L Gamma : ℕ) (K : LayerSelectionConstants)
    (constants : CombinationConstants) (epsilonZero : ℝ) : Prop :=
  ∀ physical : Proposition325Parameters,
    physical.DimensionCompatible d → physical.L = L → physical.Gamma = Gamma →
    physical.epsilon < epsilonZero →
    ∀ (ell : PositiveCumulantLayerIndex physical.L) (source : InitialGainMolecule),
      SmallRootClauses (physical.fParameters ell) source →
      (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) →
      source.gain.ends.card < 8 * source.molecule.definition71Rho →
      ∀ (one : AtomLayer source.molecule.data.layers.bounds) (N : LabeledMolecule)
        (trace : ODeletionPrefix source.molecule.data N.data)
        (indices : ∀ layer : AtomLayer N.data.layers.bounds,
          (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ),
        q97ActualRecLargeUpperThinSource source.molecule N trace one physical.L physical.Gamma
          K indices →
        K.cSix⁻¹ ^ one.val * (K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) <
          C12ChoiceTwo.layerR source one →
        (∀ later : AtomLayer source.molecule.data.layers.bounds, one.val < later.val →
          (layerSelectionLayerRecollisions source.molecule.data.layers
            source.molecule.wellFormed.bondOrientation later : ℝ) ≤
            K.cSix⁻¹ * C12ChoiceTwo.layerR source one) →
        (let R := actualGlobalThinRefinement N.data N.wellFormed indices
         let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
         let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
         K.cFive⁻¹ * C12ChoiceTwo.layerR source one ≤
           (N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot bot) X : ℝ)) →
        ∀ (family : Family) (input : QualifiedSourceInput source family d physical.epsilon),
          ∃ output : Output constants.toConstants input,
            Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output

set_option maxHeartbeats 4000000 in
/-- **Case B of Proposition 12.11 with the lower no-weak export**, for every
threshold: no new leaf has a `{33B}` component. -/
theorem c12_recLarge_caseB_producer_export
    {d L Gamma : ℕ} {K : LayerSelectionConstants} {cTwo cThree cFour cEight : ℝ}
    (constants : CombinationConstants)
    (numeric : q97ActualSomeSelectedHalfNumeric d L Gamma K cTwo cThree cFour cEight constants)
    (caseBaseSixteen : 16 ≤ constants.caseBase)
    (fiveDebt : 8 * ((d : ℝ) + upsilon d / 2) ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (L : ℝ))) * K.cFive)
    (epsilonB : ℝ) :
    C12RecLargeCaseBProducerExport d L Gamma K constants epsilonB := by
  intro physical _compatible sameL sameGamma _small ell source clauses rootSmall gainSmall one N
    trace indices actual oneLower tail largeBottom family input
  subst sameL sameGamma
  classical
  -- Source facts.
  have layerRange : 1 ≤ ell.val ∧ ell.val ≤ physical.L := Finset.mem_Icc.mp ell.property
  have positiveLayers : 0 < physical.L := Nat.zero_lt_one.trans_le (layerRange.1.trans layerRange.2)
  have layerCap : source.molecule.data.layers.bounds.ellHi ≤ physical.L := by
    rw [clauses.highest]
    exact (physical.fParameters ell).ell_le_L
  have capsAll : ∀ layer, ∀ cluster : source.molecule.data.ExactLayerCluster layer,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed
        layer cluster ≤ (physical.Gamma : ℤ) :=
    fun layer cluster => ((clauses.carrier layer).2.2 cluster).2
  have rootLines : (source.molecule.data.layers.rootLineNumber : ℝ) <
      constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) := by
    have same : source.molecule.data.layers.rootLineNumber = rootCard source :=
      (Proposition97C12.rootCard_eq_rootLines_card source).symm
    rw [same]
    exact rootSmall
  have dimension : 1 ≤ d := by have := numeric.dimension; omega
  have sixPositive : 0 < K.cSix := zero_lt_one.trans_le K.one_le_cSix
  have tenPositive : 0 < K.cTen := zero_lt_one.trans_le K.one_le_cTen
  have rPos : 0 < C12ChoiceTwo.layerR source one := by
    have natural : 0 < source.molecule.definition71Rho := by omega
    have rhoPositive : (0 : ℝ) < (source.molecule.definition71Rho : ℝ) := by exact_mod_cast natural
    have positive : 0 < K.cSix⁻¹ ^ one.val * (K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ)) := by
      have := inv_pos.mpr sixPositive
      have := inv_pos.mpr tenPositive
      positivity
    exact positive.trans oneLower
  have gammaPositive : 1 ≤ (physical.fParameters ell).recollisionCap := by
    have credit := caseB_rank_credit (parameters := physical.fParameters ell) source one
      (capsAll one) (clauses.forests one)
    by_contra zero
    have isZero : (physical.fParameters ell).recollisionCap = 0 := by omega
    rw [isZero, zero_mul] at credit
    have rankZero : C12ChoiceTwo.layerR source one ≤ 0 := by
      change ((layerSelectionLayerRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation one : ℕ) : ℝ) ≤ 0
      exact_mod_cast credit
    exact (not_le_of_gt rPos) rankZero
  have logOne : (1 : ℝ) ≤ |Real.log physical.epsilon| := by
    have capOne : (1 : ℝ) ≤ (physical.A physical.L : ℝ) := by
      exact_mod_cast physical.A_positive physical.L le_rfl
    exact capOne.trans physical.A_terminal_cast_le_log
  have atomBound : N.data.incidence.atomCount ≤ source.molecule.data.incidence.atomCount := by
    simpa only [Identity.card] using
      Fintype.card_le_of_injective trace.retainedAtomEmbedding
        trace.retainedAtomEmbedding.injective
  -- The same selected owner word.
  have owner := c12_recLarge_same_selected_owner_word_of_forests
    (parameters := physical.fParameters ell) (family := family) (epsilon := physical.epsilon)
    source N trace clauses.noTwo one d physical.L K cEight constants input clauses.lowest layerCap
    clauses.clauseB clauses.forests gammaPositive numeric.eightTwo numeric.fiveThin
    numeric.sixGrowth numeric.sevenGrowth numeric.scale numeric.tenPower numeric.twelvePower
    numeric.rootConstants gainSmall rootLines oneLower tail indices actual
  rcases owner with smallBottom | ⟨thin, plus, _thinIndex, _botThin, thinPlus, plusIndex, _plusTop,
      _plusForest, _interval, countLower, rest⟩
  · exact absurd smallBottom (not_lt.mpr largeBottom)
  obtain ⟨_markedRun, T, _finalEmpty, _Tstart, _Tsteps, noB, no44, fourLeNz, nzPlusLt, quarter,
    _gainLower, _goodEq, _runFacts, rest⟩ := rest
  obtain ⟨_P, _Pstart, _Prem, _Psteps, _Pfour, _Pcount, _Pshapes, _PnoB, _Pno44, _PinY, _Prun,
    rest⟩ := rest
  have specialized := rest (caseBScaleData source.molecule.data.incidence d physical.epsilon
    physical.epsilon_positive) rfl
  obtain ⟨nativeEps, tree, _treeCases, _treeCertified, branchFacts, _programCases,
    _programCertified, _nativeFacts, cuttingPhase, _phaseCases, _phaseBound, _phaseCertified,
    _originalFacts, _assembledCard, assembledBound, leafFacts⟩ := specialized
  -- The objects of the owner word.
  let R := actualGlobalThinRefinement N.data N.wellFormed indices
  let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
  let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
  let A := R.atomsThinIcc bot plus
  let Y := N.data.incidence.p1211MarkedUnion A X
  let F := generalCutOutputData N.data N.wellFormed Y true
  let frame := c12RecLargeFrameWord source d N trace
  let oldF : Leaf frame := ⟨OperationTree.Branch.leaf, OperationTree.Branch.leaf⟩
  let originalD := caseBScaleData source.molecule.data.incidence d physical.epsilon
    physical.epsilon_positive
  let currentD := q1218_actual_prefix_splittingData trace originalD
  let nativeD := p1218_actual_output_splittingData N.data N.wellFormed Y true currentD
  let originalBase := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    input.full '' (input.support ∩ originalCell input frame oldF)
  let support : Set (Definition94Variables d F.incidence) :=
    (q1217ActualOutputState N.data N.wellFormed Y true d ∘ trace.stateTransport) '' originalBase
  let gain := q1217ActualOutputGain N.data N.wellFormed Y (inheritedGain frame oldF) true
  let ctx : GoodnessContext d F.incidence := ⟨nativeD.eps, support, F.links, F.layers⟩
  let actualT := q97ActualMarkedGeneralFreeTally N.data N.wellFormed R actual.empty
    actual.ordered bot plus X T
  let word : Word source d :=
    leafPhaseWord input (c12RecLargeFrameWord source d N trace) (fun _ => cuttingPhase)
  -- Common bounds.
  have full : N.data.IsFull := actual.full
  have noTwoN : N.data.incidence.NoTwoOvSegments := q1218_actual_prefix_noTwo trace clauses.noTwo
  have lowestN : N.data.layers.bounds.ellLo = 1 := by
    rw [← trace.bounds_eq]
    exact clauses.lowest
  have highestN : N.data.layers.bounds.ellHi ≤ physical.L := by
    rw [← trace.bounds_eq]
    exact layerCap
  let upperN : ℕ := ∑ layer : AtomLayer N.data.layers.bounds,
    if one.val < layer.val then
      layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer else 0
  have upperBound : (upperN : ℝ) ≤ (physical.L : ℝ) * (K.cSix⁻¹ * C12ChoiceTwo.layerR source one) := by
    have same := caseB_upper_rank source.molecule N trace clauses.forests one
    change ((∑ layer : AtomLayer N.data.layers.bounds,
      if one.val < layer.val then
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer
      else 0 : ℕ) : ℝ) ≤ _
    rw [same]
    exact caseB_upper_sum_le source one physical.L K clauses.lowest layerCap tail
  have depthLe := C12ChoiceTwo.caseB_depth_le N.data.layers.bounds physical.L physical.Gamma
    lowestN highestN (AtomLayer.cast trace.bounds_eq one) thin plus thinPlus plusIndex
  obtain ⟨nPos, fiveRate, costPaid, targetPaid⟩ := C12ChoiceTwo.caseB_common source d physical.L
    physical.Gamma positiveLayers K cEight constants layerCap numeric.eightTwo numeric.sixGrowth
    numeric.sevenGrowth numeric.scale numeric.tenPower numeric.twelvePower fiveDebt
    numeric.rootConstants numeric.thirteen gainSmall rootLines one oneLower
    (N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot thin) X : ℝ)
    (p1211ThinDepth N.data.layers.bounds physical.Gamma bot thin) depthLe countLower
    trace.stepCount upperN actual.tailBudget upperBound
  obtain ⟨_cPos, cG, cJOne, cJUp⟩ := C12ChoiceTwo.caseB_rates d physical.L physical.Gamma
    positiveLayers
  have emptyBudget := q97_actual_prefix_component_empty_budget_of_source_clauses source
    clauses.clauseB clauses.lifespans trace
  have uPos : 0 < upsilon d := upsilon_pos d
  have dNonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have gNonneg : (0 : ℝ) ≤ (physical.Gamma : ℝ) := Nat.cast_nonneg _
  have fullComponents : ∀ S : Finset N.data.incidence.Atom,
      (Finset.univ.filter (fun c : N.data.incidence.BondComponent Finset.univ =>
        (∀ a ∈ N.data.incidence.toyBondComponentAtoms Finset.univ c,
          N.data.incidence.degreeIn Finset.univ a = 4) ∧
        N.data.incidence.toyBondComponentAtoms Finset.univ c ⊆ S)).card ≤
        N.data.incidence.bondComponentNumber Finset.univ := by
    intro S
    have subset := Finset.card_le_card (Finset.filter_subset (fun c : N.data.incidence.BondComponent Finset.univ =>
      (∀ a ∈ N.data.incidence.toyBondComponentAtoms Finset.univ c,
        N.data.incidence.degreeIn Finset.univ a = 4) ∧
      N.data.incidence.toyBondComponentAtoms Finset.univ c ⊆ S) Finset.univ)
    simpa only [Finset.card_univ, N.data.incidence.def128_card_bondComponent] using subset
  -- The upper layers above `ℓ1` and their components.
  have upperLayers := caseB_upper_layer_thin source.molecule N trace one physical.L physical.Gamma
    K indices actual
  have upperBudget := c12_recLarge_above_thin_component_budget
    (parameters := physical.fParameters ell) source.molecule N clauses.clauseB clauses.forests
    trace one physical.L K indices actual bot
  dsimp only at upperBudget
  rw [← upperLayers] at upperBudget
  refine c12_caseB_output_export_of_plans constants input word
    (2 ^ (Finset.univ : Finset N.data.incidence.Atom).card) ?_ ?_
  · intro prior
    obtain ⟨_targetEq, _traceEq, priorLegal, _cellEq, native, _nativeLegal, _cellsEq,
      _restrictionEq, imageEq, refined, runEq, steps, valid, nativeMol, parentMol, _takes,
      _gets⟩ := leafFacts prior
    obtain ⟨_bLegal, _sound, _restrSub, elementary, fourEq, countLe, _ownerFamily, origins,
      _index, _charged, _gainLe, J, Jcard, _Jimage, evidence, apart, _layersGe, _Jsplit,
      _Jdisjoint, _JcardSum, Jhalf, _J1layers, _Juplayers⟩ := branchFacts refined
    let output := refined.run ⟨q1217TallyComponents actualT, support⟩
    let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
    let positions := q1217ActualRefinementGoodPositions gain ctx output
    let bad := q1217FinalBadIndices F gain outputCtx output.molecule
    have countLe' : T.toproposition1217Run.thirtyThreeACount ≤ positions.card + bad.card := countLe
    have imageSame : q1217ActualOutputState N.data N.wellFormed Y true d ''
        (goodnessContext input word prior).restriction = output.restriction :=
      imageEq.trans (congrArg OperationTree.State.restriction runEq)
    have boundOne : 1 ≤ 2 ^ (Finset.univ : Finset N.data.incidence.Atom).card :=
      Nat.one_le_two_pow
    have emptyReal : (N.data.incidence.bondComponentNumber Finset.univ : ℝ) +
        (GoodnessContext.emptyEndCount N.data.incidence : ℝ) ≤
        (source.molecule.data.layers.rootLineNumber : ℝ) + (trace.stepCount : ℝ) := by
      exact_mod_cast emptyBudget
    by_cases caseG : T.toproposition1217Run.thirtyThreeACount ≤ 2 * positions.card
    · -- Continue after the kept history with the complement of `Y`.
      obtain ⟨Tc, _TcStart, _TcNoB, _TcNo44, _TcStepShapes, TcShapes, _TcFourRead, TcFour,
        TcRun⟩ := c12_band_complement_tally N.data N.wellFormed full noTwoN R actual.empty
          actual.ordered bot plus Y (N.data.incidence.p1211_markedUnion_subset A X)
          (N.data.incidence.p1211_markedUnion_closed A X)
      let e := outputAtomEmbedding N.data N.wellFormed Y true
      let parentPiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
        (CutComponent.remainderOf N.data.incidence (Finset.univ \ (Y \ sa.1.map e))).piece
          (sa.2.map e)
      obtain ⟨_tcCut, _tcOne, TcLegal, TcRunEq⟩ := TcRun d (steps.map parentPiece) Set.univ
      have parentSame := parentMol.trans (congrArg (fun p => List.append p
          (CutMolecule.optional (CutComponent.remainderOf N.data.incidence (Finset.univ \ Y))))
        (caseB_parent_image N.data N.wellFormed Y steps))
      obtain ⟨prefixShapes, goodReflect, _⟩ := c12_recLarge_same_owner_history_good_readback
        input word prior R actual.empty actual.ordered bot plus X T noB no44 output origins
        elementary steps (fun sa h => (valid sa h).1) nativeMol parentSame imageSame
      have lengthSame : output.molecule.length = (steps.map parentPiece).length := by
        have := congrArg List.length nativeMol
        rw [List.length_map] at this
        rw [List.length_map]
        exact this
      have goodPos : ∀ i ∈ positions, i < (steps.map parentPiece).length ∧
          ∃ Z, (outputMolecule word prior)[i]? = some Z ∧
            InitialGainGoodness.Component.IsGood (inheritedGain word prior)
              (goodnessContext input word prior) ((outputMolecule word prior).take i) Z := by
        intro i member
        have unfolded := Finset.mem_filter.mp member
        obtain ⟨Z, atZ, goodZ⟩ := unfolded.2
        refine ⟨?_, goodReflect i Z atZ goodZ⟩
        rw [← lengthSame]
        exact Finset.mem_range.mp unfolded.1
      have prefixClassified : ∀ i Xc, i < (steps.map parentPiece).length →
          (outputMolecule word prior)[i]? = some Xc →
            InitialGainGoodness.Component.IsGood (inheritedGain word prior)
                (goodnessContext input word prior) ((outputMolecule word prior).take i) Xc ∨
              InitialGainGoodness.Component.IsNormal (inheritedGain word prior)
                (goodnessContext input word prior) ((outputMolecule word prior).take i) Xc ∨
              GoodnessContext.IsBad Xc := by
        intro i Xc inside atX
        have inside' : i < output.molecule.length := by
          rw [lengthSame]
          exact inside
        obtain ⟨origZ, atOrig, classifiedOrig⟩ := prefixShapes i (output.molecule[i]'inside')
          (List.getElem?_eq_getElem inside')
        rw [atX] at atOrig
        obtain rfl := Option.some.inj atOrig
        exact classifiedOrig
      have nativeFour : GoodnessContext.fourCount (steps.map
          (fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
            (CutComponent.remainderOf F.incidence sa.1).piece sa.2)) = T.fourCount := by
        rw [← nativeMol]
        exact fourEq
      have prefixFour : GoodnessContext.fourCount (steps.map parentPiece) = T.fourCount :=
        (c12_recLarge_same_owner_optional_complement_bad_bound input word prior Y steps T.fourCount
          (fun sa h => (valid sa h).1) nativeFour parentMol).1
      have goodLower : (N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot thin) X : ℝ) / 8 ≤
          (positions.card : ℝ) := by
        have caseGReal : (T.toproposition1217Run.thirtyThreeACount : ℝ) ≤
            2 * (positions.card : ℝ) := by exact_mod_cast caseG
        linarith only [quarter, caseGReal]
      have fourYLe : (GoodnessContext.fourCount (steps.map parentPiece) : ℝ) ≤
          K.cFive⁻¹ * (N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot thin) X : ℝ) := by
        rw [prefixFour]
        linarith only [fourLeNz, nzPlusLt]
      have fourCLe : (Tc.fourCount : ℝ) ≤
          (N.data.incidence.bondComponentNumber (R.atomsThinIoi plus) : ℝ) +
            (N.data.incidence.bondComponentNumber Finset.univ : ℝ) := by
        have := TcFour.trans (Nat.add_le_add_left (fullComponents (Finset.univ \ Y)) _)
        exact_mod_cast this
      have plusBudget := c12_recLarge_above_thin_component_budget
        (parameters := physical.fParameters ell) source.molecule N clauses.clauseB clauses.forests
        trace one physical.L K indices actual plus
      have UcLe : (N.data.incidence.bondComponentNumber (R.atomsThinIoi plus) : ℝ) ≤
          (source.molecule.data.layers.rootLineNumber : ℝ) + 2 * (trace.stepCount : ℝ) +
            2 * ((physical.Gamma : ℝ) + 1) * (upperN : ℝ) := by
        have cast : ((N.data.incidence.bondComponentNumber (R.atomsThinIoi plus) : ℕ) : ℝ) ≤
            ((source.molecule.data.layers.rootLineNumber + 2 * trace.stepCount +
              2 * ((physical.Gamma + 1) * upperN) : ℕ) : ℝ) := by exact_mod_cast plusBudget
        push_cast at cast
        linarith only [cast]
      have pay := C12ChoiceTwo.caseB_G_pay (upsilon d) (d : ℝ) _ _ _ (positions.card : ℝ)
        (GoodnessContext.fourCount (steps.map parentPiece) : ℝ) (Tc.fourCount : ℝ)
        (GoodnessContext.emptyEndCount N.data.incidence : ℝ) K.cFive⁻¹
        (N.data.incidence.bondComponentNumber (R.atomsThinIoi plus) : ℝ)
        (N.data.incidence.bondComponentNumber Finset.univ : ℝ)
        (source.molecule.data.layers.rootLineNumber : ℝ) (trace.stepCount : ℝ) (upperN : ℝ)
        (physical.Gamma : ℝ) uPos dNonneg nPos goodLower fourYLe fourCLe UcLe emptyReal fiveRate
        cG costPaid targetPaid
      have regularN : N.data.incidence.IsRegular := N.data.incidence.isRegular_of_isFull full
      have inventory := c12_recLarge_same_owner_exceptional_inventory N.data N.wellFormed regularN
        R actual.empty actual.ordered bot plus X T noB no44 output.molecule origins
      have nativeMol' : output.molecule = steps.map
          (fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
            (CutComponent.remainderOf F.incidence sa.1).piece sa.2) := nativeMol
      have prefixNoB : ∀ Z ∈ steps.map parentPiece, ¬ Z.IsThirtyThreeB := by
        intro Z member
        obtain ⟨sa, saIn, rfl⟩ := List.mem_map.mp member
        have nativeIn : (CutComponent.remainderOf F.incidence sa.1).piece sa.2 ∈ output.molecule := by
          rw [nativeMol']
          exact List.mem_map.mpr ⟨sa, saIn, rfl⟩
        obtain ⟨notB, not44⟩ := inventory _ nativeIn
        have shape := caseB_parent_shape N.data N.wellFormed regularN Y sa.1 sa.2 (valid sa saIn).1
          (elementary _ nativeIn) notB not44
        have one : sa.1.map e = sa.1.image
            (fun a : F.incidence.Atom => (generalCutOutputAtomEquiv N.data N.wellFormed Y true a).val) := by
          rw [Finset.map_eq_image]
          rfl
        have two : sa.2.map e = sa.2.image
            (fun a : F.incidence.Atom => (generalCutOutputAtomEquiv N.data N.wellFormed Y true a).val) := by
          rw [Finset.map_eq_image]
          rfl
        change ¬ ((CutComponent.remainderOf N.data.incidence (Finset.univ \ (Y \ sa.1.map e))).piece
          (sa.2.map e)).IsThirtyThreeB
        rw [one, two]
        exact c12_not_thirtyThreeB_of_shape shape
      exact ⟨_, c12_caseB_continued_plan_good_noB constants input word prior dimension priorLegal
        (steps.map parentPiece) (Finset.univ \ Y) parentMol Tc TcShapes TcLegal TcRunEq positions
        goodPos prefixClassified prefixNoB pay _ boundOne⟩
    · have smallGood : 2 * positions.card < T.toproposition1217Run.thirtyThreeACount :=
        not_le.mp caseG
      have supportNonempty : (goodnessContext input word prior).restriction.Nonempty := by
        by_contra blank
        rw [Set.not_nonempty_iff_eq_empty] at blank
        have outputBlank : output.restriction = ∅ := by
          rw [← imageSame, blank]
          exact Set.image_empty _
        have badEmpty : bad = ∅ := q97_actual_empty_support_final_bad_eq_empty
          (generalCutOutputData_wellFormed N.data N.wellFormed Y true) gain outputCtx outputBlank
          output.molecule
        rw [badEmpty, Finset.card_empty] at countLe'
        omega
      have Jcard' : J.card = bad.card := Jcard
      have Jlarge : T.toproposition1217Run.thirtyThreeACount < 2 * J.card := by omega
      have insideCell : (goodnessContext input word prior).restriction ⊆
          (q1217ActualOutputState N.data N.wellFormed Y true d) ⁻¹' output.restriction := by
        intro z zIn
        change q1217ActualOutputState N.data N.wellFormed Y true d z ∈ output.restriction
        rw [← imageSame]
        exact Set.mem_image_of_mem _ zIn
      have upperCost : (N.data.incidence.bondComponentNumber (Finset.univ.filter
          (fun a : N.data.incidence.Atom =>
            (AtomLayer.cast trace.bounds_eq one).1 < (N.data.layers.atomLayer a).1)) : ℝ) +
          (N.data.incidence.bondComponentNumber Finset.univ : ℝ) +
            (GoodnessContext.emptyEndCount N.data.incidence : ℝ) ≤
          2 * (source.molecule.data.layers.rootLineNumber : ℝ) + 3 * (trace.stepCount : ℝ) +
            2 * ((physical.Gamma : ℝ) + 1) * (upperN : ℝ) := by
        have cast : ((N.data.incidence.bondComponentNumber (Finset.univ.filter
            (fun a : N.data.incidence.Atom =>
              (AtomLayer.cast trace.bounds_eq one).1 < (N.data.layers.atomLayer a).1)) : ℕ) : ℝ) ≤
            ((source.molecule.data.layers.rootLineNumber + 2 * trace.stepCount +
              2 * ((physical.Gamma + 1) * upperN) : ℕ) : ℝ) := by exact_mod_cast upperBudget
        push_cast at cast
        linarith only [cast, emptyReal]
      rcases Jhalf with jOne | jUp
      · -- `J_1` carries half of `J`: the better of Choices 1/3 and Choice 2.
        have J1Nonempty : (J.filter (fun pr =>
            (N.data.layers.atomLayer pr.1).val = one.val)).Nonempty :=
          Finset.card_pos.mp (by omega)
        have BLower : (N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot thin) X : ℝ) / 16 ≤
            ((J.filter (fun pr => (N.data.layers.atomLayer pr.1).val = one.val)).card : ℝ) := by
          have natural : T.toproposition1217Run.thirtyThreeACount <
              4 * (J.filter (fun pr => (N.data.layers.atomLayer pr.1).val = one.val)).card := by
            omega
          have real : (T.toproposition1217Run.thirtyThreeACount : ℝ) ≤
              4 * ((J.filter (fun pr => (N.data.layers.atomLayer pr.1).val = one.val)).card : ℝ) := by
            exact_mod_cast natural.le
          linarith only [quarter, real]
        have inside : (goodnessContext input word prior).restriction ⊆
            (trace.stateTransport '' originalBase) ∩
              (q1217ActualOutputState N.data N.wellFormed Y true d) ⁻¹' output.restriction := by
          intro z zIn
          refine ⟨?_, insideCell zIn⟩
          obtain ⟨y, ⟨x, ⟨xs, _⟩, rfl⟩, rfl⟩ := zIn
          refine ⟨definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x,
            ⟨x, ⟨xs, Set.mem_univ _, Set.mem_univ _⟩, rfl⟩, ?_⟩
          simp only [stageMap, MeasurableEquiv.apply_symm_apply]
          rfl
        obtain ⟨selected, ownerMap, T13, injOn, ownerLines, pairs, T13start, T13classified,
          T13noB, choiceOne, choiceThree⟩ := c12_recLarge_jOne_choice13_completion_noB
            (parameters := physical.fParameters ell) clauses.noTwo clauses.forests input N trace one
            (capsAll one) Y originalD rfl actualT tree refined J evidence apart
            (goodnessContext input word prior).restriction inside
            (q97_actual_leaf_segment_constant input word prior) supportNonempty J1Nonempty
            (inheritedGain word prior)
        obtain ⟨r2, C2, r2Le, Qcard, C2four⟩ := c12_recLarge_jOne_choice_two_chain input N trace one
          clauses.noTwo (clauses.forests one) selected ownerMap injOn ownerLines
          (fun c hc => by
            obtain ⟨pr, _, h1, _⟩ := pairs c hc
            exact ⟨pr.1, h1⟩)
        have S13le := Nat.add_le_add_left (fullComponents (Finset.univ \ selected.biUnion
          (fun c => N.data.incidence.componentOfClass
            (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq one)) c)))
          (N.data.incidence.bondComponentNumber (Finset.univ.filter
            (fun a : N.data.incidence.Atom =>
              (AtomLayer.cast trace.bounds_eq one).1 < (N.data.layers.atomLayer a).1)))
        rcases caseB_jOne_choose (upsilon d) (d : ℝ) _ _ _ _
            (GoodnessContext.emptyEndCount N.data.incidence : ℝ) _ _ _ _ _ _ _ _ _ _ _ _
            uPos dNonneg gNonneg nPos choiceOne choiceThree S13le Qcard r2Le
            (by omega) BLower cJOne upperCost costPaid targetPaid with pay13 | pay2
        · exact ⟨_, c12_caseB_tally_plan_good_noB constants input word prior dimension T13 T13start
            T13classified T13noB pay13 _ boundOne⟩
        · obtain ⟨pr, prMember⟩ := J1Nonempty
          exact ⟨_, c12_caseB_chain_plan_good_noB constants input word prior dimension C2
            ⟨pr.1, Finset.mem_univ _⟩ pay2 _ le_rfl⟩
      · -- `J_up` carries half of `J`: its Choice13 completion.
        have JupNonempty : (J.filter (fun pr =>
            one.val < (N.data.layers.atomLayer pr.1).val)).Nonempty :=
          Finset.card_pos.mp (by omega)
        have BLower : (N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot thin) X : ℝ) / 16 ≤
            ((J.filter (fun pr => one.val < (N.data.layers.atomLayer pr.1).val)).card : ℝ) := by
          have natural : T.toproposition1217Run.thirtyThreeACount <
              4 * (J.filter (fun pr => one.val < (N.data.layers.atomLayer pr.1).val)).card := by
            omega
          have real : (T.toproposition1217Run.thirtyThreeACount : ℝ) ≤
              4 * ((J.filter (fun pr => one.val < (N.data.layers.atomLayer pr.1).val)).card : ℝ) := by
            exact_mod_cast natural.le
          linarith only [quarter, real]
        have aboveUp : ∀ pr ∈ J.filter (fun pr => one.val < (N.data.layers.atomLayer pr.1).val),
            one.val < (N.data.layers.atomLayer pr.1).val :=
          fun pr member => (Finset.mem_filter.mp member).2
        have evidenceUp : ∀ pr ∈ J.filter (fun pr => one.val < (N.data.layers.atomLayer pr.1).val),
            N.data.incidence.ActualUniformStrongPairPorts currentD
              (goodnessContext input word prior).restriction pr.1 pr.2 ∧
            N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 := by
          intro pr member
          have read := evidence pr (Finset.mem_filter.mp member).1
          exact ⟨c12_actualUniformStrongPairPorts_mono insideCell read.2.2.2.2, read.2.2.2.1⟩
        have apartUp : ∀ pr ∈ J.filter (fun pr => one.val < (N.data.layers.atomLayer pr.1).val),
            ∀ other ∈ J.filter (fun pr => one.val < (N.data.layers.atomLayer pr.1).val),
              pr ≠ other → Disjoint (pairAtoms pr) (pairAtoms other) :=
          fun pr member other otherMember ne =>
            apart pr (Finset.mem_filter.mp member).1 other (Finset.mem_filter.mp otherMember).1 ne
        rcases c12_recLarge_jUp_completion_noB (parameters := physical.fParameters ell) source N trace
            clauses.clauseB clauses.forests clauses.lifespans capsAll one physical.L K indices actual
            clauses.lowest layerCap noTwoN currentD (goodnessContext input word prior).restriction
            (q97_actual_leaf_segment_constant input word prior) _ JupNonempty aboveUp evidenceUp
            apartUp (inheritedGain word prior) with
            blank | ⟨Tup, TupStart, TupClassified, TupNoB, TupBound⟩
        · exact absurd blank supportNonempty.ne_empty
        · have kappaNonneg : 0 ≤ upsilon d ^ 2 /
              (8 * (upsilon d * ((physical.Gamma : ℝ) + 1) + (d : ℝ)) * (physical.L : ℝ)) := by
            positivity
          have pay := C12ChoiceTwo.caseB_J_pay (d : ℝ) _ _ _ _ _ _ _ _ nPos kappaNonneg dNonneg
            TupBound BLower cJUp le_rfl costPaid targetPaid
          exact ⟨_, c12_caseB_tally_plan_good_noB constants input word prior dimension Tup TupStart
            TupClassified TupNoB pay _ boundOne⟩
  · have univCard : (Finset.univ : Finset N.data.incidence.Atom).card = N.data.incidence.atomCount := by
      simp only [Finset.card_univ, Identity.card]
    rw [univCard]
    exact caseB_leaf_count caseBaseSixteen (zero_le_one.trans constants.cStar_one) logOne
      assembledBound atomBound source.definition71Rho

/-- **Case B of Proposition 12.11**, for every threshold. -/
theorem c12_recLarge_caseB_producer
    {d L Gamma : ℕ} {K : LayerSelectionConstants} {cTwo cThree cFour cEight : ℝ}
    (constants : CombinationConstants)
    (numeric : q97ActualSomeSelectedHalfNumeric d L Gamma K cTwo cThree cFour cEight constants)
    (caseBaseSixteen : 16 ≤ constants.caseBase)
    (fiveDebt : 8 * ((d : ℝ) + upsilon d / 2) ≤
      (upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ))) /
        (160 * (L : ℝ))) * K.cFive)
    (epsilonB : ℝ) :
    C12RecLargeCaseBProducer d L Gamma K constants epsilonB := by
  intro physical compatible sameL sameGamma small ell source clauses rootSmall gainSmall one N
    trace indices actual oneLower tail largeBottom family input
  obtain ⟨output, _export⟩ := c12_recLarge_caseB_producer_export constants numeric caseBaseSixteen
    fiveDebt epsilonB physical compatible sameL sameGamma small ell source clauses rootSmall
    gainSmall one N trace indices actual oneLower tail largeBottom family input
  exact ⟨output⟩

end

end Boltzmann.HardSphere.Proposition97Qualified
