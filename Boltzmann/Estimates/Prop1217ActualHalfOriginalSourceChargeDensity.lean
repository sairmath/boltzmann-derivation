module

public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Estimates.Prop1217ActualHalfOriginalSourceChargeTally
public import Boltzmann.Estimates.Prop1217ActualHalfNoneExceptionLoss
public import Boltzmann.Estimates.Prop1213ActualHalfSelectorDensity
public import Boltzmann.Estimates.Prop1218ActualPrefixNoTwo
public import Boltzmann.Estimates.ActualOriginalLinkEndpoints

/-!
# Original-source density on the same corrected half tally

The completed original-layer factorization pays its own deletion count.
Original auxiliary forests preserve total recollisions and bare rho on the
same prefix. The original reduction therefore absorbs the actual next
avoidance and prefix-step debts. Select the source-charge tally once,
before every dimension and physical state, and retain its literal inherited
gain, links, Four regions and allowed shapes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem sourceDensityCastTrans {first middle last : LayerBounds}
    (before : first = middle) (after : middle = last) (layer : AtomLayer first) :
    AtomLayer.cast after (AtomLayer.cast before layer) =
      AtomLayer.cast (before.trans after) layer := by
  apply Subtype.ext
  simp only [AtomLayer.val_cast]

private theorem sourceDensityCompletedCount {bounds : LayerBounds}
    (layers : List (AtomLayer bounds)) :
    ∀ {source target : MoleculeData} (trace : ODeletionPrefix source target)
      (boundsEq : bounds = source.layers.bounds),
      trace.IsCompletedOriginalLayerRefinement boundsEq layers → layers.Nodup →
      (trace.stepCount : ℤ) ≤
        (layers.map fun layer => source.incidence.recollisionNumber
          trace.source_wellFormed.bondOrientation
          (source.layers.atomsAt (AtomLayer.cast boundsEq layer))).sum := by
  induction layers with
  | nil =>
      intro source target trace boundsEq completed _
      change trace.stepCount = 0 at completed
      rw [completed]
      change (0 : ℤ) ≤ 0
      exact le_rfl
  | cons layer layers ih =>
      intro source target trace boundsEq completed nodup
      obtain ⟨middle, block, rest, factorization, refines, _terminal, restCompleted⟩ := completed
      subst trace
      let currentLayer := AtomLayer.cast boundsEq layer
      have firstBound := block.stepCount_le_original_layer_recollision currentLayer refines
      have restBound := ih rest (boundsEq.trans block.bounds_eq) restCompleted
        (List.nodup_cons.mp nodup).2
      have tailRanks : ∀ query ∈ layers,
          middle.incidence.recollisionNumber rest.source_wellFormed.bondOrientation
              (middle.layers.atomsAt (AtomLayer.cast (boundsEq.trans block.bounds_eq) query)) =
            source.incidence.recollisionNumber block.source_wellFormed.bondOrientation
              (source.layers.atomsAt (AtomLayer.cast boundsEq query)) := by
        intro query member
        have distinct : currentLayer ≠ AtomLayer.cast boundsEq query := by
          intro equal
          have same : layer = query := by
            apply Subtype.ext
            simpa only [currentLayer, AtomLayer.val_cast] using congrArg Subtype.val equal
          exact (List.nodup_cons.mp nodup).1 (same.symm ▸ member)
        have preserved := block.original_layer_recollisionNumber_eq_of_refining_ne
          currentLayer (AtomLayer.cast boundsEq query) refines distinct
        simpa only [sourceDensityCastTrans] using preserved
      have sumSame :
          (layers.map fun query => middle.incidence.recollisionNumber
            rest.source_wellFormed.bondOrientation
            (middle.layers.atomsAt (AtomLayer.cast (boundsEq.trans block.bounds_eq) query))).sum =
          (layers.map fun query => source.incidence.recollisionNumber
            block.source_wellFormed.bondOrientation
            (source.layers.atomsAt (AtomLayer.cast boundsEq query))).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        exact tailRanks
      rw [sumSame] at restBound
      rw [ODeletionPrefix.stepCount_append, Nat.cast_add]
      have combined := add_le_add firstBound restBound
      simpa only [List.map_cons, List.sum_cons, currentLayer] using combined

private theorem sourceDensityStepsLeTotal (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl chosen.toList) :
    trace.stepCount ≤ layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation := by
  have count := sourceDensityCompletedCount chosen.toList trace rfl completed (Finset.nodup_toList _)
  have selected : (trace.stepCount : ℤ) ≤
      ∑ layer ∈ chosen, M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
        (M.data.layers.atomsAt layer) := by
    simpa only [Finset.sum_map_toList, AtomLayer.cast_rfl] using count
  have bounded : (∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)) ≤
      ∑ layer : AtomLayer M.data.layers.bounds,
        M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ chosen)
      (fun layer _ _ => M.data.incidence.recollisionNumber_nonneg M.wellFormed.bondOrientation _)
  have total : (∑ layer : AtomLayer M.data.layers.bounds,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)) =
      (layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation : ℤ) := by
    unfold layerSelectionTotalRecollisions layerSelectionLayerRecollisions
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro layer _
    exact M.data.incidence.recollisionNumber_eq_natCast_toNat M.wellFormed.bondOrientation _
  exact_mod_cast selected.trans (bounded.trans_eq total)

/-- Select the SAME actual source-charge tally before the strong five/six
hierarchy. Keep the unconditional retained-source count and the independent
raw near bound; absorb the real debts only under the numerical conditions. -/
theorem q1217_actual_half_none_uniform_original_source_charge_packet_of_clauses
    (source : InitialGainMolecule) (full : source.molecule.data.IsFull)
    (originalLowest : source.molecule.data.layers.bounds.ellLo = 1)
    (L : ℕ) (layerCap : source.molecule.data.layers.bounds.ellHi ≤ L)
    (clauseB : ∀ layer,
      source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (forests : ∀ layer,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (lowerD : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      layer.val < source.molecule.data.layers.bounds.ellHi →
        source.gain.Definition320ClauseDAt source.molecule.wellFormed layer)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (loopless : source.molecule.data.LinksLoopless)
    (degree : source.molecule.data.AtMostTwoLinksPerEnd) (gamma : ℕ)
    (target : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data target.data)
    (chosen : Finset (AtomLayer source.molecule.data.layers.bounds))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl chosen.toList)
    (R : target.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, target.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (cap : ∀ atom, R.index atom ≤ gamma + 1)
    {K : LayerSelectionConstants}
    (upper : q1213OriginalHalfUpper target R gamma K)
    (lower : q1213OriginalHalfLower upper) (absent : lower.zetaD = none)
    (forestUpper : target.data.incidence.IsForestIn target.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin upper.zetaU))
    (reduction : q1213OriginalReduction source.molecule K)
    (sixTwo : 2 ≤ K.cSix)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤
      K.cSix⁻¹ ^ (gamma + 2))
    (cEight : ℝ) (scale : 4 * K.cSeven ^ L * K.cSix ^ (gamma + 1) *
      K.cFive ^ (L * (gamma + 2)) ≤ cEight) :
    let Y := proposition1213Y R target.wellFormed.linePathWellFormed.bondOrientation
      (q1213BoundaryLines target upper.boundary) upper.lineSet none upper.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin target.data.layers.bounds) upper.zetaU
    let free := generalCutOutputData target.data target.wellFormed A true
    let gain := q1217ActualOutputGain target.data target.wellFormed A
      (q1218ActualInitialGain trace source.gain) true
    let currentLowest : target.data.layers.bounds.ellLo = 1 := by
      rw [← trace.bounds_eq]
      exact originalLowest
    let closed : ∀ {ancestor descendant : target.data.incidence.Atom}, ancestor ∈ A →
        target.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
      q1217_actual_half_band_descendant_closed target.data R empty ordered upper.zetaU
    let atoms := generalCutOutputAtomEquiv target.data target.wellFormed A true
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let view := q1215_actual_output_thin_refinement target.data target.wellFormed A true R
    let entry := Finset.univ \ (view.atomsThinIio upper.zetaU \ nativeY)
    ∃ T : free.incidence.proposition1217Tally,
      T.start = Finset.univ ∧
      T.fourCount ≤ target.data.incidence.bondComponentNumber (R.atomsThinIio upper.zetaU \ Y) +
        target.data.incidence.bondComponentNumber (R.atomsAtThin upper.zetaU) ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsTwo sa.1 sa.2 ∨ free.incidence.PieceIsThree sa.1 sa.2 ∨
        free.incidence.PieceIsFour sa.1 sa.2 ∨ free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ (d : ℕ) (D : target.data.incidence.SplittingData d),
        let nativeD := p1218_actual_output_splittingData target.data target.wellFormed A true D
        let inherited := q1217_inherited_link_splittingData nativeD free.links
        let actual := q1217_actual_tally_splittingData inherited T
        (q1217HalfNoneRetained upper).card ≤
          20 * T.steps.countP (fun sa => decide (InitialGainGoodness.Piece.IsGood gain actual sa.1 sa.2 ∨
            free.incidence.PieceIsThirtyThreeA sa.1 sa.2)) +
          2 * q1213BoundaryUShift target R upper.boundary upper.layerOne (upper.thinIndex + 1) +
          4 * trace.stepCount) ∧
      (∀ (_five : 2 * K.cFive⁻¹ ≤ 1) (_six : 32 ≤ K.cSix),
        ∀ (d : ℕ) (D : target.data.incidence.SplittingData d),
          let nativeD := p1218_actual_output_splittingData target.data target.wellFormed A true D
          let inherited := q1217_inherited_link_splittingData nativeD free.links
          let actual := q1217_actual_tally_splittingData inherited T
          let count := T.steps.countP (fun sa => decide (InitialGainGoodness.Piece.IsGood gain actual sa.1 sa.2 ∨
            free.incidence.PieceIsThirtyThreeA sa.1 sa.2))
          (lower.rhoThird : ℝ) / 80 ≤ (count : ℝ) ∧
            cEight⁻¹ * (source.molecule.definition71Rho : ℝ) / 80 ≤ (count : ℝ)) ∧
      ∀ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet target)),
        ∀ (d : ℕ) (D : target.data.incidence.SplittingData d)
          (presentations : target.data.incidence.Definition73AtomBranchPresentationFamily)
          (_contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
            (presentations atom).definition73RegularContactStateSet D.eps),
          let nativeD := p1218_actual_output_splittingData target.data target.wellFormed A true D
          (q1217ActualSupportedNearEdges target currentLowest A closed candidate entry D).card ≤
            8 * T.steps.countP (fun sa => decide
              (free.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData nativeD T) ∨
                free.incidence.PieceIsThirtyThreeA sa.1 sa.2)) := by
  intro Y A free gain _currentLowest _closed _atoms _nativeY _view _entry
  have currentFull : target.data.IsFull := trace.target_isFull full
  have regular : target.data.incidence.IsRegular := target.data.incidence.isRegular_of_isFull currentFull
  have noTwo := q1218_actual_prefix_noTwo trace sourceNoTwo
  have qualification := q1217_actual_prefix_original_link_qualification trace loopless degree
  obtain ⟨T, whole, four, shapes, counts, rawNear⟩ :=
    q1217_actual_half_none_uniform_original_source_charge_tally_and_near source target originalLowest
      clauseB forests lowerD
      trace regular noTwo currentFull qualification.1 qualification.2 R empty ordered cap upper forestUpper
  refine ⟨T, whole, four, shapes, counts, ?_, rawNear⟩
  intro five six
  have steps := sourceDensityStepsLeTotal source.molecule target trace chosen completed
  have totalSame := q1213_actual_prefix_total_recollisions_eq source.molecule target trace forests
  have rhoSame := q1213_actual_prefix_original_rho source.molecule target trace forests
  have targetReduction : q1213OriginalReduction target K := by
    constructor
    · rw [q1213_actual_prefix_root_count trace, rhoSame]
      exact reduction.root_card_le
    · rw [totalSame, rhoSame]
      exact reduction.recollisions_le
  have currentCap : target.data.layers.bounds.ellHi ≤ L := by
    rw [← trace.bounds_eq]
    exact layerCap
  have lowest : target.data.layers.bounds.ellLo = 1 := by
    rw [← trace.bounds_eq]
    exact originalLowest
  have currentSteps : trace.stepCount ≤
      layerSelectionTotalRecollisions target.data.layers target.wellFormed.bondOrientation := by
    rw [totalSame]
    exact steps
  have loss := q1217_half_none_exception_loss_quarter upper lower absent six
    targetReduction L currentCap thin
  have stepsReal : (trace.stepCount : ℝ) ≤
      (layerSelectionTotalRecollisions target.data.layers target.wellFormed.bondOrientation : ℝ) := by
    exact_mod_cast currentSteps
  have retained := q1217_half_none_retained_count lower absent five
  have originalDensity := q1213_half_original_density lower sixTwo
  rw [rhoSame] at originalDensity
  have boundedScale := (q1213_half_scale_uniform lowest L currentCap upper lower).trans scale
  have enlarged := originalDensity.trans
    (mul_le_mul_of_nonneg_right boundedScale (Nat.cast_nonneg lower.rhoThird))
  have positiveScale : 0 < 4 * K.cSeven ^ q1213BoundaryIndex upper.boundary *
      K.cSix ^ upper.thinIndex * K.cFive ^ lower.exponent := by
    have fivePositive : 0 < K.cFive := zero_lt_one.trans_le K.one_le_cFive
    have sixPositive : 0 < K.cSix := zero_lt_one.trans_le K.one_le_cSix
    have sevenPositive : 0 < K.cSeven := zero_lt_one.trans_le K.one_le_cSeven
    positivity
  have eightPositive : 0 < cEight := positiveScale.trans_le boundedScale
  have density : cEight⁻¹ * (source.molecule.definition71Rho : ℝ) ≤ (lower.rhoThird : ℝ) := by
    calc
      _ ≤ cEight⁻¹ * (cEight * (lower.rhoThird : ℝ)) :=
        mul_le_mul_of_nonneg_left enlarged (inv_pos.mpr eightPositive).le
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ eightPositive.ne', one_mul]
  intro d D nativeD inherited actual count
  have counted := counts d D
  have countedReal : ((q1217HalfNoneRetained upper).card : ℝ) ≤ 20 * (count : ℝ) +
      2 * (q1213BoundaryUShift target R upper.boundary upper.layerOne (upper.thinIndex + 1) : ℝ) +
      4 * (trace.stepCount : ℝ) := by
    exact_mod_cast counted
  have retainedDensity : (lower.rhoThird : ℝ) / 80 ≤ (count : ℝ) := by
    linarith
  refine ⟨retainedDensity, ?_⟩
  linarith

/-- The SAME completed prefix and actual original source clauses yield
one corrected source-charge tally before all physical data. The original
reduction and hierarchy absorb both literal debts; no family membership,
target reduction, deletion/count budget or retained lower bound is assumed. -/
theorem q1217_actual_half_none_uniform_original_source_charge_density_of_clauses
    (source : InitialGainMolecule) (full : source.molecule.data.IsFull)
    (originalLowest : source.molecule.data.layers.bounds.ellLo = 1)
    (L : ℕ) (layerCap : source.molecule.data.layers.bounds.ellHi ≤ L)
    (clauseB : ∀ layer,
      source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (forests : ∀ layer,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (lowerD : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      layer.val < source.molecule.data.layers.bounds.ellHi →
        source.gain.Definition320ClauseDAt source.molecule.wellFormed layer)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (loopless : source.molecule.data.LinksLoopless)
    (degree : source.molecule.data.AtMostTwoLinksPerEnd) (gamma : ℕ)
    (target : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data target.data)
    (chosen : Finset (AtomLayer source.molecule.data.layers.bounds))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl chosen.toList)
    (R : target.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, target.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (cap : ∀ atom, R.index atom ≤ gamma + 1)
    {K : LayerSelectionConstants}
    (upper : q1213OriginalHalfUpper target R gamma K)
    (lower : q1213OriginalHalfLower upper) (absent : lower.zetaD = none)
    (forestUpper : target.data.incidence.IsForestIn target.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin upper.zetaU))
    (reduction : q1213OriginalReduction source.molecule K)
    (five : 2 * K.cFive⁻¹ ≤ 1) (six : 32 ≤ K.cSix)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤
      K.cSix⁻¹ ^ (gamma + 2))
    (cEight : ℝ) (scale : 4 * K.cSeven ^ L * K.cSix ^ (gamma + 1) *
      K.cFive ^ (L * (gamma + 2)) ≤ cEight) :
    let Y := proposition1213Y R target.wellFormed.linePathWellFormed.bondOrientation
      (q1213BoundaryLines target upper.boundary) upper.lineSet none upper.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin target.data.layers.bounds) upper.zetaU
    let free := generalCutOutputData target.data target.wellFormed A true
    let gain := q1217ActualOutputGain target.data target.wellFormed A
      (q1218ActualInitialGain trace source.gain) true
    ∃ T : free.incidence.proposition1217Tally,
      T.start = Finset.univ ∧
      T.fourCount ≤ target.data.incidence.bondComponentNumber (R.atomsThinIio upper.zetaU \ Y) +
        target.data.incidence.bondComponentNumber (R.atomsAtThin upper.zetaU) ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsTwo sa.1 sa.2 ∨ free.incidence.PieceIsThree sa.1 sa.2 ∨
        free.incidence.PieceIsFour sa.1 sa.2 ∨ free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∀ (d : ℕ) (D : target.data.incidence.SplittingData d),
        let nativeD := p1218_actual_output_splittingData target.data target.wellFormed A true D
        let inherited := q1217_inherited_link_splittingData nativeD free.links
        let actual := q1217_actual_tally_splittingData inherited T
        let count := T.steps.countP (fun sa => decide (InitialGainGoodness.Piece.IsGood gain actual sa.1 sa.2 ∨
          free.incidence.PieceIsThirtyThreeA sa.1 sa.2))
        (lower.rhoThird : ℝ) / 80 ≤ (count : ℝ) ∧
          cEight⁻¹ * (source.molecule.definition71Rho : ℝ) / 80 ≤ (count : ℝ) := by
  intro Y A free gain
  have sixTwo : 2 ≤ K.cSix := by linarith
  obtain ⟨T, whole, four, shapes, _counts, conditional, _rawNear⟩ :=
    q1217_actual_half_none_uniform_original_source_charge_packet_of_clauses source full originalLowest
      L layerCap clauseB forests lowerD sourceNoTwo loopless degree gamma target trace chosen completed
      R empty ordered cap upper lower absent forestUpper reduction sixTwo thin cEight scale
  exact ⟨T, whole, four, shapes, conditional five six⟩

/-- The existing regular entry supplies its true original source facts
and projects the single natural density construction. -/
theorem q1217_actual_half_none_uniform_original_source_charge_density
    {parameters : MoleculeData.Definition320Parameters}
    (source : InitialGainMolecule)
    (member : Proposition97Qualified.QualifiedMember parameters .regular source)
    {sourceDimension : ℕ} {epsilon : ℝ}
    (input : Proposition97Qualified.QualifiedSourceInput source .regular sourceDimension epsilon)
    (target : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data target.data)
    (chosen : Finset (AtomLayer source.molecule.data.layers.bounds))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl chosen.toList)
    (R : target.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, target.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    {K : LayerSelectionConstants}
    (upper : q1213OriginalHalfUpper target R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower upper) (absent : lower.zetaD = none)
    (forestUpper : target.data.incidence.IsForestIn target.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin upper.zetaU))
    (reduction : q1213OriginalReduction source.molecule K)
    (five : 2 * K.cFive⁻¹ ≤ 1) (six : 32 ≤ K.cSix)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ parameters.L ≤
      K.cSix⁻¹ ^ (parameters.recollisionCap + 2))
    (cEight : ℝ) (scale : 4 * K.cSeven ^ parameters.L * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (parameters.L * (parameters.recollisionCap + 2)) ≤ cEight) :
    let Y := proposition1213Y R target.wellFormed.linePathWellFormed.bondOrientation
      (q1213BoundaryLines target upper.boundary) upper.lineSet none upper.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin target.data.layers.bounds) upper.zetaU
    let free := generalCutOutputData target.data target.wellFormed A true
    let gain := q1217ActualOutputGain target.data target.wellFormed A
      (q1218ActualInitialGain trace source.gain) true
    ∃ T : free.incidence.proposition1217Tally,
      T.start = Finset.univ ∧
      T.fourCount ≤ target.data.incidence.bondComponentNumber (R.atomsThinIio upper.zetaU \ Y) +
        target.data.incidence.bondComponentNumber (R.atomsAtThin upper.zetaU) ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsTwo sa.1 sa.2 ∨ free.incidence.PieceIsThree sa.1 sa.2 ∨
        free.incidence.PieceIsFour sa.1 sa.2 ∨ free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∀ (d : ℕ) (D : target.data.incidence.SplittingData d),
        let nativeD := p1218_actual_output_splittingData target.data target.wellFormed A true D
        let inherited := q1217_inherited_link_splittingData nativeD free.links
        let actual := q1217_actual_tally_splittingData inherited T
        let count := T.steps.countP (fun sa => decide (InitialGainGoodness.Piece.IsGood gain actual sa.1 sa.2 ∨
          free.incidence.PieceIsThirtyThreeA sa.1 sa.2))
        (lower.rhoThird : ℝ) / 80 ≤ (count : ℝ) ∧
          cEight⁻¹ * (source.molecule.definition71Rho : ℝ) / 80 ≤ (count : ℝ) := by
  have exactMember : source.ExactIsFRepresentative parameters := member.1
  have originalLoopless : source.molecule.data.LinksLoopless := by
    intro link diagonal
    obtain ⟨first, second, pair, distinct, _⟩ :=
      Boltzmann.Estimates.ActualOriginalLinkEndpoints.exists_distinct_normalized_original_link_endpoints
        source.molecule.wellFormed exactMember.2.2.2.2.2.1.2
        (Identity.equivFin : NormalizedLineLabeling source.molecule.data.incidence) link
    rw [pair, Sym2.mk_isDiag_iff] at diagonal
    exact distinct diagonal
  have layerCap : source.molecule.data.layers.bounds.ellHi ≤ parameters.L := by
    rw [exactMember.2.1]
    exact parameters.ell_le_L
  exact q1217_actual_half_none_uniform_original_source_charge_density_of_clauses source input.full
    exactMember.1 parameters.L layerCap (fun layer => exactMember.2.2.2.2.1 layer)
    (fun layer => exactMember.2.2.2.2.2.1.1 layer) (fun layer _ => exactMember.2.2.2.2.2.2 layer)
    member.2.noTwoOvSegments originalLoopless member.2.regularLinks.atMostTwo parameters.recollisionCap
    target trace chosen completed R empty ordered cap upper lower absent forestUpper reduction
      five six thin cEight scale

end
end Boltzmann.HardSphere
