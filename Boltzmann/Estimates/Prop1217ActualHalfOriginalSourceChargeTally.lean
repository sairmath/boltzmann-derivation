module

public import Boltzmann.Estimates.Prop1217ActualHalfOriginalGainChargeCounts
public import Boltzmann.Estimates.Prop1217ActualHalfInitialGainCoverageClauses
public import Boltzmann.Estimates.Prop1217ActualHalfLinkedPartnerDebt

/-!
# Actual retained-source count on one corrected-good half tally

Choose the actual half tally once. The original clauses cover retained
lines by disjoint LINK and original unary gain charges, up to the actual
prefix exceptions. Actual layer roots and forests pay the literal bad
partners. Old goodness embeds into corrected goodness on the same actual
physical tally. The resulting source count has coefficient twenty and
keeps the next-avoidance and prefix-step debts explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Natural original source clauses and the same actual half selection
produce the retained-source count. The tally is selected before all
dimensions and physical data; no final numerical budget is assumed. -/
theorem q1217_actual_half_none_uniform_original_source_charge_tally_and_near
    (source : InitialGainMolecule) (target : LabeledMolecule)
    (lowest : source.molecule.data.layers.bounds.ellLo = 1)
    (clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (forests : ∀ layer, source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (lowerD : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      layer.val < source.molecule.data.layers.bounds.ellHi →
        source.gain.Definition320ClauseDAt source.molecule.wellFormed layer)
    (trace : ODeletionPrefix source.molecule.data target.data)
    (regular : target.data.incidence.IsRegular) (noTwo : target.data.incidence.NoTwoOvSegments)
    (full : target.data.IsFull) (loopless : target.data.LinksLoopless)
    (degree : target.data.AtMostTwoLinksPerEnd)
    (R : target.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, target.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} (cap : ∀ atom, R.index atom ≤ gamma + 1)
    {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper target R gamma K)
    (forestUpper : target.data.incidence.IsForestIn target.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU)) :
    let Y := proposition1213Y R target.wellFormed.linePathWellFormed.bondOrientation
      (q1213BoundaryLines target sel.boundary) sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin target.data.layers.bounds) sel.zetaU
    let free := generalCutOutputData target.data target.wellFormed A true
    let gain := q1217ActualOutputGain target.data target.wellFormed A
      (q1218ActualInitialGain trace source.gain) true
    let currentLowest : target.data.layers.bounds.ellLo = 1 := by
      rw [← trace.bounds_eq]
      exact lowest
    let closed : ∀ {ancestor descendant : target.data.incidence.Atom}, ancestor ∈ A →
        target.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
      q1217_actual_half_band_descendant_closed target.data R empty ordered sel.zetaU
    let atoms := generalCutOutputAtomEquiv target.data target.wellFormed A true
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let view := q1215_actual_output_thin_refinement target.data target.wellFormed A true R
    let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    ∃ T : free.incidence.proposition1217Tally,
      T.start = Finset.univ ∧
      T.fourCount ≤ target.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        target.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsTwo sa.1 sa.2 ∨ free.incidence.PieceIsThree sa.1 sa.2 ∨
        free.incidence.PieceIsFour sa.1 sa.2 ∨ free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ (d : ℕ) (D : target.data.incidence.SplittingData d),
        let nativeD := p1218_actual_output_splittingData target.data target.wellFormed A true D
        let inherited := q1217_inherited_link_splittingData nativeD free.links
        let actual := q1217_actual_tally_splittingData inherited T
        (q1217HalfNoneRetained sel).card ≤
          20 * T.steps.countP (fun sa => decide (InitialGainGoodness.Piece.IsGood gain actual sa.1 sa.2 ∨
            free.incidence.PieceIsThirtyThreeA sa.1 sa.2)) +
          2 * q1213BoundaryUShift target R sel.boundary sel.layerOne (sel.thinIndex + 1) +
          4 * trace.stepCount) ∧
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
  intro Y A free gain currentLowest _closed _atoms _nativeY _view _entry
  have coverage := q1217_actual_half_initial_gain_charge_coverage_of_clauses source target lowest
    clauseB lowerD trace R empty sel
  let bad := Finset.univ.filter (fun ending : target.data.incidence.BottomEnd =>
    (∃ link : target.data.incidence.Link, ending ∈ target.data.links.linkEnds link) ∧
      (target.data.incidence.edgeForm ending.val = .emptyEnd ∨
        ¬ target.data.incidence.LineIntersectsAtomSet A (target.data.incidence.lineOfEdge ending.val)))
  have badBound : bad.card ≤
      q1213BoundaryUShift target R sel.boundary sel.layerOne (sel.thinIndex + 1) + trace.stepCount :=
    (q1217_actual_half_linked_partner_debt source.molecule target lowest clauseB forests trace R empty cap sel).2
  obtain ⟨T, whole, four, shapes, charges, rawNear⟩ :=
    q1217_actual_half_none_uniform_original_gain_charge_counts_and_near source target trace currentLowest
      regular noTwo full loopless degree R empty ordered sel forestUpper
  refine ⟨T, whole, four, shapes, ?_, rawNear⟩
  intro d D nativeD inherited actual
  let oldCount := T.steps.countP (fun sa => decide
    (free.incidence.IsGoodPiece sa.1 sa.2 actual ∨ free.incidence.PieceIsThirtyThreeA sa.1 sa.2))
  let correctedCount := T.steps.countP (fun sa => decide
    (InitialGainGoodness.Piece.IsGood gain actual sa.1 sa.2 ∨
      free.incidence.PieceIsThirtyThreeA sa.1 sa.2))
  have monotone : oldCount ≤ correctedCount := by
    apply List.countP_mono_left
    intro sa _ counted
    simp only [decide_eq_true_eq] at counted ⊢
    rcases counted with good | raw
    · exact Or.inl (InitialGainGoodness.Piece.good_of_old gain actual good)
    · exact Or.inr raw
  have linkedCount : (q1217HalfLinkedRetained sel).card ≤ 16 * oldCount + 2 * bad.card :=
    (charges d D).1
  have unaryCount : (q1217HalfGainOnlyRetained source target trace sel).card ≤ 4 * correctedCount :=
    (charges d D).2
  have scaled := Nat.mul_le_mul_left 16 monotone
  have total : (q1217HalfNoneRetained sel).card ≤ 20 * correctedCount +
      2 * q1213BoundaryUShift target R sel.boundary sel.layerOne (sel.thinIndex + 1) +
      4 * trace.stepCount := by
    omega
  exact total


/-- Project the original retained-source count from its SAME rich tally.
The compatibility entry drops only the independent raw near bound. -/
theorem q1217_actual_half_none_uniform_original_source_charge_tally
    (source : InitialGainMolecule) (target : LabeledMolecule)
    (lowest : source.molecule.data.layers.bounds.ellLo = 1)
    (clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (forests : ∀ layer, source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (lowerD : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      layer.val < source.molecule.data.layers.bounds.ellHi →
        source.gain.Definition320ClauseDAt source.molecule.wellFormed layer)
    (trace : ODeletionPrefix source.molecule.data target.data)
    (regular : target.data.incidence.IsRegular) (noTwo : target.data.incidence.NoTwoOvSegments)
    (full : target.data.IsFull) (loopless : target.data.LinksLoopless)
    (degree : target.data.AtMostTwoLinksPerEnd)
    (R : target.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, target.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} (cap : ∀ atom, R.index atom ≤ gamma + 1)
    {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper target R gamma K)
    (forestUpper : target.data.incidence.IsForestIn target.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU)) :
    let Y := proposition1213Y R target.wellFormed.linePathWellFormed.bondOrientation
      (q1213BoundaryLines target sel.boundary) sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin target.data.layers.bounds) sel.zetaU
    let free := generalCutOutputData target.data target.wellFormed A true
    let gain := q1217ActualOutputGain target.data target.wellFormed A
      (q1218ActualInitialGain trace source.gain) true
    ∃ T : free.incidence.proposition1217Tally,
      T.start = Finset.univ ∧
      T.fourCount ≤ target.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        target.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsTwo sa.1 sa.2 ∨ free.incidence.PieceIsThree sa.1 sa.2 ∨
        free.incidence.PieceIsFour sa.1 sa.2 ∨ free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∀ (d : ℕ) (D : target.data.incidence.SplittingData d),
        let nativeD := p1218_actual_output_splittingData target.data target.wellFormed A true D
        let inherited := q1217_inherited_link_splittingData nativeD free.links
        let actual := q1217_actual_tally_splittingData inherited T
        (q1217HalfNoneRetained sel).card ≤
          20 * T.steps.countP (fun sa => decide (InitialGainGoodness.Piece.IsGood gain actual sa.1 sa.2 ∨
            free.incidence.PieceIsThirtyThreeA sa.1 sa.2)) +
          2 * q1213BoundaryUShift target R sel.boundary sel.layerOne (sel.thinIndex + 1) +
          4 * trace.stepCount := by
  intro _Y _A _free _gain
  obtain ⟨T, whole, four, shapes, counts, _rawNear⟩ :=
    q1217_actual_half_none_uniform_original_source_charge_tally_and_near source target lowest clauseB forests lowerD trace
      regular noTwo full loopless degree R empty ordered cap sel forestUpper
  exact ⟨T, whole, four, shapes, counts⟩

end

end Boltzmann.HardSphere
