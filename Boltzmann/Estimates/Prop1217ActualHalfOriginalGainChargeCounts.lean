module

public import Boltzmann.Estimates.Prop1217ActualHalfRetainedLinkedChargeCount
public import Boltzmann.Estimates.Prop1217InitialGainEndpointCharges
public import Boltzmann.Molecule.Cutting.InitialGainBottomCapacity

/-!
# Original unary gain charges on the same actual half tally

Use the one selected linked-count tally before all physical data. Each
gain-only retained line supplies an injective original marked bottom on
the actual free output. Its literal port owner is cut by that same complete
tally, and the retained bottom-owner law makes this actual step Three,
Four, or raw 33A. Three and Four are corrected good using that very mark.
Two bottom marks per atom and at most two atoms per elementary piece give
the derived unary step capacity four. The linked partner debt remains.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem original_gain_piece_capacity
    (data : MoleculeData) (wf : data.WellFormed) (gain : InitialGainSet data)
    (S B : Finset data.incidence.Atom) (elementary : data.incidence.PieceIsElementary S B) :
    (InitialGainAllocation.onAtoms gain B).card ≤ 4 := by
  have size : B.card ≤ 2 := by
    rcases elementary with two | three | four | pair | fortyFour
    · exact (data.incidence.card_eq_one_of_pieceIsTwo two).le.trans (by decide)
    · exact (data.incidence.card_eq_one_of_pieceIsThree three).le.trans (by decide)
    · exact (data.incidence.card_eq_one_of_pieceIsFour four).le.trans (by decide)
    · exact (data.incidence.card_eq_two_of_pieceIsThirtyThree pair).le
    · exact (data.incidence.card_eq_two_of_pieceIsFortyFour fortyFour).le
  have subset : InitialGainAllocation.onAtoms gain B ⊆
      B.biUnion (fun atom => InitialGainAllocation.onAtoms gain {atom}) := by
    intro ending member
    obtain ⟨marked, port, edge, owned⟩ := (InitialGainAllocation.mem_onAtoms gain B ending).mp member
    exact Finset.mem_biUnion.mpr ⟨data.incidence.portAtom port, owned,
      (InitialGainAllocation.mem_onAtoms gain {data.incidence.portAtom port} ending).mpr
        ⟨marked, port, edge, Finset.mem_singleton_self _⟩⟩
  have bound := (Finset.card_le_card subset).trans
    (Finset.card_biUnion_le_card_mul B (fun atom => InitialGainAllocation.onAtoms gain {atom}) 2
      (fun atom _ => InitialGainBottomCapacity.card_at_atom_le_two gain wf atom))
  omega

private theorem original_unary_source_charge_count
    (data : MoleculeData) (wf : data.WellFormed) (gain : InitialGainSet data)
    (entry : Finset data.incidence.Atom)
    {ι : Type*} [Fintype ι] (ending : ι → data.incidence.BottomEnd)
    (injective : Function.Injective ending)
    (marked : ∀ p, ending p ∈ gain.ends)
    (nonempty : ∀ p, data.incidence.edgeForm (ending p).val ≠ .emptyEnd)
    (intact : ∀ p, data.incidence.SegmentIntact entry (ending p).val)
    (T : data.incidence.proposition1217Tally) (whole : T.start = Finset.univ)
    (ownerLaw : ∀ sa ∈ T.steps, ∀ e : data.incidence.BottomEnd,
      data.incidence.edgeForm e.val ≠ .emptyEnd → data.incidence.SegmentIntact entry e.val →
      ∀ port : data.incidence.Port, data.incidence.portEdge port = e.val →
        data.incidence.portAtom port ∈ sa.2 →
          3 ≤ data.incidence.degreeIn sa.1 (data.incidence.portAtom port) ∧
            (data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsFour sa.1 sa.2 ∨
              data.incidence.PieceIsThirtyThreeA sa.1 sa.2))
    {d : ℕ} (D : data.incidence.SplittingData d) :
    Fintype.card ι ≤ 4 * T.steps.countP (fun sa => decide
      (InitialGainGoodness.Piece.IsGood gain D sa.1 sa.2 ∨
        data.incidence.PieceIsThirtyThreeA sa.1 sa.2)) := by
  have ports (p : ι) : ∃ port : data.incidence.Port, data.incidence.portEdge port = (ending p).val := by
    rcases ((data.incidence.isBottomEnd_iff (ending p).val).mp (ending p).property).2 with
      empty | ⟨port, belongs, _side⟩
    · exact False.elim (nonempty p empty)
    · exact ⟨port, (data.incidence.mem_portsOfEdge _ _).mp belongs⟩
  choose port edge using ports
  have cut (p : ι) : ∃ sa ∈ T.steps, data.incidence.portAtom (port p) ∈ sa.2 := by
    apply q1217_exists_step_of_mem T
    rw [whole]
    exact Finset.mem_univ _
  choose step member owned using cut
  have qualified (p : ι) : InitialGainGoodness.Piece.IsGood gain D (step p).1 (step p).2 ∨
      data.incidence.PieceIsThirtyThreeA (step p).1 (step p).2 := by
    have actual := ownerLaw (step p) (member p) (ending p) (nonempty p) (intact p)
      (port p) (edge p) (owned p)
    have hasGain : InitialGainGoodness.HasGainAt gain (step p).2 :=
      ⟨ending p, marked p, port p, edge p, owned p⟩
    rcases actual.2 with three | four | raw
    · exact Or.inl (InitialGainGoodness.Piece.good_three_of_gain gain D three hasGain)
    · exact Or.inl (InitialGainGoodness.Piece.good_four_of_gain gain D four hasGain)
    · exact Or.inr raw
  have fibers (sa : Finset data.incidence.Atom × Finset data.incidence.Atom) :
      (Finset.univ.filter fun p : ι => step p = sa).card ≤ 4 := by
    let fiber := Finset.univ.filter fun p : ι => step p = sa
    by_cases present : sa ∈ T.steps
    · have subset : fiber.image ending ⊆ InitialGainAllocation.onAtoms gain sa.2 := by
        intro bottom included
        obtain ⟨p, inFiber, rfl⟩ := Finset.mem_image.mp included
        have same := (Finset.mem_filter.mp inFiber).2
        apply (InitialGainAllocation.mem_onAtoms gain sa.2 (ending p)).mpr
        exact ⟨marked p, port p, edge p, same ▸ owned p⟩
      have bound := (Finset.card_le_card subset).trans
        (original_gain_piece_capacity data wf gain sa.1 sa.2 (T.elementary sa present))
      rwa [Finset.card_image_of_injective _ injective] at bound
    · have empty : fiber = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p included
        exact present ((Finset.mem_filter.mp included).2 ▸ member p)
      change fiber.card ≤ 4
      rw [empty, Finset.card_empty]
      exact Nat.zero_le _
  have count : (Finset.univ : Finset ι).card ≤ 4 * T.steps.countP (fun sa => decide
      (InitialGainGoodness.Piece.IsGood gain D sa.1 sa.2 ∨
        data.incidence.PieceIsThirtyThreeA sa.1 sa.2)) := by
    apply q1217_card_le_mul_countP T.steps_nodup (f := step)
    · exact fun p _ => member p
    · exact fun p _ => decide_eq_true (qualified p)
    · exact fibers
  simpa only [Finset.card_univ] using count

/-- One actual half tally pays the disjoint original LINK and gain-only
retained sources. The gain is the true O-prefix gain restricted to the
actual free output, and the physical count follows the tally choice. -/
theorem q1217_actual_half_none_uniform_original_gain_charge_counts_and_near
    (source : InitialGainMolecule) (target : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data target.data)
    (lowest : target.data.layers.bounds.ellLo = 1)
    (regular : target.data.incidence.IsRegular) (noTwo : target.data.incidence.NoTwoOvSegments)
    (full : target.data.IsFull) (loopless : target.data.LinksLoopless)
    (degree : target.data.AtMostTwoLinksPerEnd)
    (R : target.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, target.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper target R gamma K)
    (forestUpper : target.data.incidence.IsForestIn target.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU)) :
    let Y := proposition1213Y R target.wellFormed.linePathWellFormed.bondOrientation
      (q1213BoundaryLines target sel.boundary) sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin target.data.layers.bounds) sel.zetaU
    let free := generalCutOutputData target.data target.wellFormed A true
    let gain := q1217ActualOutputGain target.data target.wellFormed A
      (q1218ActualInitialGain trace source.gain) true
    let closed : ∀ {ancestor descendant : target.data.incidence.Atom}, ancestor ∈ A →
        target.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
      q1217_actual_half_band_descendant_closed target.data R empty ordered sel.zetaU
    let atoms := generalCutOutputAtomEquiv target.data target.wellFormed A true
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let view := q1215_actual_output_thin_refinement target.data target.wellFormed A true R
    let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    let bad := Finset.univ.filter (fun ending : target.data.incidence.BottomEnd =>
      (∃ link : target.data.incidence.Link, ending ∈ target.data.links.linkEnds link) ∧
        (target.data.incidence.edgeForm ending.val = .emptyEnd ∨
          ¬ target.data.incidence.LineIntersectsAtomSet A (target.data.incidence.lineOfEdge ending.val)))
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
        (q1217HalfLinkedRetained sel).card ≤
          16 * T.steps.countP (fun sa => decide (free.incidence.IsGoodPiece sa.1 sa.2 actual ∨
            free.incidence.PieceIsThirtyThreeA sa.1 sa.2)) + 2 * bad.card ∧
        (q1217HalfGainOnlyRetained source target trace sel).card ≤
          4 * T.steps.countP (fun sa => decide (InitialGainGoodness.Piece.IsGood gain actual sa.1 sa.2 ∨
            free.incidence.PieceIsThirtyThreeA sa.1 sa.2))) ∧
      ∀ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet target)),
        ∀ (d : ℕ) (D : target.data.incidence.SplittingData d)
          (presentations : target.data.incidence.Definition73AtomBranchPresentationFamily)
          (_contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
            (presentations atom).definition73RegularContactStateSet D.eps),
          let nativeD := p1218_actual_output_splittingData target.data target.wellFormed A true D
          (q1217ActualSupportedNearEdges target lowest A closed candidate entry D).card ≤
            8 * T.steps.countP (fun sa => decide
              (free.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData nativeD T) ∨
                free.incidence.PieceIsThirtyThreeA sa.1 sa.2)) := by
  intro Y A free gain closed _atoms _nativeY _view _entry bad
  obtain ⟨P, tail, middle, _start, _keep, _four, _terminal, _prefixBudget, _noB, _no44, _tailBudget,
    _survival, _tailFirstShapes, fullStart, _fullSteps, _fullCost, fullBudget, shapes, _firstShapes,
    ownerLaw, linked, rawNear⟩ :=
    q1217_actual_half_none_uniform_retained_linked_bottom_owner_charge_count target lowest regular
      noTwo full loopless degree R empty ordered sel forestUpper
  let T := P.appendTally tail middle
  refine ⟨T, fullStart, fullBudget, shapes, ?_, rawNear⟩
  intro d D nativeD inherited actual
  refine ⟨linked d D, ?_⟩
  let chosen := q1217HalfGainOnlyRetained source target trace sel
  obtain ⟨first, firstInjective, geometry⟩ :=
    q1217_initialGain_gainOnly_charges source target trace lowest empty ordered sel
  have retained (p : {line // line ∈ chosen}) : p.val ∈ q1217HalfNoneRetained sel :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp p.property).1).1
  have reached (p : {line // line ∈ chosen}) :
      target.data.incidence.LineIntersectsAtomSet A (target.data.incidence.lineOfEdge (first p).val) :=
    q1217_half_supported_line_reaches_band R sel p.val (retained p) _ (geometry p).2.2
  let embed := q1217ActualReachedBottomEmbedding target.data target.wellFormed A closed
  let ending (p : {line // line ∈ chosen}) := embed ⟨first p, reached p⟩
  have endingInjective : Function.Injective ending := by
    intro p q same
    exact firstInjective (congrArg Subtype.val (embed.injective same))
  have entryGeometry (p : {line // line ∈ chosen}) :=
    q1217_initialGain_endpoint_actual_entry source target trace lowest empty ordered sel p.val
      (retained p) (first p) (geometry p).1 (geometry p).2.2
  have nativeNonempty (p : {line // line ∈ chosen}) : free.incidence.edgeForm (ending p).val ≠ .emptyEnd := by
    have form := (q1217_actual_reached_bottom_readers target.data target.wellFormed A closed
      (fun e => (D.x e, D.v e)) ⟨first p, reached p⟩).2.1
    exact form ▸ (geometry p).2.1
  have count := original_unary_source_charge_count free
    (generalCutOutputData_wellFormed target.data target.wellFormed A true) gain
    (Finset.univ \ ((q1215_actual_output_thin_refinement target.data target.wellFormed A true R).atomsThinIio
      sel.zetaU \ Finset.univ.filter (fun atom =>
        (generalCutOutputAtomEquiv target.data target.wellFormed A true atom).val ∈ Y)))
    ending endingInjective (fun p => (entryGeometry p).1) nativeNonempty
    (fun p => (entryGeometry p).2) T fullStart ownerLaw actual
  simpa only [Fintype.card_coe] using count


/-- Preserve the original LINK and gain-only packet by projecting the SAME
single rich selection; no second tally or owner run is constructed. -/
theorem q1217_actual_half_none_uniform_original_gain_charge_counts
    (source : InitialGainMolecule) (target : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data target.data)
    (lowest : target.data.layers.bounds.ellLo = 1)
    (regular : target.data.incidence.IsRegular) (noTwo : target.data.incidence.NoTwoOvSegments)
    (full : target.data.IsFull) (loopless : target.data.LinksLoopless)
    (degree : target.data.AtMostTwoLinksPerEnd)
    (R : target.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, target.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper target R gamma K)
    (forestUpper : target.data.incidence.IsForestIn target.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU)) :
    let Y := proposition1213Y R target.wellFormed.linePathWellFormed.bondOrientation
      (q1213BoundaryLines target sel.boundary) sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin target.data.layers.bounds) sel.zetaU
    let free := generalCutOutputData target.data target.wellFormed A true
    let gain := q1217ActualOutputGain target.data target.wellFormed A
      (q1218ActualInitialGain trace source.gain) true
    let bad := Finset.univ.filter (fun ending : target.data.incidence.BottomEnd =>
      (∃ link : target.data.incidence.Link, ending ∈ target.data.links.linkEnds link) ∧
        (target.data.incidence.edgeForm ending.val = .emptyEnd ∨
          ¬ target.data.incidence.LineIntersectsAtomSet A (target.data.incidence.lineOfEdge ending.val)))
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
        (q1217HalfLinkedRetained sel).card ≤
          16 * T.steps.countP (fun sa => decide (free.incidence.IsGoodPiece sa.1 sa.2 actual ∨
            free.incidence.PieceIsThirtyThreeA sa.1 sa.2)) + 2 * bad.card ∧
        (q1217HalfGainOnlyRetained source target trace sel).card ≤
          4 * T.steps.countP (fun sa => decide (InitialGainGoodness.Piece.IsGood gain actual sa.1 sa.2 ∨
            free.incidence.PieceIsThirtyThreeA sa.1 sa.2)) := by
  intro _Y _A _free _gain _bad
  obtain ⟨T, whole, four, shapes, counts, _rawNear⟩ :=
    q1217_actual_half_none_uniform_original_gain_charge_counts_and_near source target trace lowest regular noTwo full loopless degree
      R empty ordered sel forestUpper
  exact ⟨T, whole, four, shapes, counts⟩

end

end Boltzmann.HardSphere
