module

public import Boltzmann.Molecule.ActualRetainedSimplePair

/-!
# A specified retained O simple pair has one exact terminal location

The single-cut theorem is iterated over the actual CutTree. At a leaf the
two ends belong to the complete component of their common O atom, so the
canonical component restriction preserves their literal pair. At a cut
C1994 constructs the same-side pair and the exact original STAR / inherited
fixed decoders. The existing terminalRetainedFree and terminalRetainedFixed
routes therefore reach the same specified pair at one terminal component.

This is the geometric transport used after actual internal-copy creation.
It is not a singular-measure identity or a selected-spine coverage theorem.
No alignment, regularity-preservation, fullness or source-law premise is used.
All complete components, including unrelated empty-edge components, remain.
Uncompiled scratch; root owns the sole compiler and production promotion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalRetainedSimplePair

open Classical ComponentRestrictionConstruction
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalFreeBirth ActualTerminalRetainedFixed ActualTerminalStarOrigin
open ActualComponentCarrierPartition ActualComponentFixedPartition ActualComponentProfileDensity
open ActualRetainedSimplePair GeneralCutOutputRegular ActualCutStarVectorSplit
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutOutputVolume
open RawIncidence.OvSegment.GeneralCutFixedData

noncomputable section

private theorem retained_free_of_readback
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (original : {edge : data.incidence.Edge //
      data.incidence.edgeForm edge = .nonemptyEnd .free})
    (located : Σ terminal : TerminalComponent tree,
      Definition73StarEdge (terminalData tree terminal).incidence)
    (readback : terminalStarSigmaEquiv tree located =
      ⟨original.val, (data.incidence.mem_starEdges _).mpr (Or.inr (Or.inl original.property))⟩) :
    terminalRetainedFree tree original = located := by
  apply (terminalStarSigmaEquiv tree).injective
  change terminalStarSigmaEquiv tree ((terminalStarSigmaEquiv tree).symm _) = _
  rw [Equiv.apply_symm_apply]
  exact readback.symm

private theorem leaf_pair
    (data : MoleculeData) (wf : data.WellFormed)
    (atom : data.incidence.Atom) (overlap : data.incidence.atomKind atom = .O)
    (free : {edge : data.incidence.Edge //
      data.incidence.edgeForm edge = .nonemptyEnd .free})
    (fixed : Definition73FixedEdge data.incidence)
    (pair : data.incidence.SimplePairAt atom fixed.val free.val) :
    ∃ (terminal : TerminalComponent (.leaf data wf))
      (terminalAtom : (terminalData (.leaf data wf) terminal).incidence.Atom)
      (terminalFree : {edge : (terminalData (.leaf data wf) terminal).incidence.Edge //
        (terminalData (.leaf data wf) terminal).incidence.edgeForm edge = .nonemptyEnd .free})
      (terminalFixed : Definition73FixedEdge (terminalData (.leaf data wf) terminal).incidence),
      terminalRetainedFree (.leaf data wf) free =
        ⟨terminal, ⟨terminalFree.val,
          ((terminalData (.leaf data wf) terminal).incidence.mem_starEdges _).mpr
            (Or.inr (Or.inl terminalFree.property))⟩⟩ ∧
      terminalRetainedFixed (.leaf data wf) fixed = ⟨terminal, terminalFixed⟩ ∧
      (terminalData (.leaf data wf) terminal).incidence.atomKind terminalAtom = .O ∧
      (terminalData (.leaf data wf) terminal).incidence.SimplePairAt
        terminalAtom terminalFixed.val terminalFree.val := by
  let component := data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts atom
  have fixedIncident : ∃ side, data.incidence.EdgeAtAtomOnSide atom side fixed.val := by
    rcases pair.2.2 with forward | backward
    · exact ⟨.bottom, forward.1⟩
    · exact ⟨.top, backward.2.1⟩
  have freeIncident : ∃ side, data.incidence.EdgeAtAtomOnSide atom side free.val := by
    rcases pair.2.2 with forward | backward
    · exact ⟨.top, forward.2.1⟩
    · exact ⟨.bottom, backward.1⟩
  obtain ⟨fixedSide, fixedAt⟩ := fixedIncident
  obtain ⟨freeSide, freeAt⟩ := freeIncident
  have fixedIn : data.EdgeInMoleculeComponents {component} fixed.val := by
    change data.incidence.moleculeComponentOfEdge fixed.val ∈ ({component} : Finset _)
    rw [Finset.mem_singleton]
    exact data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
      wf.atomsHaveTwoBottomPorts atom fixedSide fixed.val fixedAt
  have freeIn : data.EdgeInMoleculeComponents {component} free.val := by
    change data.incidence.moleculeComponentOfEdge free.val ∈ ({component} : Finset _)
    rw [Finset.mem_singleton]
    exact data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
      wf.atomsHaveTwoBottomPorts atom freeSide free.val freeAt
  let restrictedAtom : ComponentRestrictionAtom data {component} :=
    ⟨atom, (data.mem_atomsInMoleculeComponents_iff _ _).mpr
      ⟨fixed.val, fixedSide, fixedIn, fixedAt⟩⟩
  let restrictedFree : ComponentRestrictionEdge data {component} :=
    ⟨free.val, (data.mem_edgesInMoleculeComponents_iff _ _).mpr freeIn⟩
  let restrictedFixed : ComponentRestrictionEdge data {component} :=
    ⟨fixed.val, (data.mem_edgesInMoleculeComponents_iff _ _).mpr fixedIn⟩
  let r := canonicalComponentRestrictionRealization wf {component}
  have freeForm : (componentRestrictionData data wf {component}).incidence.edgeForm
      (r.edgeEquiv restrictedFree) = .nonemptyEnd .free :=
    (r.edgeForm_map restrictedFree).trans free.property
  have fixedForm : (componentRestrictionData data wf {component}).incidence.edgeForm
      (r.edgeEquiv restrictedFixed) = .nonemptyEnd .fixed :=
    (r.edgeForm_map restrictedFixed).trans pair.1
  let terminalFree : {edge : (componentRestrictionData data wf {component}).incidence.Edge //
      (componentRestrictionData data wf {component}).incidence.edgeForm edge = .nonemptyEnd .free} :=
    ⟨r.edgeEquiv restrictedFree, freeForm⟩
  let terminalFixed : Definition73FixedEdge
      (componentRestrictionData data wf {component}).incidence :=
    ⟨r.edgeEquiv restrictedFixed,
      ((componentRestrictionData data wf {component}).incidence.mem_fixedEndEdges _).mpr fixedForm⟩
  refine ⟨component, r.atomEquiv restrictedAtom, terminalFree, terminalFixed, ?_, ?_,
    (r.atomKind_map restrictedAtom).trans overlap,
    ⟨fixedForm, freeForm,
      (componentRestriction_serialPairAt_iff r restrictedAtom restrictedFixed restrictedFree).mpr
        pair.2.2⟩⟩
  · apply retained_free_of_readback
    apply Subtype.ext
    change (starSigmaEquiv data wf ⟨component, _⟩).val = free.val
    rw [starSigmaEquiv_apply]
    change (r.edgeEquiv.symm (r.edgeEquiv restrictedFree)).val = free.val
    rw [Equiv.symm_apply_apply]
  · change (fixedSigmaEquiv data wf).symm fixed = ⟨component, terminalFixed⟩
    apply (fixedSigmaEquiv data wf).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    change fixed.val = (edgeSigmaEquiv data wf ⟨component, terminalFixed.val⟩)
    rw [edgeSigmaEquiv_apply]
    change fixed.val = (r.edgeEquiv.symm (r.edgeEquiv restrictedFixed)).val
    rw [Equiv.symm_apply_apply]

section Cut

variable {data : MoleculeData} {wf : data.WellFormed}
  (selection : Finset data.incidence.Atom)
  (freeTree : CutTree (generalCutOutputData data wf selection true)
    (generalCutOutputData_wellFormed data wf selection true))
  (fixedTree : CutTree (generalCutOutputData data wf selection false)
    (generalCutOutputData_wellFormed data wf selection false))

private theorem retained_fixed_inl
    (original : Definition73FixedEdge data.incidence)
    (child : Definition73FixedEdge (generalCutOutputData data wf selection true).incidence)
    (readback : generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic selection
      (generalCutOutputFixedEdge data wf selection true child) = Sum.inl original) :
    terminalRetainedFixed (.cut selection freeTree fixedTree) original =
      ⟨Sum.inl (terminalRetainedFixed freeTree child).1,
        (terminalRetainedFixed freeTree child).2⟩ := by
  have route : (generalCutOutputFixedSumEquiv data wf selection).symm
      ((generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic selection).symm
        (Sum.inl original)) = Sum.inl child := by
    apply (generalCutOutputFixedSumEquiv data wf selection).injective
    rw [Equiv.apply_symm_apply]
    apply (generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic selection).injective
    rw [Equiv.apply_symm_apply]
    have same : generalCutOutputFixedSumEquiv data wf selection (Sum.inl child) =
        generalCutOutputFixedEdge data wf selection true child := by
      apply Subtype.ext
      exact generalCutOutputFixedSumEquiv_inl_val data wf selection child
    rw [same]
    exact readback.symm
  rw [terminalRetainedFixed_cut, route]

private theorem retained_fixed_inr
    (original : Definition73FixedEdge data.incidence)
    (child : Definition73FixedEdge (generalCutOutputData data wf selection false).incidence)
    (readback : generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic selection
      (generalCutOutputFixedEdge data wf selection false child) = Sum.inl original) :
    terminalRetainedFixed (.cut selection freeTree fixedTree) original =
      ⟨Sum.inr (terminalRetainedFixed fixedTree child).1,
        (terminalRetainedFixed fixedTree child).2⟩ := by
  have route : (generalCutOutputFixedSumEquiv data wf selection).symm
      ((generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic selection).symm
        (Sum.inl original)) = Sum.inr child := by
    apply (generalCutOutputFixedSumEquiv data wf selection).injective
    rw [Equiv.apply_symm_apply]
    apply (generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic selection).injective
    rw [Equiv.apply_symm_apply]
    have same : generalCutOutputFixedSumEquiv data wf selection (Sum.inr child) =
        generalCutOutputFixedEdge data wf selection false child := by
      apply Subtype.ext
      exact generalCutOutputFixedSumEquiv_inr_val data wf selection child
    rw [same]
    exact readback.symm
  rw [terminalRetainedFixed_cut, route]

end Cut

/-- The literal retained free and fixed routes reach the same terminal
simple pair and hence the SAME native maximal O-class. All labels are the
existing carrier routes; no caller supplies a terminal or alignment map. -/
theorem terminal_retained_simple_pair
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    ∀ (atom : data.incidence.Atom) (_overlap : data.incidence.atomKind atom = .O)
      (free : {edge : data.incidence.Edge //
        data.incidence.edgeForm edge = .nonemptyEnd .free})
      (fixed : Definition73FixedEdge data.incidence),
      data.incidence.SimplePairAt atom fixed.val free.val →
      ∃ (terminal : TerminalComponent tree)
        (terminalAtom : (terminalData tree terminal).incidence.Atom)
        (terminalFree : {edge : (terminalData tree terminal).incidence.Edge //
          (terminalData tree terminal).incidence.edgeForm edge = .nonemptyEnd .free})
        (terminalFixed : Definition73FixedEdge (terminalData tree terminal).incidence),
        terminalRetainedFree tree free =
          ⟨terminal, ⟨terminalFree.val,
            ((terminalData tree terminal).incidence.mem_starEdges _).mpr
              (Or.inr (Or.inl terminalFree.property))⟩⟩ ∧
        terminalRetainedFixed tree fixed = ⟨terminal, terminalFixed⟩ ∧
        (terminalData tree terminal).incidence.atomKind terminalAtom = .O ∧
        (terminalData tree terminal).incidence.SimplePairAt
          terminalAtom terminalFixed.val terminalFree.val ∧
        (terminalData tree terminal).incidence.SameMaximalOvSegment
          terminalFixed.val terminalFree.val := by
  induction tree with
  | leaf data wf =>
      intro atom overlap free fixed pair
      obtain ⟨terminal, terminalAtom, terminalFree, terminalFixed,
        freeRoute, fixedRoute, kind, terminalPair⟩ :=
          leaf_pair data wf atom overlap free fixed pair
      refine ⟨terminal, terminalAtom, terminalFree, terminalFixed,
        freeRoute, fixedRoute, kind, terminalPair, ?_⟩
      rcases terminalPair.2.2 with forward | backward
      · exact RawIncidence.sameMaximalOvSegment_of_serialAt_oAtom
          (terminalData (.leaf data wf) terminal).incidence kind forward
      · exact (terminalData (.leaf data wf) terminal).incidence.sameMaximalOvSegment_symm
          (RawIncidence.sameMaximalOvSegment_of_serialAt_oAtom
            (terminalData (.leaf data wf) terminal).incidence kind backward)
  | @cut data wf selection freeTree fixedTree ihFree ihFixed =>
      intro atom overlap free fixed pair
      obtain ⟨side, childAtom, childFree, childFixed, _allocation, _atomRead,
        childKind, childPair, _childClass, freeRead, fixedRead⟩ :=
          retained_simple_pair_output data wf selection atom overlap free fixed pair
      cases side with
      | false =>
          obtain ⟨terminal, terminalAtom, terminalFree, terminalFixed,
            freeRoute, fixedRoute, kind, terminalPair, sameClass⟩ :=
              ihFixed childAtom childKind childFree childFixed childPair
          refine ⟨Sum.inr terminal, terminalAtom, terminalFree, terminalFixed,
            ?_, ?_, kind, terminalPair, sameClass⟩
          · apply retained_free_of_readback
            rw [terminalStarSigmaEquiv_inr]
            have decoded := congrArg (terminalStarSigmaEquiv fixedTree) freeRoute
            change terminalStarSigmaEquiv fixedTree
              ((terminalStarSigmaEquiv fixedTree).symm _) = _ at decoded
            rw [Equiv.apply_symm_apply] at decoded
            exact (congrArg (outputOriginalStar data wf selection false) decoded.symm).trans
              freeRead
          · rw [retained_fixed_inr selection freeTree fixedTree fixed childFixed fixedRead,
              fixedRoute]
      | true =>
          obtain ⟨terminal, terminalAtom, terminalFree, terminalFixed,
            freeRoute, fixedRoute, kind, terminalPair, sameClass⟩ :=
              ihFree childAtom childKind childFree childFixed childPair
          refine ⟨Sum.inl terminal, terminalAtom, terminalFree, terminalFixed,
            ?_, ?_, kind, terminalPair, sameClass⟩
          · apply retained_free_of_readback
            rw [terminalStarSigmaEquiv_inl]
            have decoded := congrArg (terminalStarSigmaEquiv freeTree) freeRoute
            change terminalStarSigmaEquiv freeTree
              ((terminalStarSigmaEquiv freeTree).symm _) = _ at decoded
            rw [Equiv.apply_symm_apply] at decoded
            exact (congrArg (outputOriginalStar data wf selection true) decoded.symm).trans
              freeRead
          · rw [retained_fixed_inl selection freeTree fixedTree fixed childFixed fixedRead,
              fixedRoute]

end

end Boltzmann.Molecule.ActualTerminalRetainedSimplePair
