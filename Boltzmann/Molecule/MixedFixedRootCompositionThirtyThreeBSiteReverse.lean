module

public import Boltzmann.Molecule.MixedFixedRootCompositionTwoC

/-!
# Unselected collision atoms: fixed copies and the reverse correspondence

Locked arXiv:2408.07818v3, Definitions 8.3 and 8.12 (printed pp. 68–72).

For an actual cut of a molecule all of whose UNSELECTED atoms are collision
atoms (hypothesis `allC`), this file generalizes the single-site argument of
`MixedFixedRootCompositionTwoC` to an arbitrary unselected set:

* `twoSite_affected_fixed`: every original bond port of an affected class at
  an unselected atom carries a fixed copy in the actual whole cut (the class
  contains a selected atom, so its segment is broken on the unselected side;
  `p1218_currentCut_cPort_fixed_iff` and `portForm_of_broken_cAtom`);
* `twoSite_affectedNonfixed_free`: every nonfixed whole-cut edge of an
  affected class lies in the free output;
* `twoSite_recovered_diagonal`, `twoSite_recovered_regular`: a free regular
  state and a fixed regular state carrying the Definition 8.12 copied boundary
  of the free state recover an original regular state.

It also records literal readers of the output ports (`twoSite_output_port_*`),
the inherited untouched bottom ends (`twoSite_untouched_bottom`) and the
selected-port fiber of one original bond (`twoSite_selected_same_cut`).

Nonclaims: no statement for unselected oscillator atoms, no measure or law,
no estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputVolume
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutRaw RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutPhaseReader RawIncidence.OvSegment.GeneralCutPhaseEmbedding
open RawIncidence.OvSegment.GeneralCutOriginalFactors RawIncidence.OvSegment.GeneralCutStarData
open RawIncidence.OvSegment.GeneralCutFixedData RawIncidence.OvSegment.GeneralCutArity
open RawIncidence.OvSegment.GeneralCutInheritedEnds
open GeneralCutRawStateRecovery ActualCutStarVectorSplit

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

section Reverse

variable (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)

local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)
local notation "OutT" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "OutF" => MoleculeData.incidence (generalCutOutputData data wf selection false)

/-- **Unselected affected bond ports are fixed.** An original bond port of an
affected class at an unselected collision atom carries a fixed copy of the
actual whole cut. -/
theorem twoSite_affected_fixed
    (allC : ∀ atom : data.incidence.Atom, atom ∉ selection → data.incidence.atomKind atom = .C)
    (port : data.incidence.Port) (unselected : data.incidence.portAtom port ∉ selection)
    (affected : OriginalPortAffected hp selection port) :
    (Whole).edgeForm ((Whole).portEdge port) = .nonemptyEnd .fixed := by
  have member : data.incidence.portAtom port ∈ selectionᶜ := Finset.mem_compl.mpr unselected
  have kind := allC _ unselected
  have formIff := RawIncidence.p1218_currentCut_cPort_fixed_iff hp ha selectionᶜ member kind
  have intact := RawIncidence.p1218_currentCut_segmentIntact_on_remainder hp ha selectionᶜ member
  dsimp only at formIff intact
  rw [compl_compl] at formIff intact
  have broken : ¬ data.incidence.SegmentIntact selectionᶜ (data.incidence.portEdge port) := by
    intro intactOriginal
    obtain ⟨atom, onSegment, chosen⟩ := affected.2.1
    let segment := canonicalOriginalSegment hp
      (data.incidence.maximalOvSegmentOf (data.incidence.portEdge port))
    have edgeMember : data.incidence.portEdge port ∈ segment.edges := by
      apply List.mem_toFinset.mp
      rw [canonicalOriginalSegment_edges]
      exact data.incidence.mem_maximalOvSegmentOf (data.incidence.portEdge port)
    have same := segment.sameMaximalOvSegment_firstEdge_of_mem edgeMember
    change atom ∈ data.incidence.segmentAtoms segment.firstEdge at onSegment
    rw [data.incidence.segmentAtoms_congr same] at onSegment
    exact (Finset.mem_compl.mp (intactOriginal onSegment)) chosen
  have cutForm := formIff.mpr (data.incidence.portForm_of_broken_cAtom broken kind)
  rw [RawIncidence.portForm_of_intact _ intact] at cutForm
  exact cutForm

/-- **Affected nonfixed edges are free.** Every nonfixed whole-cut edge of an
affected class lies in the free output: its unselected ports would carry
fixed copies. -/
theorem twoSite_affectedNonfixed_free
    (allC : ∀ atom : data.incidence.Atom, atom ∉ selection → data.incidence.atomKind atom = .C)
    (edgeClass : AffectedOriginalClass hp selection)
    (localEdge : AffectedClassCutEdge hp ha selection edgeClass)
    (nonfixed : (Whole).edgeForm (generalCutEdgeNaming hp ha selection
      (Sum.inr ⟨edgeClass, localEdge⟩)) ≠ .nonemptyEnd .fixed) :
    GeneralCutEdgeFree data wf selection
      (generalCutEdgeNaming hp ha selection (Sum.inr ⟨edgeClass, localEdge⟩)) := by
  intro port incident
  by_contra outside
  obtain ⟨localPort, samePort, _⟩ :=
    (generalCutRaw_affected_fiber hp ha selection edgeClass localEdge port).mp incident
  have affected : OriginalPortAffected hp selection port := by
    rw [← samePort]
    exact originalPortAffected_of_block hp selection ⟨edgeClass, localPort⟩
  apply nonfixed
  rw [← incident]
  exact twoSite_affected_fixed data wf selection allC port outside affected

private theorem ne_fixed_of_star {N : RawIncidence} {edge : N.Edge}
    (star : edge ∈ N.starEdges) : N.edgeForm edge ≠ .nonemptyEnd .fixed := by
  rcases (N.mem_starEdges edge).mp star with form | form | form <;> rw [form] <;>
    exact fun same => by cases same

/-- Every original bond of an affected class is integrated in the FREE
output (its whole-cut star copy is a free edge). -/
theorem twoSite_originalStarSide_affected
    (allC : ∀ atom : data.incidence.Atom, atom ∉ selection → data.incidence.atomKind atom = .C)
    (edgeClass : AffectedOriginalClass hp selection)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val)) :
    OriginalStarSide data wf selection ⟨bond.val.val,
      (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩ = true := by
  let localEdge := affectedBondNonfixedEquiv hp ha selection edgeClass bond
  let whole : Definition73StarEdge (Whole) :=
    generalCutStarNamedEquiv hp ha selection
      ⟨Sum.inr ⟨edgeClass, localEdge.val⟩, localEdge.property⟩
  have label : generalCutStarEdgeEquiv hp ha selection whole =
      ⟨bond.val.val, (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩ :=
    Subtype.ext (generalCutStarEdgeEquiv_affected_original hp ha selection edgeClass bond)
  have free : GeneralCutEdgeFree data wf selection whole.val :=
    twoSite_affectedNonfixed_free data wf selection allC edgeClass localEdge.val
      (ne_fixed_of_star whole.property)
  have symmRead : (generalCutOutputOriginalStarSumEquiv data wf selection).symm
      ⟨bond.val.val, (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩ =
        (generalCutOutputStarSumEquiv data wf selection).symm whole := by
    apply (generalCutOutputOriginalStarSumEquiv data wf selection).injective
    rw [Equiv.apply_symm_apply]
    exact label.symm.trans (congrArg (generalCutStarEdgeEquiv hp ha selection)
      ((generalCutOutputStarSumEquiv data wf selection).apply_symm_apply whole).symm)
  unfold OriginalStarSide
  rw [symmRead]
  rcases split : (generalCutOutputStarSumEquiv data wf selection).symm whole with child | child
  · rfl
  · exfalso
    have back : generalCutOutputStarSumEquiv data wf selection (Sum.inr child) = whole := by
      rw [← split, Equiv.apply_symm_apply]
    have read := generalCutOutputStarSumEquiv_inr_val data wf selection child
    rw [back] at read
    have property := (generalCutOutputEdgeEquiv data wf selection false child.val).property
    rw [← read] at property
    exact absurd free (of_decide_eq_false property)

/-- **Recovered diagonal.** For a free regular state, the original state
recovered from it and ANY fixed state is constant on every affected original
bond class. -/
theorem twoSite_recovered_diagonal
    (allC : ∀ atom : data.incidence.Atom, atom ∉ selection → data.incidence.atomKind atom = .C)
    (pA : (OutT).Definition73AtomBranchPresentationFamily) (epsilon : ℝ) {d : ℕ}
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (fixed : Definition73AllEdgeRealAssociatedVariables d (OutF))
    (regular : ∀ atom, free ∈ (pA atom).definition73RegularContactStateSet epsilon) :
    OriginalAffectedBondDiagonal hp selection d
      (recoverOriginalCutPair data wf selection d (free, fixed)).1 := by
  intro edgeClass first second
  have read : ∀ bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val),
      (recoverOriginalCutPair data wf selection d (free, fixed)).1 bond.val.val =
        free.1 ((outputStarOriginalSubtypeEquiv data wf selection true).symm
          ⟨⟨bond.val.val, (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩,
            twoSite_originalStarSide_affected data wf selection allC edgeClass bond⟩).val := by
    intro bond
    let star : Definition73StarEdge data.incidence :=
      ⟨bond.val.val, (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩
    let child := (outputStarOriginalSubtypeEquiv data wf selection true).symm
      ⟨star, twoSite_originalStarSide_affected data wf selection allC edgeClass bond⟩
    have childRead : (outputStarOriginalSubtypeEquiv data wf selection true child).val = star := by
      simp only [child, Equiv.apply_symm_apply]
    have wholeRead : (generalCutStarEdgeEquiv hp ha selection).symm star =
        generalCutOutputStarSumEquiv data wf selection (Sum.inl child) := by
      rw [Equiv.symm_apply_eq]
      exact childRead.symm
    rw [recoverOriginalCutPair_eq_wholeOf]
    change recoverOriginalPhases hp ha selection d (wholeOf data wf selection (free, fixed)).1
      star.val = _
    rw [recoverOriginalPhases_star, wholeRead, generalCutOutputStarSumEquiv_inl_val]
    change Sum.elim free.1 fixed.1 ((generalCutOutputEdgeSumEquiv data wf selection).symm
      (generalCutOutputEdgeEquiv data wf selection true child.val).val) = free.1 child.val
    rw [← generalCutOutputEdgeSumEquiv_inl, Equiv.symm_apply_apply]
    rfl
  rw [read first, read second]
  let segment := canonicalOriginalSegment hp edgeClass.val
  have firstMember : first.val.val ∈ segment.edges :=
    (RawIncidence.OvSegment.mem_bondsInSegment segment first.val).mp first.property
  have secondMember : second.val.val ∈ segment.edges :=
    (RawIncidence.OvSegment.mem_bondsInSegment segment second.val).mp second.property
  have same : data.incidence.SameMaximalOvSegment first.val.val second.val.val :=
    data.incidence.sameMaximalOvSegment_trans
      (data.incidence.sameMaximalOvSegment_symm
        (segment.sameMaximalOvSegment_firstEdge_of_mem firstMember))
      (segment.sameMaximalOvSegment_firstEdge_of_mem secondMember)
  have firstNonempty : data.incidence.edgeForm first.val.val ≠ .emptyEnd := by
    rw [first.val.property]
    exact fun equal => by cases equal
  have secondNonempty : data.incidence.edgeForm second.val.val ≠ .emptyEnd := by
    rw [second.val.property]
    exact fun equal => by cases equal
  have classes := ActualFreeChildClassPreservation.actual_free_child_same_class data wf selection
    ⟨first.val.val, (data.incidence.mem_starEdges _).mpr (Or.inl first.val.property)⟩
    ⟨second.val.val, (data.incidence.mem_starEdges _).mpr (Or.inl second.val.property)⟩
    firstNonempty secondNonempty same
    (twoSite_originalStarSide_affected data wf selection allC edgeClass first)
    (twoSite_originalStarSide_affected data wf selection allC edgeClass second)
  exact (generalCutOutputData_wellFormed data wf selection true).linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    pA epsilon free regular classes.2.2

/-- **Reverse correspondence.** A free regular state and a fixed regular state
carrying the copied boundary of the free state recover an original regular
state. -/
theorem twoSite_recovered_regular (full : data.IsFull)
    (allC : ∀ atom : data.incidence.Atom, atom ∉ selection → data.incidence.atomKind atom = .C)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (pA : (OutT).Definition73AtomBranchPresentationFamily)
    (pB : (OutF).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) {d : ℕ}
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (fixed : Definition73AllEdgeRealAssociatedVariables d (OutF))
    (freeRegular : ∀ atom, free ∈ (pA atom).definition73RegularContactStateSet epsilon)
    (fixedRegular : ∀ atom, fixed ∈ (pB atom).definition73RegularContactStateSet epsilon)
    (copied : ∀ edge : Definition73FixedEdge (OutF),
      fixed.1 edge.val = copiedBoundary data wf selection full d free edge) :
    ∀ atom, recoverOriginalCutPair data wf selection d (free, fixed) ∈
      (presentations atom).definition73RegularContactStateSet epsilon := by
  let whole := wholeOf data wf selection (free, fixed)
  have freeRead : generalCutOutputState data wf selection true whole = free :=
    outputState_wholeOf_true data wf selection (free, fixed)
  have fixedRead : generalCutOutputState data wf selection false whole = fixed :=
    outputState_wholeOf_false data wf selection (free, fixed)
  have wholeRegular : ∀ atom, whole ∈
      (generalCutOriginalBranchPresentationFamily hp ha selection presentations
        atom).definition73RegularContactStateSet epsilon := by
    apply (wholeRegular_iff_outputs data wf selection _ pA pB epsilon whole).mpr
    rw [freeRead, fixedRead]
    exact ⟨freeRegular, fixedRegular⟩
  have agree : NewFixedCopiesAgree hp ha selection d whole.1 := by
    apply (newFixedCopiesAgree_iff data wf selection full whole).mpr
    rw [freeRead, fixedRead]
    exact copied
  have read : generalCutOriginalState hp ha selection
      (recoverOriginalCutPair data wf selection d (free, fixed)) = whole := by
    rw [recoverOriginalCutPair_eq_wholeOf]
    exact Prod.ext (generalCutPhaseReader_recover_of_agree hp ha selection d whole.1 agree) rfl
  have diagonal := twoSite_recovered_diagonal data wf selection allC pA epsilon free fixed
    freeRegular
  intro atom
  have iff := originalState_regular_iff_of_diagonal data wf selection presentations epsilon _
    diagonal atom
  rw [read] at iff
  exact iff.mp (wholeRegular atom)

/-! ## Literal readers -/

/-- The whole-cut edge of an output port is the whole-cut edge at its
literal original port. -/
theorem twoSite_output_port_edge (side : Bool)
    (port : (generalCutOutputData data wf selection side).incidence.Port) :
    (generalCutOutputEdgeEquiv data wf selection side
      ((generalCutOutputData data wf selection side).incidence.portEdge port)).val =
      (Whole).portEdge (generalCutOutputPortEquiv data wf selection side port).val := by
  let r := generalCutOutputRealization data wf selection side
  have mapped := r.portEdge_map (r.portEquiv.symm port)
  rw [r.portEquiv.apply_symm_apply] at mapped
  exact (congrArg (fun edge => (r.edgeEquiv.symm edge).val) mapped).trans
    (congrArg Subtype.val (r.edgeEquiv.symm_apply_apply (r.portEquiv.symm port).edge))

/-- An output port keeps its original side. -/
theorem twoSite_output_port_side (side : Bool)
    (port : (generalCutOutputData data wf selection side).incidence.Port) :
    (generalCutOutputData data wf selection side).incidence.portSide port =
      data.incidence.portSide (generalCutOutputPortEquiv data wf selection side port).val := by
  let r := generalCutOutputRealization data wf selection side
  have mapped := r.portSide_map (r.portEquiv.symm port)
  rw [r.portEquiv.apply_symm_apply] at mapped
  exact mapped

/-- An output port keeps its original atom. -/
theorem twoSite_output_port_atom (side : Bool)
    (port : (generalCutOutputData data wf selection side).incidence.Port) :
    (generalCutOutputAtomEquiv data wf selection side
      ((generalCutOutputData data wf selection side).incidence.portAtom port)).val =
      data.incidence.portAtom (generalCutOutputPortEquiv data wf selection side port).val := by
  obtain ⟨_, owner, _, _, _⟩ :=
    RawIncidence.p1218_actual_output_literal_decoders data wf selection side
  exact (owner port).symm

/-- The edge form at an output port is the whole-cut edge form at its
literal original port. -/
theorem twoSite_output_port_form (side : Bool)
    (port : (generalCutOutputData data wf selection side).incidence.Port) :
    (generalCutOutputData data wf selection side).incidence.edgeForm
        ((generalCutOutputData data wf selection side).incidence.portEdge port) =
      (Whole).edgeForm ((Whole).portEdge (generalCutOutputPortEquiv data wf selection side port).val) := by
  rw [← generalCutOutputEdgeEquiv_edgeForm, twoSite_output_port_edge]

/-- An untouched whole-cut bottom end is a retained original bottom end. -/
theorem twoSite_untouched_bottom (edge : UntouchedOriginalEdge hp selection)
    (bottom : (Whole).IsBottomEnd (generalCutEdgeNaming hp ha selection (Sum.inl edge))) :
    ∃ original : data.incidence.BottomEnd,
      (generalCutBottomEndEmbedding hp ha selection original).val =
        generalCutEdgeNaming hp ha selection (Sum.inl edge) := by
  have originalBottom : data.incidence.IsBottomEnd edge.val := by
    rw [data.incidence.isBottomEnd_iff, data.incidence.mem_endEdges]
    change (generalCutRaw hp ha selection).IsBottomEnd
      (generalCutEdgeNaming hp ha selection (Sum.inl edge)) at bottom
    rw [RawIncidence.isBottomEnd_iff, RawIncidence.mem_endEdges,
      generalCutRaw_untouched_edgeForm, generalCutRaw_untouched_ports] at bottom
    exact bottom
  exact ⟨⟨edge.val, originalBottom⟩, rfl⟩

/-- Two original opposite ports of one bond at selected atoms read the same
whole-cut edge (the selected-port fiber). -/
theorem twoSite_selected_same_cut
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (cut : Finset M.Atom) (first last : M.Port)
    (firstSide : M.portSide first = .bottom) (lastSide : M.portSide last = .top)
    (firstSelected : M.portAtom first ∈ cut) (lastSelected : M.portAtom last ∈ cut)
    (same : M.portEdge first = M.portEdge last) :
    (generalCutIncidence path acyclic cut).portEdge first =
      (generalCutIncidence path acyclic cut).portEdge last := by
  let segment := M.maximalOvSegmentOf (M.portEdge first)
  have firstMember : M.portEdge first ∈ segment.val := M.mem_maximalOvSegmentOf _
  have lastMember : M.portEdge last ∈ segment.val := by
    rw [← same]
    exact firstMember
  have adjacent := (OriginalSelectedAdjacentPorts.original_opposite_ports_same_edge_iff_adjacent
    path acyclic segment first last firstMember lastMember firstSide lastSide).mp same
  apply (CanonicalSelectedCutPortFiber.selected_port_fiber_iff path acyclic cut segment
    first last firstMember lastMember firstSide lastSide firstSelected lastSelected).mpr
  exact ⟨by omega, fun middle below above => by omega⟩

/-- With a full parent, a port whose whole-cut edge is fixed is affected. -/
theorem twoSite_fixed_affected (full : data.IsFull) (port : data.incidence.Port)
    (fixed : (Whole).edgeForm ((Whole).portEdge port) = .nonemptyEnd .fixed) :
    OriginalPortAffected hp selection port := by
  by_contra untouched
  have named := generalCutRaw_portEdge_untouched hp ha selection port untouched
  have form := generalCutRaw_untouched_edgeForm hp ha selection
    ⟨data.incidence.portEdge port, untouched⟩
  rw [← named] at form
  change (Whole).edgeForm ((Whole).portEdge port) = _ at form
  rw [fixed] at form
  exact (data.incidence.isFull_iff_no_fixedEnd.mp full _) form.symm

end Reverse

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
