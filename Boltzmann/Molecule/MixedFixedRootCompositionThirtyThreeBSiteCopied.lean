module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBSiteEnds
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBCausal

/-!
# The copied boundary of a two-ends cut and its causality

Locked arXiv:2408.07818v3, Definitions 8.3 and 8.12 (printed pp. 68–72).

For the actual cut of a FULL parent whose fixed output carries `TwoEndsData`
(`F` above `G`, fixed top at `F`, fixed bottom at `G`):

* `TwoEndsData.copiedTop`: for a free state regular at every atom, the
  Definition 8.12 copied boundary at the fixed top is the phase of the new
  free bottom end `freeBottom` (the class anchor of `e₀` and `freeBottom` lie
  in one native class of the free output);
* `TwoEndsData.copiedBottom`: likewise the copied boundary at the fixed bottom
  is the phase of `upperEdge` (`eA`), the free-output edge at the top port of
  `e₁`;
* `TwoEndsData.recover_topBond`, `TwoEndsData.recover_bottomBond`: for ALL
  free and fixed states, the recovered original state reads `e₀` at
  `freeBottom` and `e₁` at `upperEdge`;
* `TwoEndsData.causal`: two regular free states agreeing on every free bottom
  end other than `freeBottom` have the same copied bottom. The atom carrying
  `freeBottom` lies above `F`, hence above `G` and the atom of `eA`, so it is
  not in the causal down-closure of that atom (original acyclicity, through
  the reflected parent paths of the cut).

Nonclaims: no measure, law or estimate; regularity of the free states is a
hypothesis wherever it is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutRaw RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutArity RawIncidence.OvSegment.GeneralCutStarData
open RawIncidence.OvSegment.GeneralCutFixedData RawIncidence.OvSegment.GeneralCutParent
open RawIncidence.OvSegment.GeneralCutAnchors RawIncidence.OvSegment.GeneralCutPhaseEmbedding
open GeneralCutRawStateRecovery ActualCutStarVectorSplit ActualNativeFreeSpine

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-! ## Causal children are parent steps -/

/-- A literal causal child is a parent step in the other direction. -/
theorem twoSite_causalChild_parent {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (P : M.Definition73AtomBranchPresentationFamily) {child parent : M.Atom}
    (step : CausalChild P child parent) : M.Parent parent child := by
  obtain ⟨slot, port, member, shared⟩ := step
  have bottomInc : M.EdgeAtAtomOnSide parent .bottom (M.portEdge port) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, ((M.mem_bottomPortsAt _ _).mp member).1,
      ((M.mem_bottomPortsAt _ _).mp member).2, rfl⟩
  have topInc : M.EdgeAtAtomOnSide child .top (M.portEdge port) := by
    rw [← shared]
    exact (P child).topEdgeAtSlot_incidence slot
  exact ⟨M.portEdge port, hpath.edgeForm_eq_bond_of_bottom_top_incidence bottomInc topInc,
    bottomInc, topInc⟩

/-- An iterated causal child is an iterated parent step in the other
direction. -/
theorem twoSite_causal_transGen_parent {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (P : M.Definition73AtomBranchPresentationFamily) {x y : M.Atom}
    (path : Relation.TransGen (CausalChild P) x y) : Relation.TransGen M.Parent y x := by
  induction path with
  | single step => exact .single (twoSite_causalChild_parent hpath P step)
  | tail _ step ih => exact Relation.TransGen.head (twoSite_causalChild_parent hpath P step) ih

/-! ## Native classes of the free output -/

section Free

variable (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)

local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)
local notation "OutT" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "awf" => generalCutOutputData_wellFormed data wf selection true

/-- The original label of a free star edge read through an affected cut edge
is a bond of that class. -/
theorem twoSite_free_named_original (child : Definition73StarEdge (OutT))
    (edgeClass : AffectedOriginalClass hp selection)
    (localEdge : AffectedClassCutEdge hp ha selection edgeClass)
    (named : (generalCutOutputEdgeEquiv data wf selection true child.val).val =
      generalCutEdgeNaming hp ha selection (Sum.inr ⟨edgeClass, localEdge⟩)) :
    data.incidence.edgeForm
        (outputStarOriginalSubtypeEquiv data wf selection true child).val.val = .bond ∧
      data.incidence.maximalOvSegmentOf
        (outputStarOriginalSubtypeEquiv data wf selection true child).val.val = edgeClass.val := by
  let whole := generalCutOutputStarSumEquiv data wf selection (Sum.inl child)
  have wholeVal : whole.val =
      generalCutEdgeNaming hp ha selection (Sum.inr ⟨edgeClass, localEdge⟩) :=
    (generalCutOutputStarSumEquiv_inl_val data wf selection child).trans named
  have nonfixed : generalCutCarrierEdgeForm hp ha selection (Sum.inr ⟨edgeClass, localEdge⟩) ≠
      .nonemptyEnd .fixed := by
    intro fixedForm
    have form : (Whole).edgeForm (generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨edgeClass, localEdge⟩)) = .nonemptyEnd .fixed := by
      change (generalCutRaw hp ha selection).edgeForm _ = _
      rw [generalCutRaw_edgeForm_named]
      exact fixedForm
    have star := whole.property
    rw [wholeVal] at star
    rcases ((Whole).mem_starEdges _).mp star with impossible | impossible | impossible <;>
      rw [form] at impossible <;> cases impossible
  let output : AffectedNonfixedCutEdge hp ha selection edgeClass := ⟨localEdge, nonfixed⟩
  let bond := (affectedBondNonfixedEquiv hp ha selection edgeClass).symm output
  have wholeNamed : whole = generalCutStarNamedEquiv hp ha selection
      ⟨Sum.inr ⟨edgeClass, output.val⟩, output.property⟩ := Subtype.ext wholeVal
  have read : (outputStarOriginalSubtypeEquiv data wf selection true child).val.val =
      bond.val.val := by
    change (generalCutStarEdgeEquiv hp ha selection whole).val = _
    rw [wholeNamed, generalCutStarEdgeEquiv_affected]
  rw [read]
  refine ⟨bond.val.property, ?_⟩
  apply (data.incidence.existsUnique_maximalOvSegment bond.val.val).unique
    (data.incidence.mem_maximalOvSegmentOf bond.val.val)
  rw [← canonicalOriginalSegment_edges hp edgeClass.val]
  exact List.mem_toFinset.mpr ((mem_bondsInSegment _ _).mp bond.property)

/-- Two free star edges read through affected cut edges of the same original
class lie in one native class of the free output. -/
theorem twoSite_free_same_segment (first second : Definition73StarEdge (OutT))
    (firstClass secondClass : AffectedOriginalClass hp selection)
    (firstEdge : AffectedClassCutEdge hp ha selection firstClass)
    (secondEdge : AffectedClassCutEdge hp ha selection secondClass)
    (firstNamed : (generalCutOutputEdgeEquiv data wf selection true first.val).val =
      generalCutEdgeNaming hp ha selection (Sum.inr ⟨firstClass, firstEdge⟩))
    (secondNamed : (generalCutOutputEdgeEquiv data wf selection true second.val).val =
      generalCutEdgeNaming hp ha selection (Sum.inr ⟨secondClass, secondEdge⟩))
    (sameClass : firstClass.val = secondClass.val) :
    (OutT).SameMaximalOvSegment first.val second.val := by
  let e := outputStarOriginalSubtypeEquiv data wf selection true
  have firstInfo := twoSite_free_named_original data wf selection first firstClass firstEdge
    firstNamed
  have secondInfo := twoSite_free_named_original data wf selection second secondClass secondEdge
    secondNamed
  have firstNonempty : data.incidence.edgeForm (e first).val.val ≠ .emptyEnd := by
    rw [firstInfo.1]
    decide
  have secondNonempty : data.incidence.edgeForm (e second).val.val ≠ .emptyEnd := by
    rw [secondInfo.1]
    decide
  have same : data.incidence.SameMaximalOvSegment (e first).val.val (e second).val.val := by
    apply (data.incidence.maximalOvSegmentEdges_eq_iff _ _).mp
    exact congrArg Subtype.val (firstInfo.2.trans (sameClass.trans secondInfo.2.symm))
  have result := ActualFreeChildClassPreservation.actual_free_child_same_class data wf selection
    (e first).val (e second).val firstNonempty secondNonempty same
    (e first).property (e second).property
  have sameChild := result.2.2
  change (OutT).SameMaximalOvSegment (e.symm (e first)).val (e.symm (e second)).val at sameChild
  simpa only [Equiv.symm_apply_apply] using sameChild

/-- Every edge of the free output of a full parent is integrated. -/
theorem twoSite_free_star (full : data.IsFull) (edge : (OutT).Edge) : edge ∈ (OutT).starEdges := by
  by_contra notStar
  have fixed := ((OutT).not_mem_starEdges_iff_mem_fixedEndEdges edge).mp notStar
  exact ((OutT).isFull_iff_no_fixedEnd.mp
    (ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf selection full) edge)
    (((OutT).mem_fixedEndEdges edge).mp fixed)

/-- The whole-cut edge at an affected port is a cut edge of the port's own
original class. -/
theorem twoSite_affected_named (port : data.incidence.Port)
    (affected : OriginalPortAffected hp selection port) :
    ∃ (edgeClass : AffectedOriginalClass hp selection)
      (localEdge : AffectedClassCutEdge hp ha selection edgeClass),
      (Whole).portEdge port = generalCutEdgeNaming hp ha selection (Sum.inr ⟨edgeClass, localEdge⟩) ∧
        edgeClass.val = data.incidence.maximalOvSegmentOf (data.incidence.portEdge port) :=
  ⟨⟨_, affected.2⟩, affectedClassPortEdge hp ha selection ⟨_, affected.2⟩
      (affectedPortInCanonicalSegment hp selection port affected),
    generalCutRaw_portEdge_affected hp ha selection
      ⟨⟨_, affected.2⟩, affectedPortInCanonicalSegment hp selection port affected⟩, rfl⟩

/-- A cut edge of a known class at a port fixes the original class of the
port. -/
theorem twoSite_port_class (port : data.incidence.Port)
    (edgeClass : AffectedOriginalClass hp selection)
    (localEdge : AffectedClassCutEdge hp ha selection edgeClass)
    (named : (Whole).portEdge port =
      generalCutEdgeNaming hp ha selection (Sum.inr ⟨edgeClass, localEdge⟩)) :
    data.incidence.maximalOvSegmentOf (data.incidence.portEdge port) = edgeClass.val := by
  obtain ⟨localPort, samePort, _⟩ :=
    (generalCutRaw_affected_fiber hp ha selection edgeClass localEdge port).mp named
  rw [← samePort]
  exact original_class_of_canonical_bond_port hp edgeClass.val localPort

/-- The reassembled whole-cut state reads a free-output edge from the free
state. -/
theorem twoSite_wholeOf_free {d : ℕ}
    (pair : Definition73AllEdgeRealAssociatedVariables d (OutT) ×
      Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf selection false).incidence)
    (edge : (OutT).Edge) :
    (wholeOf data wf selection pair).1
        (generalCutOutputEdgeEquiv data wf selection true edge).val = pair.1.1 edge := by
  change Sum.elim pair.1.1 pair.2.1 ((generalCutOutputEdgeSumEquiv data wf selection).symm
    (generalCutOutputEdgeEquiv data wf selection true edge).val) = pair.1.1 edge
  rw [← generalCutOutputEdgeSumEquiv_inl, Equiv.symm_apply_apply]
  rfl

/-- The class anchor of the fixed copy at a whole-cut fixed edge reads the
original class of any port of that fixed edge. -/
theorem twoSite_fixed_class
    (edge : Definition73FixedEdge (generalCutOutputData data wf selection false).incidence)
    (port : data.incidence.Port)
    (read : (generalCutOutputEdgeEquiv data wf selection false edge.val).val = (Whole).portEdge port)
    (edgeClass : AffectedOriginalClass hp selection)
    (copy : AffectedFixedCopy hp ha selection edgeClass)
    (named : generalCutFixedEdgeEquiv hp ha selection
      (generalCutOutputFixedEdge data wf selection false edge) = Sum.inr ⟨edgeClass, copy⟩) :
    data.incidence.maximalOvSegmentOf (data.incidence.portEdge port) = edgeClass.val := by
  have namedVal : (Whole).portEdge port =
      generalCutEdgeNaming hp ha selection (Sum.inr ⟨edgeClass, Sum.inr copy⟩) := by
    rw [← read]
    exact (congrArg Subtype.val ((Equiv.eq_symm_apply _).mpr named)).trans
      (generalCutFixedEdgeEquiv_symm_new_val hp ha selection edgeClass copy)
  exact twoSite_port_class data wf selection port edgeClass _ namedVal

end Free

/-! ## The two fixed ends of the leaf -/

namespace TwoEndsData

variable {data : MoleculeData} {wf : data.WellFormed} {selection : Finset data.incidence.Atom}

local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)
local notation "OutT" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "OutF" => MoleculeData.incidence (generalCutOutputData data wf selection false)
local notation "awf" => generalCutOutputData_wellFormed data wf selection true

variable (ends : TwoEndsData (generalCutOutputData data wf selection false))

/-- **The copied top.** For a free state regular at every atom, the copied
boundary at the fixed top is the phase of the new free bottom end. -/
theorem copiedTop (full : data.IsFull) {d : ℕ} (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (regular : ∀ atom, free ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) :
    copiedBoundary data wf selection full d free ⟨ends.topEdge, ends.topEdge_fixed⟩ =
      free.1 (ends.freeBottom full).1 := by
  obtain ⟨edgeClass, copy, named⟩ := fixedEdge_new_of_full data wf selection full
    (generalCutOutputFixedEdge data wf selection false ⟨ends.topEdge, ends.topEdge_fixed⟩)
  rw [copiedBoundary_apply data wf selection full free _ edgeClass copy named]
  have anchorClass := twoSite_fixed_class data wf selection ⟨ends.topEdge, ends.topEdge_fixed⟩
    ends.topOriginal ends.topEdge_whole edgeClass copy named
  obtain ⟨lowerClass, lowerEdge, lowerNamed, lowerClassEq⟩ :=
    twoSite_affected_named data wf selection (ends.topLower full) (ends.topLower_affected full)
  have anchorRead : (generalCutOutputEdgeEquiv data wf selection true
      (generalCutAnchorFreeStar data wf selection edgeClass).val).val =
      generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨edgeClass, Sum.inl (affectedAnchorOutput hp ha selection edgeClass)⟩) :=
    congrArg Subtype.val (generalCutAnchorFreeStar_whole data wf selection edgeClass)
  let bottomStar : Definition73StarEdge (OutT) :=
    ⟨(ends.freeBottom full).1, twoSite_free_star data wf selection full _⟩
  have bottomRead : (generalCutOutputEdgeEquiv data wf selection true bottomStar.val).val =
      generalCutEdgeNaming hp ha selection (Sum.inr ⟨lowerClass, lowerEdge⟩) :=
    (ends.freeBottom_whole full).trans lowerNamed
  have sameClass : edgeClass.val = lowerClass.val := by
    rw [lowerClassEq, ends.topLower_edge full, anchorClass]
  exact (awf).linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    (canonicalFamily awf) epsilon free regular
    (twoSite_free_same_segment data wf selection _ bottomStar edgeClass lowerClass _ lowerEdge
      anchorRead bottomRead sameClass)

/-- **The copied bottom.** For a free state regular at every atom, the copied
boundary at the fixed bottom is the phase of `upperEdge` (`eA`), the
free-output edge at the top port of `e₁`. -/
theorem copiedBottom (full : data.IsFull) {d : ℕ} (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (regular : ∀ atom, free ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) :
    copiedBoundary data wf selection full d free ⟨ends.bottomEdge.1, ends.bottomEdge_fixed⟩ =
      free.1 (ends.upperEdge full) := by
  obtain ⟨edgeClass, copy, named⟩ := fixedEdge_new_of_full data wf selection full
    (generalCutOutputFixedEdge data wf selection false
      ⟨ends.bottomEdge.1, ends.bottomEdge_fixed⟩)
  rw [copiedBoundary_apply data wf selection full free _ edgeClass copy named]
  have anchorClass := twoSite_fixed_class data wf selection
    ⟨ends.bottomEdge.1, ends.bottomEdge_fixed⟩ ends.bottomOriginal ends.bottomEdge_whole
    edgeClass copy named
  obtain ⟨upperClass, upperLocal, upperNamed, upperClassEq⟩ :=
    twoSite_affected_named data wf selection (ends.bottomUpper full) (ends.bottomUpper_affected full)
  have anchorRead : (generalCutOutputEdgeEquiv data wf selection true
      (generalCutAnchorFreeStar data wf selection edgeClass).val).val =
      generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨edgeClass, Sum.inl (affectedAnchorOutput hp ha selection edgeClass)⟩) :=
    congrArg Subtype.val (generalCutAnchorFreeStar_whole data wf selection edgeClass)
  let upperStar : Definition73StarEdge (OutT) :=
    ⟨ends.upperEdge full, twoSite_free_star data wf selection full _⟩
  have upperRead : (generalCutOutputEdgeEquiv data wf selection true upperStar.val).val =
      generalCutEdgeNaming hp ha selection (Sum.inr ⟨upperClass, upperLocal⟩) :=
    (ends.upperEdge_whole full).trans upperNamed
  have sameClass : edgeClass.val = upperClass.val := by
    rw [upperClassEq, ends.bottomUpper_edge full, anchorClass]
  exact (awf).linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    (canonicalFamily awf) epsilon free regular
    (twoSite_free_same_segment data wf selection _ upperStar edgeClass upperClass _ upperLocal
      anchorRead upperRead sameClass)

/-- **Pointwise reading of `e₀`.** For ALL free and fixed states, the
recovered original state reads `e₀` at the new free bottom end. -/
theorem recover_topBond (full : data.IsFull) {d : ℕ}
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (fixed : Definition73AllEdgeRealAssociatedVariables d (OutF)) :
    (recoverOriginalCutPair data wf selection d (free, fixed)).1 (ends.topBond full).val =
      free.1 (ends.freeBottom full).1 := by
  let star : Definition73StarEdge data.incidence :=
    ⟨(ends.topBond full).val, (data.incidence.mem_starEdges _).mpr
      (Or.inl (ends.topBond full).property)⟩
  rw [recoverOriginalCutPair_eq_wholeOf]
  change recoverOriginalPhases hp ha selection d (wholeOf data wf selection (free, fixed)).1
    star.val = _
  rw [recoverOriginalPhases_star, (ends.topLower_facts full).2.2 star rfl,
    ← ends.freeBottom_whole full]
  exact twoSite_wholeOf_free data wf selection (free, fixed) _

/-- **Pointwise reading of `e₁`.** For ALL free and fixed states, the
recovered original state reads `e₁` at `upperEdge` (`eA`). -/
theorem recover_bottomBond (full : data.IsFull) {d : ℕ}
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (fixed : Definition73AllEdgeRealAssociatedVariables d (OutF)) :
    (recoverOriginalCutPair data wf selection d (free, fixed)).1 (ends.bottomBond full).val =
      free.1 (ends.upperEdge full) := by
  let star : Definition73StarEdge data.incidence :=
    ⟨(ends.bottomBond full).val, (data.incidence.mem_starEdges _).mpr
      (Or.inl (ends.bottomBond full).property)⟩
  rw [recoverOriginalCutPair_eq_wholeOf]
  change recoverOriginalPhases hp ha selection d (wholeOf data wf selection (free, fixed)).1
    star.val = _
  rw [recoverOriginalPhases_star, (ends.bottomUpper_facts full).2 star rfl,
    ← ends.upperEdge_whole full]
  exact twoSite_wholeOf_free data wf selection (free, fixed) _

/-- The atom carrying the new free bottom end is not in the causal
down-closure of the atom carrying `eA`: it lies above `F`, hence above `G`
and above that atom. -/
theorem freePort_not_mem_downClosure (full : data.IsFull) :
    (OutT).portAtom (ends.freePort full) ∉
      causalDownClosure (canonicalFamily awf) ((OutT).portAtom (ends.upperPort full)) := by
  intro member
  have cRead : (generalCutOutputAtomEquiv data wf selection true
      ((OutT).portAtom (ends.freePort full))).val =
      data.incidence.portAtom (ends.topLower full) := by
    rw [twoSite_output_port_atom, ends.freePort_read full]
  have aRead : (generalCutOutputAtomEquiv data wf selection true
      ((OutT).portAtom (ends.upperPort full))).val =
      data.incidence.portAtom (ends.bottomUpper full) := by
    rw [twoSite_output_port_atom, ends.upperPort_read full]
  have parentC : data.incidence.Parent (data.incidence.portAtom (ends.topLower full))
      (data.incidence.portAtom ends.topOriginal) :=
    ⟨(ends.topBond full).val, (ends.topBond full).property,
      (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
        ⟨ends.topLower full, rfl, ends.topLower_side full, ends.topLower_edge full⟩,
      (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
        ⟨ends.topOriginal, rfl, ends.topOriginal_side, rfl⟩⟩
  have parentA : data.incidence.Parent (data.incidence.portAtom ends.bottomOriginal)
      (data.incidence.portAtom (ends.bottomUpper full)) :=
    ⟨(ends.bottomBond full).val, (ends.bottomBond full).property,
      (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
        ⟨ends.bottomOriginal, rfl, ends.bottomOriginal_side, rfl⟩,
      (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
        ⟨ends.bottomUpper full, rfl, ends.bottomUpper_side full, ends.bottomUpper_edge full⟩⟩
  have leaf := ends.leaf_transGen_parent
  rw [← ends.topOriginal_atom, ← ends.bottomOriginal_atom] at leaf
  have chain : Relation.TransGen data.incidence.Parent
      (data.incidence.portAtom (ends.topLower full))
      (data.incidence.portAtom (ends.bottomUpper full)) :=
    ((Relation.TransGen.single parentC).trans leaf).tail parentA
  rcases member with same | below
  · have equal : data.incidence.portAtom (ends.topLower full) =
        data.incidence.portAtom (ends.bottomUpper full) := by
      rw [← cRead, ← aRead, same]
    rw [equal] at chain
    exact ha _ chain
  · have freeChain := twoSite_causal_transGen_parent (awf).linePathWellFormed
      (canonicalFamily awf) below
    have wholeChain := ((generalCutOutputRealization data wf selection true).precedes_iff_source
      ((OutT).portAtom (ends.freePort full)) ((OutT).portAtom (ends.upperPort full))).mp freeChain
    have originalChain := generalCutRaw_transGen_parent_original hp ha selection _ _ wholeChain
    change Relation.TransGen data.incidence.Parent
      (generalCutOutputAtomEquiv data wf selection true
        ((OutT).portAtom (ends.upperPort full))).val
      (generalCutOutputAtomEquiv data wf selection true
        ((OutT).portAtom (ends.freePort full))).val at originalChain
    rw [aRead, cRead] at originalChain
    exact ha _ (chain.trans originalChain)

/-- **Causality of the copied bottom.** Two free states regular at every atom
and agreeing on every free bottom end other than `freeBottom` have the same
copied bottom. -/
theorem causal (full : data.IsFull) {d : ℕ} (epsilon : ℝ)
    (first second : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (firstRegular : ∀ atom,
      first ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon)
    (secondRegular : ∀ atom,
      second ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon)
    (agree : ∀ edge : {edge : (OutT).BottomEnd // edge ≠ ends.freeBottom full},
      first.1 edge.1.1 = second.1 edge.1.1) :
    copiedBoundary data wf selection full d first ⟨ends.bottomEdge.1, ends.bottomEdge_fixed⟩ =
      copiedBoundary data wf selection full d second ⟨ends.bottomEdge.1, ends.bottomEdge_fixed⟩ := by
  rw [ends.copiedBottom full epsilon first firstRegular,
    ends.copiedBottom full epsilon second secondRegular]
  have upperMem : ends.upperPort full ∈
      (OutT).topPortsAt ((OutT).portAtom (ends.upperPort full)) :=
    ((OutT).mem_topPortsAt _ _).mpr ⟨rfl, ends.upperPort_side full⟩
  have bottoms : ∀ atom ∈ causalDownClosure (canonicalFamily awf)
      ((OutT).portAtom (ends.upperPort full)), ∀ port ∈ (OutT).bottomPortsAt atom,
        (OutT).IsBottomEnd ((OutT).portEdge port) →
          first.1 ((OutT).portEdge port) = second.1 ((OutT).portEdge port) := by
    intro atom member port portMember isBottom
    have notNew : (⟨(OutT).portEdge port, isBottom⟩ : (OutT).BottomEnd) ≠ ends.freeBottom full := by
      intro same
      have edgeEq : (OutT).portEdge port = (OutT).portEdge (ends.freePort full) :=
        congrArg Subtype.val same
      have portEq : port = ends.freePort full :=
        (OutT).nonemptyEnd_unique_port (awf).linePathWellFormed (ends.freePort_form full)
          edgeEq rfl
      have atomEq : atom = (OutT).portAtom (ends.freePort full) := by
        rw [← portEq]
        exact (((OutT).mem_bottomPortsAt _ _).mp portMember).1.symm
      rw [atomEq] at member
      exact ends.freePort_not_mem_downClosure full member
    exact agree ⟨⟨(OutT).portEdge port, isBottom⟩, notNew⟩
  exact portEdge_phase_eq_of_downClosed (canonicalSchedule awf) (awf).linePathWellFormed
    (canonicalFamily awf) epsilon
    (causalDownClosure (canonicalFamily awf) ((OutT).portAtom (ends.upperPort full)))
    (causalDownClosure_closed (canonicalFamily awf) _) first second firstRegular secondRegular
    bottoms _ (mem_causalDownClosure_self _ _) (ends.upperPort full) (Or.inr upperMem)

end TwoEndsData

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
