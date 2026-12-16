module

public import Boltzmann.Molecule.ActualNormalCLineInjective
public import Boltzmann.Molecule.Definition73AtomLinearization
public import Boltzmann.Molecule.Definition812GeneralCutOutputFactors

/-!
# Actual free-bottom inheritance for the co-singleton last-site cut

The actual last-site condition already excludes every original top-side
bond at the omitted site: such a bond would put a parent strictly after
the last index. Therefore every actual free bottom is inherited from the
SAME original bottom. The proof uses the selected original-port fiber and
the literal untouched-end naming, including original empty lines.

No all-C condition, bottom-alignment premise, fullness, source equality or
additional geometric hypothesis is imposed. These are finite endpoint
and raw bottom-reader identities for the ACTUAL free co-singleton output.
They do not yet identify its complete cut raw state or copied fixed tuple.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCFreeBottom

open Classical
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutArity
open GeneralCutLinePath GeneralCutInheritedEnds GeneralCutPhaseReader GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open OriginalSelectedAdjacentPorts CanonicalSelectedCutPortFiber TerminalFixedLine

noncomputable section

/- This is the same finite selected-port argument used privately in C2250.
It does not assume equality of the cut edges to be proved. -/
private theorem selected_original_edge_same_cut
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (selection : Finset M.Atom) (first last : M.Port)
    (firstSide : M.portSide first = .bottom) (lastSide : M.portSide last = .top)
    (firstSelected : M.portAtom first ∈ selection) (lastSelected : M.portAtom last ∈ selection)
    (same : M.portEdge first = M.portEdge last) :
    (generalCutIncidence path acyclic selection).portEdge first =
      (generalCutIncidence path acyclic selection).portEdge last := by
  let segment := M.maximalOvSegmentOf (M.portEdge first)
  have firstMember : M.portEdge first ∈ segment.val := M.mem_maximalOvSegmentOf _
  have lastMember : M.portEdge last ∈ segment.val := by
    rw [← same]
    exact firstMember
  have adjacent := (original_opposite_ports_same_edge_iff_adjacent path acyclic
    segment first last firstMember lastMember firstSide lastSide).mp same
  apply (selected_port_fiber_iff path acyclic selection segment first last
    firstMember lastMember firstSide lastSide firstSelected lastSelected).mpr
  exact ⟨by omega, fun middle below above => by omega⟩

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Whole" => MoleculeData.incidence (generalCutData source wf S)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "freeEnds" =>
  MoleculeData.WellFormed.lineEndWellFormed
    (generalCutOutputData_wellFormed source wf S true)

include wf in
/-- The actual last-site condition DERIVES the needed bond side. No
bottom-fixed-side hypothesis is silently added to the angular consumer. -/
theorem site_bond_bottom
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (port : (M).Port) (atSite : (M).portAtom port = site)
    (bond : (M).edgeForm ((M).portEdge port) = .bond) :
    (M).portSide port = .bottom := by
  cases atSide : (M).portSide port with
  | bottom => rfl
  | top =>
      let edge : (M).BondEdge := ⟨(M).portEdge port, bond⟩
      let other := wf.linePathWellFormed.bondOrientation.portOnSide edge .bottom
      have otherSide : (M).portSide other = .bottom :=
        wf.linePathWellFormed.bondOrientation.portSide_portOnSide edge .bottom
      have otherEdge : (M).portEdge other = (M).portEdge port :=
        wf.linePathWellFormed.bondOrientation.portEdge_portOnSide edge .bottom
      have parent : (M).Parent ((M).portAtom other) site := by
        refine ⟨(M).portEdge port, bond, ?_, ?_⟩
        · exact ((M).edgeAtAtomOnSide_iff _ _ _).mpr ⟨other, rfl, otherSide, otherEdge⟩
        · exact ((M).edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, atSite, atSide, rfl⟩
      have ordered : (schedule.indexOf site).val < (schedule.indexOf ((M).portAtom other)).val :=
        schedule.indexOf_lt_of_parent parent
      have bounded := (schedule.indexOf ((M).portAtom other)).isLt
      omega

/-- A whole-cut bottom allocated to the actual co-singleton FREE output
is a literal inherited original bottom. Empty ends use the untouched arm. -/
theorem free_bottom_inherited
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (edge : (Whole).Edge) (bottom : (Whole).IsBottomEnd edge)
    (free : GeneralCutEdgeFree source wf S edge) :
    ∃ original : (M).BottomEnd,
      (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic S original).val =
        edge := by
  obtain ⟨untouched | ⟨edgeClass, localEdge⟩, rfl⟩ :=
    (generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic S).surjective edge
  · have originalBottom : (M).IsBottomEnd untouched.val := by
      rw [(M).isBottomEnd_iff, (M).mem_endEdges]
      change (generalCutRaw wf.linePathWellFormed wf.parentAcyclic S).IsBottomEnd
        (generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic S
          (Sum.inl untouched)) at bottom
      rw [RawIncidence.isBottomEnd_iff, RawIncidence.mem_endEdges,
        generalCutRaw_untouched_edgeForm, generalCutRaw_untouched_ports] at bottom
      exact bottom
    exact ⟨⟨untouched.val, originalBottom⟩, rfl⟩
  · obtain ⟨endMember, empty | ⟨port, member, portBottom⟩⟩ :=
      ((Whole).isBottomEnd_iff _).mp bottom
    · exact False.elim ((generalCutRaw_affected_not_empty wf.linePathWellFormed
        wf.parentAcyclic S edgeClass localEdge) empty)
    · have incident := ((Whole).mem_portsOfEdge _ port).mp member
      have selected := (generalCutEdgeFree_iff_of_port source wf S _ port incident).mp free
      obtain ⟨localPort, samePort, _⟩ :=
        (generalCutRaw_affected_fiber wf.linePathWellFormed wf.parentAcyclic S
          edgeClass localEdge port).mp incident
      obtain ⟨bond, edgeRead⟩ := localPort.property
      have originalBond : (M).edgeForm ((M).portEdge port) = .bond := by
        rw [← samePort, edgeRead]
        exact bond.val.property
      let actualBond : (M).BondEdge := ⟨(M).portEdge port, originalBond⟩
      let other := wf.linePathWellFormed.bondOrientation.portOnSide actualBond .top
      have otherSide : (M).portSide other = .top :=
        wf.linePathWellFormed.bondOrientation.portSide_portOnSide actualBond .top
      have otherEdge : (M).portEdge other = (M).portEdge port :=
        wf.linePathWellFormed.bondOrientation.portEdge_portOnSide actualBond .top
      have otherBond : (M).edgeForm ((M).portEdge other) = .bond := by
        rw [otherEdge]
        exact originalBond
      have otherSelected : (M).portAtom other ∈ S := by
        apply Finset.mem_erase.mpr
        refine ⟨?_, Finset.mem_univ _⟩
        intro atSite
        have impossible := (site_bond_bottom source wf site schedule last other atSite
          otherBond).symm.trans otherSide
        cases impossible
      change (M).portSide port = .bottom at portBottom
      have otherIncident : (Whole).portEdge other =
          generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic S
            (Sum.inr ⟨edgeClass, localEdge⟩) :=
        (selected_original_edge_same_cut wf.linePathWellFormed wf.parentAcyclic S
          port other portBottom otherSide selected otherSelected otherEdge.symm).symm.trans incident
      have cutBond : (Whole).edgeForm
          (generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic S
            (Sum.inr ⟨edgeClass, localEdge⟩)) = .bond :=
        (generalCutData_wellFormed source wf S).linePathWellFormed.edgeForm_eq_bond_of_bottom_top_incidence
          (((Whole).edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, portBottom, incident⟩)
          (((Whole).edgeAtAtomOnSide_iff _ _ _).mpr ⟨other, rfl, otherSide, otherIncident⟩)
      have forms := ((Whole).mem_endEdges _).mp endMember
      rw [cutBond] at forms
      simp only [reduceCtorEq, or_self] at forms

/-- The standalone FREE child's actual bottom-end decoder is inherited.
This is the co-singleton free side, not the all-C fixed-output theorem. -/
theorem freeOutput_bottom_inherited
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (bottom : (Free).BottomEnd) :
    ∃ original : (M).BottomEnd,
      ((generalCutOutputRealization source wf S true).bottomEndEquiv.symm bottom).val =
        generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic S original := by
  let restriction := generalCutOutputRealization source wf S true
  let retained := restriction.bottomEndEquiv.symm bottom
  have selectedComponent : (Whole).moleculeComponentOfEdge retained.val.val ∈
      generalCutOutputComponents source wf S true := retained.property
  have free : GeneralCutEdgeFree source wf S retained.val.val :=
    of_decide_eq_true ((generalCutOutput_component_mem_iff source wf S
      true retained.val.val).mp selectedComponent)
  obtain ⟨original, sameEdge⟩ := free_bottom_inherited source wf site schedule last
    retained.val.val retained.val.property free
  exact ⟨original, Subtype.ext sameEdge.symm⟩

private theorem outputOldLine_inheritedBottom
    (bottom : (Free).BottomEnd) (original : (M).BottomEnd)
    (inherited :
      ((generalCutOutputRealization source wf S true).bottomEndEquiv.symm bottom).val =
        generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic S original) :
    outputOldLine source wf S true ((Free).lineOfEdge bottom.val) =
      (M).lineOfEdge original.val := by
  let restriction := generalCutOutputRealization source wf S true
  have edgeDecode : (restriction.edgeEquiv.symm bottom.val).val =
      (restriction.bottomEndEquiv.symm bottom).val.val := by
    have mapped := restriction.bottomEndEquiv_edge (restriction.bottomEndEquiv.symm bottom)
    rw [Equiv.apply_symm_apply] at mapped
    rw [mapped, Equiv.symm_apply_apply]
  rw [outputOldLine_lineOfEdge, edgeDecode]
  change (generalCutRaw wf.linePathWellFormed wf.parentAcyclic S).lineOfEdge
    (((generalCutOutputRealization source wf S true).bottomEndEquiv.symm bottom).val.val) = _
  rw [inherited]
  exact generalCutRaw_untouched_lineOfEdge wf.linePathWellFormed wf.parentAcyclic S
    (generalCutEndUntouched wf.linePathWellFormed S
      ⟨original.val, (((M).isBottomEnd_iff original.val).mp original.property).1⟩)

/-- Every actual free line's bottom decodes to the SAME original bottom
of its existing old-line projection, including every retained empty line. -/
theorem free_bottomEnd_of_oldLine
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (line : (Free).Line) :
    ((generalCutOutputRealization source wf S true).bottomEndEquiv.symm
      ((freeEnds).bottomEndOf line)).val =
      generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic S
        (wf.lineEndWellFormed.bottomEndOf (outputOldLine source wf S true line)) := by
  obtain ⟨original, inherited⟩ := freeOutput_bottom_inherited source wf site schedule last
    ((freeEnds).bottomEndOf line)
  have owner : outputOldLine source wf S true line = (M).lineOfEdge original.val := by
    simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_bottomEndOf] using
      outputOldLine_inheritedBottom source wf site ((freeEnds).bottomEndOf line) original inherited
  rw [owner, wf.lineEndWellFormed.bottomEndOf_lineOfEdge]
  exact inherited

/-- Actual raw free bottom-reader identity, for EVERY full original raw
state. Empty original bottoms require no invented incident port. -/
theorem free_output_bottom
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d (M)) (line : (Free).Line) :
    (generalCutOutputState source wf S true
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic S state)).1
        ((freeEnds).bottomEndOf line).val =
      state.1 (wf.lineEndWellFormed.bottomEndOf (outputOldLine source wf S true line)).val := by
  let restriction := generalCutOutputRealization source wf S true
  let bottom := (freeEnds).bottomEndOf line
  have edgeDecode : (restriction.edgeEquiv.symm bottom.val).val =
      (restriction.bottomEndEquiv.symm bottom).val.val := by
    have mapped := restriction.bottomEndEquiv_edge (restriction.bottomEndEquiv.symm bottom)
    rw [Equiv.apply_symm_apply] at mapped
    rw [mapped, Equiv.symm_apply_apply]
  change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic S d state.1
    (restriction.edgeEquiv.symm bottom.val).val = _
  rw [edgeDecode]
  have inherited := free_bottomEnd_of_oldLine source wf site schedule last line
  change (restriction.bottomEndEquiv.symm bottom).val = _ at inherited
  rw [inherited]
  exact generalCutPhaseReader_named_untouched wf.linePathWellFormed wf.parentAcyclic S d state.1
    (generalCutEndUntouched wf.linePathWellFormed S
      ⟨(wf.lineEndWellFormed.bottomEndOf (outputOldLine source wf S true line)).val,
        (((M).isBottomEnd_iff _).mp
          (wf.lineEndWellFormed.bottomEndOf (outputOldLine source wf S true line)).property).1⟩)

end

end Boltzmann.Molecule.ActualNormalCFreeBottom
