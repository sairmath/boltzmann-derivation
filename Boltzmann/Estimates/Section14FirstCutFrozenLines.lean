module

public import Boltzmann.Estimates.Section14FirstCutFixedLines
public import Boltzmann.Molecule.LineCollisionGraph
public import Boltzmann.Molecule.Definition814TerminalFixedLine

/-!
# Actual C owners avoid the new fixed-bottom O fragments

The whole line through each actual first-cut fixed bottom is its own
internal O serial pair: the complete edge fiber consists of that fixed
bottom and its SAME free top. Every port on the line belongs to that O
atom. Component realization therefore excludes every actual C port from
this frozen remainder fragment. This supplies the C update's spectator
condition in the original 14.28 backward-source exchange.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutFrozenLines

open Classical Definition812OrderedCut
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open GeneralCutAnchors GeneralCutRegular OriginalPortBridge
open GeneralCutFixedData TerminalFixedLine
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates
open ActualInternalCopyRoute Section14FirstCutInternalBottom

noncomputable section

private theorem traversal_two_edges {M : RawIncidence} (path : M.LinePathWellFormed)
    {bottom top : M.Edge} {site start : M.Atom}
    (serial : M.SerialAt site bottom top) (notBond : M.edgeForm top ≠ .bond)
    (walk : M.LineTraversal bottom start top) : walk.edges = [bottom, top] := by
  cases walk with
  | finish => rfl
  | step current parentVia _rest =>
    have sameAtom : start = site := path.eq_atom_of_edgeAtAtomOnSide current.1 serial.1
    subst start
    have edges := M.serialAt_edges_eq_of_same_atom_line path
      (line := M.lineOfEdge bottom) rfl rfl current serial
    exact False.elim (notBond (edges.2 ▸ parentVia.1))

private theorem serial_end_line_edges {M : RawIncidence} (path : M.LinePathWellFormed)
    {site : M.Atom} {bottom top : M.Edge}
    (serial : M.SerialAt site bottom top)
    (bottomEnd : M.IsBottomEnd bottom) (topEnd : M.IsTopEnd top)
    (bottomForm : M.edgeForm bottom = .nonemptyEnd .fixed)
    (topForm : M.edgeForm top = .nonemptyEnd .free) :
    M.edgesOfLine (M.lineOfEdge bottom) = {bottom, top} := by
  let line := M.lineOfEdge bottom
  have bottomRead : (path.lineEnds.bottomEndOf line).val = bottom :=
    congrArg Subtype.val (path.lineEnds.bottomEndOf_lineOfEdge ⟨bottom, bottomEnd⟩)
  have topRead : (path.lineEnds.topEndOf line).val = top := by
    change (path.lineEnds.topEndOf (M.lineOfEdge bottom)).val = top
    rw [serial.2.2]
    exact congrArg Subtype.val (path.lineEnds.topEndOf_lineOfEdge ⟨top, topEnd⟩)
  have nonempty : M.edgeForm (path.lineEnds.bottomEndOf line).val ≠ .emptyEnd := by
    rw [bottomRead, bottomForm]
    decide
  obtain ⟨_, _start, walk, _, _, coverage⟩ :=
    path.exists_traversal_of_bottom_not_emptyEnd line nonempty
  have normalized : M.SerialAt site (path.lineEnds.bottomEndOf line).val
      (path.lineEnds.topEndOf line).val := by simpa only [bottomRead, topRead] using serial
  have notBond : M.edgeForm (path.lineEnds.topEndOf line).val ≠ .bond := by
    rw [topRead, topForm]
    decide
  have two := traversal_two_edges path normalized notBond walk
  rw [two, bottomRead, topRead] at coverage
  simpa only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty] using coverage.symm

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)
local notation "wholePath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutData_wellFormed data wf selection)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wf selection false)

include hlast fixedAreTop

omit hlast fixedAreTop in
private theorem whole_internal_fixed_bottom_no_C_port
    (entry : Σ edgeClass : AffectedOriginalClass hp selection,
      InternalUnselected (affectedSelectedIndices hp ha selection edgeClass))
    (edge : Definition73FixedEdge Whole) (bottom : (Whole).IsBottomEnd edge.val)
    (copyRead : internalFixedCopy data wf selection entry = edge)
    (port : (Whole).Port) (collision : (Whole).atomKind ((Whole).portAtom port) = .C) :
    (Whole).lineOfEdge ((Whole).portEdge port) ≠ (Whole).lineOfEdge edge.val := by
  intro owner
  have pair := internal_o_pair_in_remainder data wf schedule last entry
  have ports := internal_pair_original_ports data wf selection entry.1 entry.2
  dsimp only [generalCutData] at ports
  let segment := canonicalOriginalSegment hp entry.1.val
  let topPort := (orderedOriginalBondPortEquiv hp segment
    (Incidence.topPort entry.2.val entry.2.property.1)).val
  let bottomPort := (orderedOriginalBondPortEquiv hp segment
    (Incidence.bottomPort entry.2.val entry.2.property.2.1)).val
  have freeForm : (Whole).edgeForm (internalFreeEdge data wf selection entry) = .nonemptyEnd .free := ports.1
  have serialPair := generalCutIncidence_serialPair_of_original_ports hp ha selection topPort bottomPort pair.2.1
  rw [ports.2.1, ports.2.2.1] at serialPair
  have serial : (Whole).SerialAt ((Whole).portAtom topPort)
      (internalFixedCopy data wf selection entry).val (internalFreeEdge data wf selection entry) := by
    rcases serialPair with forward | backward
    · exact False.elim ((wholePath).not_edgeAtAtomOnSide_bottom_of_topEnd pair.2.2.1
        (by rw [freeForm]; decide) _ forward.1)
    · exact backward
  have bottomCopy : (Whole).IsBottomEnd (internalFixedCopy data wf selection entry).val := by
    rw [copyRead]
    exact bottom
  have fixedForm := ((Whole).mem_fixedEndEdges _).mp (internalFixedCopy data wf selection entry).property
  have coverage := serial_end_line_edges (wholePath) serial bottomCopy pair.2.2.1 fixedForm freeForm
  have member := ((Whole).mem_edgesOfLine _ _).mpr owner
  rw [← copyRead] at member
  rw [coverage, Finset.mem_insert, Finset.mem_singleton] at member
  have atom : (Whole).portAtom port = (Whole).portAtom topPort := by
    rcases member with lower | upper
    · have unique := Finset.card_eq_one_iff_existsUnique.mp
        ((wholePath).nonemptyEndArity _ .fixed fixedForm)
      have same : port = bottomPort := unique.unique
        (((Whole).mem_portsOfEdge _ _).mpr lower)
        (((Whole).mem_portsOfEdge _ _).mpr ports.2.2.1)
      exact (congrArg (Whole).portAtom same).trans ports.2.2.2.2.2.1.symm
    · have unique := Finset.card_eq_one_iff_existsUnique.mp
        ((wholePath).nonemptyEndArity _ .free freeForm)
      have same : port = topPort := unique.unique
        (((Whole).mem_portsOfEdge _ _).mpr upper)
        (((Whole).mem_portsOfEdge _ _).mpr ports.2.1)
      exact congrArg (Whole).portAtom same
  have kind : (Whole).atomKind ((Whole).portAtom topPort) = .O := pair.1
  rw [atom, kind] at collision
  cases collision

omit fixedAreTop in
/-- The next actual ALL-fixed remainder cut consumes the original frozen
 fixed-bottom C avoidance. Internal copies retain their own pure-O proof;
 inherited bottoms project to the literal original physical owner. -/
theorem actual_collision_port_avoids_fixed_bottom_of_inherited
    (inheritedFrozen : ∀ original : Definition73FixedEdge data.incidence,
      data.incidence.IsBottomEnd original.val → ∀ originalPort : data.incidence.Port,
      data.incidence.atomKind (data.incidence.portAtom originalPort) = .C →
      data.incidence.lineOfEdge (data.incidence.portEdge originalPort) ≠
        data.incidence.lineOfEdge original.val)
    (edge : Definition73FixedEdge Fixed) (bottom : (Fixed).IsBottomEnd edge.val)
    (port : (Fixed).Port) (collision : (Fixed).atomKind ((Fixed).portAtom port) = .C) :
    (Fixed).lineOfEdge ((Fixed).portEdge port) ≠ (Fixed).lineOfEdge edge.val := by
  intro equal
  let r := generalCutOutputRealization data wf selection false
  let oldBottom := r.bottomEndEquiv.symm ⟨edge.val, bottom⟩
  have mapped := r.bottomEndEquiv_edge oldBottom
  rw [Equiv.apply_symm_apply] at mapped
  have decoded : oldBottom.val.val = (r.edgeEquiv.symm edge.val).val := by
    have read := congrArg (fun e => (r.edgeEquiv.symm e).val) mapped
    simpa only [Equiv.symm_apply_apply] using read.symm
  have wholeBottom : (Whole).IsBottomEnd
      (generalCutOutputFixedEdge data wf selection false edge).val := by
    change (Whole).IsBottomEnd (r.edgeEquiv.symm edge.val).val
    exact decoded ▸ oldBottom.val.property
  let oldPort := r.portEquiv.symm port
  have portRead := r.portEdge_map oldPort
  rw [Equiv.apply_symm_apply] at portRead
  have kindRead : (Whole).atomKind ((Whole).portAtom oldPort.val) = .C := by
    have mappedKind := r.atomKind_map oldPort.atom
    rw [← r.portAtom_map oldPort, Equiv.apply_symm_apply] at mappedKind
    exact mappedKind.symm.trans collision
  rcases first_cut_fixed_bottom_inherited_or_internal data wf schedule last hlast
      (generalCutOutputFixedEdge data wf selection false edge) wholeBottom with
    inherited | internal
  · obtain ⟨original, originalBottom, tag⟩ := inherited
    have named := congrArg (generalCutFixedEdgeEquiv hp ha selection).symm tag
    rw [Equiv.symm_apply_apply] at named
    have literal := (congrArg Subtype.val named).trans
      (generalCutFixedEdgeEquiv_symm_original_val hp ha selection original)
    change (r.edgeEquiv.symm edge.val).val = _ at literal
    have fixedOwner : outputOldLine data wf selection false ((Fixed).lineOfEdge edge.val) =
        data.incidence.lineOfEdge original.val := by
      rw [outputOldLine_lineOfEdge]
      change (generalCutRaw hp ha selection).lineOfEdge (r.edgeEquiv.symm edge.val).val = _
      rw [literal]
      exact generalCutRaw_untouched_lineOfEdge hp ha selection
        (originalFixedUntouched hp selection original)
    have originalC : data.incidence.atomKind (data.incidence.portAtom oldPort.val) = .C := kindRead
    have projected := congrArg (outputOldLine data wf selection false) equal
    rw [outputOldLine_port, fixedOwner] at projected
    exact inheritedFrozen original originalBottom oldPort.val originalC projected
  · obtain ⟨entry, copyRead⟩ := internal
    have firstLine := r.lineOfEdge_map oldPort.edge
    rw [← portRead] at firstLine
    have secondLine := r.lineOfEdge_map (r.edgeEquiv.symm edge.val)
    rw [Equiv.apply_symm_apply] at secondLine
    have wholeLine := congrArg Subtype.val
      (r.lineEquiv.injective (firstLine.symm.trans (equal.trans secondLine)))
    exact whole_internal_fixed_bottom_no_C_port data wf schedule last entry
      (generalCutOutputFixedEdge data wf selection false edge) wholeBottom copyRead oldPort.val kindRead wholeLine

/-- Every actual C port avoids each new fixed-bottom O line. This is a
literal actual-output statement; repeated ORIGINAL line labels stay allowed. -/
theorem actual_collision_port_avoids_fixed_bottom
    (edge : Definition73FixedEdge Fixed) (bottom : (Fixed).IsBottomEnd edge.val)
    (port : (Fixed).Port) (collision : (Fixed).atomKind ((Fixed).portAtom port) = .C) :
    (Fixed).lineOfEdge ((Fixed).portEdge port) ≠ (Fixed).lineOfEdge edge.val := by
  apply actual_collision_port_avoids_fixed_bottom_of_inherited data wf schedule last hlast
    _ edge bottom port collision
  intro original originalBottom _originalPort _collision
  have originalTop := fixedAreTop original.val original.property
  exact False.elim (data.incidence.not_isBottomEnd_and_isTopEnd_of_ne_emptyEnd
    wf.linePathWellFormed.nonemptyEndArity
    (by rw [(data.incidence.mem_fixedEndEdges _).mp original.property]; simp)
    ⟨originalBottom, originalTop⟩)

end
end Boltzmann.Molecule.Section14FirstCutFrozenLines
