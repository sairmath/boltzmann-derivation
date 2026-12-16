module

public import Boltzmann.Molecule.ActualNormalCCarriers
public import Boltzmann.Molecule.Definition814TerminalFixedLine
public import Boltzmann.Molecule.Definition83GeneralCutLayers
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# The genuinely omitted original line of a normal-C complement

The actual co-singleton normal-three fixed child has one original bond
port. Put that port on the first serial strand. The other serial strand
has two original free ends, and the source path proves that these are its
ENTIRE edge fiber. No other original atom lies on that line. The actual
free output old-line reader therefore cannot reach it, including through
an empty output line. Conversely every old empty line remains in the image.

The image is exactly the complement of this actual omitted line. This is
the image part of the intended line-sum equivalence, not yet injectivity.
No measure identity, source alignment, line independence or new geometry
premise is supplied. Both fixed-port sides and all mixed retained atoms
are covered.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCLineSplit

open Classical
open RawIncidence.OvSegment GeneralCutRaw GeneralCutInheritedEnds GeneralCutLayers
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open TerminalFixedLine

noncomputable section

private theorem traversal_edges_of_serial_end
    {M : RawIncidence} (path : M.LinePathWellFormed)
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

private theorem line_edges_of_serial_free
    {M : RawIncidence} (path : M.LinePathWellFormed)
    {site : M.Atom} (p : M.Definition73AtomBranchPresentation site)
    (bottomFree : M.edgeForm (M.portEdge p.bottomSecond) = .nonemptyEnd .free)
    (topFree : M.edgeForm (M.portEdge p.topSecond) = .nonemptyEnd .free) :
    M.edgesOfLine (M.lineOfEdge (M.portEdge p.bottomSecond)) =
      {M.portEdge p.bottomSecond, M.portEdge p.topSecond} := by
  let bottom := M.portEdge p.bottomSecond
  let top := M.portEdge p.topSecond
  let line := M.lineOfEdge bottom
  have serial : M.SerialAt site bottom top := by
    refine ⟨RawIncidence.edgeAtAtomOnBottom_portEdge p.bottomSecond_mem, ?_, p.second_serial.2.2⟩
    exact (M.edgeAtAtomOnSide_iff site .top top).mpr
      ⟨p.topSecond, ((M.mem_topPortsAt _ _).mp p.topSecond_mem).1,
        ((M.mem_topPortsAt _ _).mp p.topSecond_mem).2, rfl⟩
  have bottomEnd : M.IsBottomEnd bottom :=
    (M.isBottomEnd_iff bottom).mpr
      ⟨(M.mem_endEdges bottom).mpr (Or.inl bottomFree),
        Or.inr ⟨p.bottomSecond, (M.mem_portsOfEdge _ _).mpr rfl,
          ((M.mem_bottomPortsAt _ _).mp p.bottomSecond_mem).2⟩⟩
  have topEnd : M.IsTopEnd top :=
    (M.isTopEnd_iff top).mpr
      ⟨(M.mem_endEdges top).mpr (Or.inl topFree),
        Or.inr ⟨p.topSecond, (M.mem_portsOfEdge _ _).mpr rfl,
          ((M.mem_topPortsAt _ _).mp p.topSecond_mem).2⟩⟩
  have bottomRead : (path.lineEnds.bottomEndOf line).val = bottom :=
    congrArg Subtype.val (path.lineEnds.bottomEndOf_lineOfEdge ⟨bottom, bottomEnd⟩)
  have topRead : (path.lineEnds.topEndOf line).val = top := by
    change (path.lineEnds.topEndOf (M.lineOfEdge bottom)).val = top
    rw [serial.2.2]
    exact congrArg Subtype.val (path.lineEnds.topEndOf_lineOfEdge ⟨top, topEnd⟩)
  have nonempty : M.edgeForm (path.lineEnds.bottomEndOf line).val ≠ .emptyEnd := by
    rw [bottomRead, bottomFree]
    decide
  obtain ⟨_, _start, walk, _, _, coverage⟩ :=
    path.exists_traversal_of_bottom_not_emptyEnd line nonempty
  have normalized : M.SerialAt site (path.lineEnds.bottomEndOf line).val
      (path.lineEnds.topEndOf line).val := by
    simpa only [bottomRead, topRead] using serial
  have notBond : M.edgeForm (path.lineEnds.topEndOf line).val ≠ .bond := by
    rw [topRead, topFree]
    decide
  have two := traversal_edges_of_serial_end path normalized notBond walk
  rw [two, bottomRead, topRead] at coverage
  simpa only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty] using
    coverage.symm

private theorem port_on_two_free_edges
    {M : RawIncidence} (path : M.LinePathWellFormed)
    {site : M.Atom} (p : M.Definition73AtomBranchPresentation site)
    (bottomFree : M.edgeForm (M.portEdge p.bottomSecond) = .nonemptyEnd .free)
    (topFree : M.edgeForm (M.portEdge p.topSecond) = .nonemptyEnd .free)
    (coverage : M.edgesOfLine (M.lineOfEdge (M.portEdge p.bottomSecond)) =
      {M.portEdge p.bottomSecond, M.portEdge p.topSecond})
    (port : M.Port)
    (owner : M.lineOfEdge (M.portEdge port) = M.lineOfEdge (M.portEdge p.bottomSecond)) :
    M.portAtom port = site := by
  have member := (M.mem_edgesOfLine _ _).mpr owner
  rw [coverage, Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with bottom | top
  · have unique := Finset.card_eq_one_iff_existsUnique.mp
      (path.nonemptyEndArity _ .free bottomFree)
    have same : port = p.bottomSecond := unique.unique ((M.mem_portsOfEdge _ _).mpr bottom)
      ((M.mem_portsOfEdge _ _).mpr rfl)
    exact (congrArg M.portAtom same).trans
      ((M.mem_bottomPortsAt _ _).mp p.bottomSecond_mem).1
  · have unique := Finset.card_eq_one_iff_existsUnique.mp
      (path.nonemptyEndArity _ .free topFree)
    have same : port = p.topSecond := unique.unique ((M.mem_portsOfEdge _ _).mpr top)
      ((M.mem_portsOfEdge _ _).mpr rfl)
    exact (congrArg M.portAtom same).trans
      ((M.mem_topPortsAt _ _).mp p.topSecond_mem).1

private theorem exists_unique_original_bond_port
    (source : MoleculeData) (wf : source.WellFormed) (full : source.IsFull)
    (site : source.incidence.Atom) (kind : source.incidence.atomKind site = .C)
    (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ) :
    ∃ anchor : source.incidence.Port, source.incidence.portAtom anchor = site ∧
      source.incidence.edgeForm (source.incidence.portEdge anchor) = .bond ∧
      ∀ port : source.incidence.Port, source.incidence.portAtom port = site →
        source.incidence.edgeForm (source.incidence.portEdge port) = .bond → port = anchor := by
  obtain ⟨_, fixedPort, _, _, _, _, _, _, fixed, unique, _, _, _, read⟩ :=
    ActualNormalCCarriers.exists_fixed_family_and_carriers source wf full site kind shape
  let selection := Finset.univ.erase site
  let decode := generalCutOutputPortEquiv source wf selection false
  let anchor := (decode fixedPort).val
  refine ⟨anchor, (read fixedPort).1, (read fixedPort).2.2.2.mp fixed, ?_⟩
  intro port atSite bond
  let retained : {port : source.incidence.Port // decide (source.incidence.portAtom port ∈ selection) = false} :=
    ⟨port, by
      apply decide_eq_false
      rw [atSite]
      exact Finset.notMem_erase site Finset.univ⟩
  let actual := decode.symm retained
  have original : (decode actual).val = port :=
    congrArg Subtype.val (decode.apply_symm_apply retained)
  have fixedIff := (read actual).2.2.2
  rw [original] at fixedIff
  have same := (unique actual).mp (fixedIff.mpr bond)
  exact original.symm.trans (congrArg (fun actual => (decode actual).val) same)

private theorem nonbond_port_free
    (source : MoleculeData) (wf : source.WellFormed) (full : source.IsFull)
    (port : source.incidence.Port)
    (notBond : source.incidence.edgeForm (source.incidence.portEdge port) ≠ .bond) :
    source.incidence.edgeForm (source.incidence.portEdge port) = .nonemptyEnd .free := by
  cases form : source.incidence.edgeForm (source.incidence.portEdge port) with
  | bond => exact False.elim (notBond form)
  | nonemptyEnd status =>
      cases status with
      | free => rfl
      | fixed => exact False.elim ((source.incidence.isFull_iff_no_fixedEnd.mp full _) form)
  | emptyEnd =>
      have empty := source.incidence.portsOfEdge_eq_empty_of_emptyEnd wf.emptyEndsHaveNoPorts form
      have member := (source.incidence.mem_portsOfEdge _ port).mpr rfl
      rw [empty] at member
      exact False.elim (Finset.notMem_empty port member)

private theorem free_line_avoids_isolated_strand
    (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
    (p : source.incidence.Definition73AtomBranchPresentation site)
    (bottomFree : source.incidence.edgeForm (source.incidence.portEdge p.bottomSecond) = .nonemptyEnd .free)
    (topFree : source.incidence.edgeForm (source.incidence.portEdge p.topSecond) = .nonemptyEnd .free)
    (coverage : source.incidence.edgesOfLine (source.incidence.lineOfEdge (source.incidence.portEdge p.bottomSecond)) =
      {source.incidence.portEdge p.bottomSecond, source.incidence.portEdge p.topSecond})
    (line : (generalCutOutputData source wf (Finset.univ.erase site) true).incidence.Line) :
    outputOldLine source wf (Finset.univ.erase site) true line ≠
      source.incidence.lineOfEdge (source.incidence.portEdge p.bottomSecond) := by
  let selection := Finset.univ.erase site
  let A := generalCutOutputData source wf selection true
  let path := (generalCutOutputData_wellFormed source wf selection true).linePathWellFormed
  let bottom := path.lineEnds.bottomEndOf line
  have bottomOwner : A.incidence.lineOfEdge bottom.val = line :=
    path.lineEnds.lineOfEdge_bottomEndOf line
  intro same
  rcases (A.incidence.isBottomEnd_iff bottom.val).mp bottom.property with ⟨_, empty | ⟨port, member, _⟩⟩
  · let whole := generalCutOutputEdgeEquiv source wf selection true bottom.val
    have wholeEmpty : (generalCutData source wf selection).incidence.edgeForm whole.val = .emptyEnd :=
      (generalCutOutputEdgeEquiv_edgeForm source wf selection true bottom.val).trans empty
    obtain ⟨original, originalEmpty, inherited⟩ :=
      generalCut_emptyEnd_inherited wf.linePathWellFormed wf.parentAcyclic selection whole.val wholeEmpty
    have owner : source.incidence.lineOfEdge original =
        outputOldLine source wf selection true line := by
      have decoded := outputOldLine_lineOfEdge source wf selection true bottom.val
      change outputOldLine source wf selection true (A.incidence.lineOfEdge bottom.val) =
        (GeneralCutRaw.generalCutRaw wf.linePathWellFormed wf.parentAcyclic selection).lineOfEdge whole.val at decoded
      rw [← inherited] at decoded
      have originalRead := generalCutRaw_untouched_lineOfEdge wf.linePathWellFormed
        wf.parentAcyclic selection (generalCutEndUntouched wf.linePathWellFormed selection
          ⟨original, (source.incidence.mem_endEdges original).mpr (Or.inr (Or.inr originalEmpty))⟩)
      exact originalRead.symm.trans
        (decoded.symm.trans (congrArg (outputOldLine source wf selection true) bottomOwner))
    have edgeMember := (source.incidence.mem_edgesOfLine _ _).mpr (owner.trans same)
    rw [coverage, Finset.mem_insert, Finset.mem_singleton] at edgeMember
    rcases edgeMember with edge | edge
    · rw [edge, bottomFree] at originalEmpty
      cases originalEmpty
    · rw [edge, topFree] at originalEmpty
      cases originalEmpty
  · have edge := (A.incidence.mem_portsOfEdge bottom.val port).mp member
    let original := (generalCutOutputPortEquiv source wf selection true port).val
    have selected : source.incidence.portAtom original ∈ selection :=
      of_decide_eq_true (generalCutOutputPortEquiv source wf selection true port).property
    have owner := outputOldLine_port source wf selection true port
    rw [edge] at owner
    have originalOwner : source.incidence.lineOfEdge (source.incidence.portEdge original) =
        source.incidence.lineOfEdge (source.incidence.portEdge p.bottomSecond) := by
      exact owner.symm.trans
        ((congrArg (outputOldLine source wf selection true) bottomOwner).trans same)
    have atSite := port_on_two_free_edges wf.linePathWellFormed p bottomFree topFree coverage original originalOwner
    exact (Finset.mem_erase.mp selected).1 atSite

/-- The actual omitted C-only line has exactly its two free ends and no
retained output line maps to it. The first strand contains the unique
actual original bond; no strand or output-owner premise is assumed. -/
theorem exists_missing_original_line
    (source : MoleculeData) (wf : source.WellFormed) (full : source.IsFull)
    (site : source.incidence.Atom) (kind : source.incidence.atomKind site = .C)
    (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ) :
    ∃ p : source.incidence.Definition73AtomBranchPresentation site,
      (source.incidence.edgeForm (source.incidence.portEdge p.bottomFirst) = .bond ∨
        source.incidence.edgeForm (source.incidence.portEdge p.topFirst) = .bond) ∧
      source.incidence.edgeForm (source.incidence.portEdge p.bottomSecond) = .nonemptyEnd .free ∧
      source.incidence.edgeForm (source.incidence.portEdge p.topSecond) = .nonemptyEnd .free ∧
      source.incidence.edgesOfLine (source.incidence.lineOfEdge (source.incidence.portEdge p.bottomSecond)) =
        {source.incidence.portEdge p.bottomSecond, source.incidence.portEdge p.topSecond} ∧
      (∀ port : source.incidence.Port,
        source.incidence.lineOfEdge (source.incidence.portEdge port) =
          source.incidence.lineOfEdge (source.incidence.portEdge p.bottomSecond) →
        source.incidence.portAtom port = site) ∧
      ∀ line : (generalCutOutputData source wf (Finset.univ.erase site) true).incidence.Line,
        outputOldLine source wf (Finset.univ.erase site) true line ≠
          source.incidence.lineOfEdge (source.incidence.portEdge p.bottomSecond) := by
  obtain ⟨anchor, atSite, bond, unique⟩ := exists_unique_original_bond_port source wf full site kind shape
  obtain ⟨p, anchored⟩ := OriginalFixedPortPresentation.exists_presentation_at_port
    source.incidence wf.linePathWellFormed wf.atomsHaveTwoBottomPorts site anchor
    (source.incidence.portSide anchor) atSite rfl 0
  have first : p.bottomFirst = anchor ∨ p.topFirst = anchor := by
    cases side : source.incidence.portSide anchor with
    | bottom => exact Or.inl (by simpa only [side, ite_true,
        RawIncidence.Definition73AtomBranchPresentation.bottomPortAtSlot_zero] using anchored)
    | top => exact Or.inr (by simpa only [side, reduceCtorEq, ite_false,
        RawIncidence.Definition73AtomBranchPresentation.topPortAtSlot_zero] using anchored)
  have bottomNe : p.bottomSecond ≠ anchor := by
    intro same
    rcases first with first | first
    · exact p.bottomFirst_ne_second (first.trans same.symm)
    · have sides := congrArg source.incidence.portSide (same.trans first.symm)
      rw [((source.incidence.mem_bottomPortsAt _ _).mp p.bottomSecond_mem).2,
        ((source.incidence.mem_topPortsAt _ _).mp p.topFirst_mem).2] at sides
      cases sides
  have topNe : p.topSecond ≠ anchor := by
    intro same
    rcases first with first | first
    · have sides := congrArg source.incidence.portSide (same.trans first.symm)
      rw [((source.incidence.mem_topPortsAt _ _).mp p.topSecond_mem).2,
        ((source.incidence.mem_bottomPortsAt _ _).mp p.bottomFirst_mem).2] at sides
      cases sides
    · exact p.topFirst_ne_second (first.trans same.symm)
  have bottomFree := nonbond_port_free source wf full p.bottomSecond
    (fun form => bottomNe (unique _ ((source.incidence.mem_bottomPortsAt _ _).mp p.bottomSecond_mem).1 form))
  have topFree := nonbond_port_free source wf full p.topSecond
    (fun form => topNe (unique _ ((source.incidence.mem_topPortsAt _ _).mp p.topSecond_mem).1 form))
  have coverage := line_edges_of_serial_free wf.linePathWellFormed p bottomFree topFree
  refine ⟨p, ?_, bottomFree, topFree, coverage,
    port_on_two_free_edges wf.linePathWellFormed p bottomFree topFree coverage,
    free_line_avoids_isolated_strand source wf site p bottomFree topFree coverage⟩
  rcases first with first | first
  · exact Or.inl (by rw [first]; exact bond)
  · exact Or.inr (by rw [first]; exact bond)

/-- Every original empty line is in the literal free-output old-line image.
This is independent of the C hypothesis and keeps every empty component. -/
theorem original_empty_line_mem_range
    (source : MoleculeData) (wf : source.WellFormed)
    (selection : Finset source.incidence.Atom) (edge : source.incidence.Edge)
    (empty : source.incidence.edgeForm edge = .emptyEnd) :
    source.incidence.lineOfEdge edge ∈ Set.range (outputOldLine source wf selection true) := by
  let original : ↥source.incidence.endEdges :=
    ⟨edge, (source.incidence.mem_endEdges edge).mpr (Or.inr (Or.inr empty))⟩
  let whole := generalCutRetainedEnd wf.linePathWellFormed wf.parentAcyclic selection original
  have wholeEmpty : (generalCutData source wf selection).incidence.edgeForm whole = .emptyEnd :=
    (generalCutRetainedEnd_form wf.linePathWellFormed wf.parentAcyclic selection original).trans empty
  let retained : {value : (generalCutData source wf selection).incidence.Edge //
      decide (GeneralCutEdgeFree source wf selection value) = true} :=
    ⟨whole, decide_eq_true (generalCutEdgeFree_of_emptyEnd source wf selection whole wholeEmpty)⟩
  let actual := (generalCutOutputEdgeEquiv source wf selection true).symm retained
  refine ⟨(generalCutOutputData source wf selection true).incidence.lineOfEdge actual, ?_⟩
  have read := outputOldLine_lineOfEdge source wf selection true actual
  have decoded : ((generalCutOutputRealization source wf selection true).edgeEquiv.symm actual).val = whole :=
    congrArg Subtype.val ((generalCutOutputEdgeEquiv source wf selection true).apply_symm_apply retained)
  rw [decoded] at read
  exact read.trans (generalCutRaw_untouched_lineOfEdge wf.linePathWellFormed wf.parentAcyclic
    selection (generalCutEndUntouched wf.linePathWellFormed selection original))

private theorem selected_port_owner_mem_range
    (source : MoleculeData) (wf : source.WellFormed)
    (selection : Finset source.incidence.Atom) (port : source.incidence.Port)
    (selected : source.incidence.portAtom port ∈ selection) :
    source.incidence.lineOfEdge (source.incidence.portEdge port) ∈
      Set.range (outputOldLine source wf selection true) := by
  let decode := generalCutOutputPortEquiv source wf selection true
  let retained : {port : source.incidence.Port // decide (source.incidence.portAtom port ∈ selection) = true} :=
    ⟨port, decide_eq_true selected⟩
  let actual := decode.symm retained
  have original : (decode actual).val = port :=
    congrArg Subtype.val (decode.apply_symm_apply retained)
  refine ⟨(generalCutOutputData source wf selection true).incidence.lineOfEdge
    ((generalCutOutputData source wf selection true).incidence.portEdge actual), ?_⟩
  have read := outputOldLine_port source wf selection true actual
  change outputOldLine source wf selection true
      ((generalCutOutputData source wf selection true).incidence.lineOfEdge
        ((generalCutOutputData source wf selection true).incidence.portEdge actual)) =
    source.incidence.lineOfEdge (source.incidence.portEdge (decode actual).val) at read
  exact read.trans (congrArg (fun original => source.incidence.lineOfEdge
    (source.incidence.portEdge original)) original)

private theorem bond_owner_mem_range
    (source : MoleculeData) (wf : source.WellFormed)
    (site : source.incidence.Atom) (bond : source.incidence.BondEdge) :
    source.incidence.lineOfEdge bond.val ∈
      Set.range (outputOldLine source wf (Finset.univ.erase site) true) := by
  let orientation := wf.linePathWellFormed.bondOrientation
  have endpoints := orientation.parentVia_endpoints bond
  have different : orientation.parentAtom bond ≠ orientation.childAtom bond :=
    wf.parentAcyclic.parent_ne ⟨bond.val, endpoints⟩
  by_cases parentEq : orientation.parentAtom bond = site
  · obtain ⟨port, atom, _, edge⟩ :=
      (source.incidence.edgeAtAtomOnSide_iff _ _ _).mp endpoints.2.2
    have notSite : source.incidence.portAtom port ≠ site := by
      intro same
      exact different (parentEq.trans (atom.symm.trans same).symm)
    have member := selected_port_owner_mem_range source wf (Finset.univ.erase site) port
      (Finset.mem_erase.mpr ⟨notSite, Finset.mem_univ _⟩)
    simpa only [edge] using member
  · obtain ⟨port, atom, _, edge⟩ :=
      (source.incidence.edgeAtAtomOnSide_iff _ _ _).mp endpoints.2.1
    have member := selected_port_owner_mem_range source wf (Finset.univ.erase site) port
      (Finset.mem_erase.mpr ⟨fun same => parentEq (atom.symm.trans same), Finset.mem_univ _⟩)
    simpa only [edge] using member

/-- Exact image of the ACTUAL free-output old-line projection. Its omitted
value is the genuine isolated serial strand, and no old empty line is lost.
This does not yet assert that distinct free lines have distinct images. -/
theorem exists_exact_missing_line_image
    (source : MoleculeData) (wf : source.WellFormed) (full : source.IsFull)
    (site : source.incidence.Atom) (kind : source.incidence.atomKind site = .C)
    (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ) :
    ∃ p : source.incidence.Definition73AtomBranchPresentation site,
      (source.incidence.edgeForm (source.incidence.portEdge p.bottomFirst) = .bond ∨
        source.incidence.edgeForm (source.incidence.portEdge p.topFirst) = .bond) ∧
      source.incidence.edgeForm (source.incidence.portEdge p.bottomSecond) = .nonemptyEnd .free ∧
      source.incidence.edgeForm (source.incidence.portEdge p.topSecond) = .nonemptyEnd .free ∧
      source.incidence.edgesOfLine (source.incidence.lineOfEdge (source.incidence.portEdge p.bottomSecond)) =
        {source.incidence.portEdge p.bottomSecond, source.incidence.portEdge p.topSecond} ∧
      ∀ line : source.incidence.Line,
        line ∈ Set.range (outputOldLine source wf (Finset.univ.erase site) true) ↔
          line ≠ source.incidence.lineOfEdge (source.incidence.portEdge p.bottomSecond) := by
  obtain ⟨p, bond, bottomFree, topFree, coverage, _, excluded⟩ :=
    exists_missing_original_line source wf full site kind shape
  refine ⟨p, bond, bottomFree, topFree, coverage, ?_⟩
  intro line
  constructor
  · rintro ⟨actual, rfl⟩
    exact excluded actual
  · intro notMissing
    let bottom := wf.linePathWellFormed.lineEnds.bottomEndOf line
    have bottomOwner : source.incidence.lineOfEdge bottom.val = line :=
      wf.linePathWellFormed.lineEnds.lineOfEdge_bottomEndOf line
    rcases (source.incidence.isBottomEnd_iff bottom.val).mp bottom.property with
      ⟨_, empty | ⟨port, member, side⟩⟩
    · have kept := original_empty_line_mem_range source wf (Finset.univ.erase site) bottom.val empty
      exact bottomOwner ▸ kept
    · have edge := (source.incidence.mem_portsOfEdge bottom.val port).mp member
      have owner : source.incidence.lineOfEdge (source.incidence.portEdge port) = line :=
        (congrArg source.incidence.lineOfEdge edge).trans bottomOwner
      by_cases atSite : source.incidence.portAtom port = site
      · rcases p.bottom_exhaustive port
          ((source.incidence.mem_bottomPortsAt site port).mpr ⟨atSite, side⟩) with first | second
        · have firstOwner : source.incidence.lineOfEdge (source.incidence.portEdge p.bottomFirst) = line :=
            (congrArg (fun port => source.incidence.lineOfEdge (source.incidence.portEdge port)) first).symm.trans owner
          rcases bond with lower | upper
          · have kept := bond_owner_mem_range source wf site ⟨_, lower⟩
            exact firstOwner ▸ kept
          · have kept := bond_owner_mem_range source wf site ⟨_, upper⟩
            exact (p.first_serial.2.2.symm.trans firstOwner) ▸ kept
        · exact False.elim (notMissing (owner.symm.trans
            (congrArg (fun port => source.incidence.lineOfEdge (source.incidence.portEdge port)) second)))
      · have kept := selected_port_owner_mem_range source wf (Finset.univ.erase site) port
          (Finset.mem_erase.mpr ⟨atSite, Finset.mem_univ _⟩)
        exact owner ▸ kept

end

end Boltzmann.Molecule.ActualNormalCLineSplit
