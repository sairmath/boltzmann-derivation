module

public import Boltzmann.Molecule.Definition83GeneralCutComponents
public import Boltzmann.Molecule.Definition83GeneralCutRegular
public import Boltzmann.Molecule.Cutting.Elementary
public import Boltzmann.Molecule.OSurgery

/-!
# No newly empty splice in an actual singleton-complement {2} fixed output

The shape is that of THIS actual fixed output for selection `univ.erase site`.
An empty splice has two originally free ends. They remain free in the cut,
so both fixed ports required by degree two lie on the other original strand.
Distinct ports on that strand are serial, contradicting the O clause of {2}.
This includes same-side fixed-end shapes. No other atom kind is restricted.
Only the two new replacement edges are addressed; every old empty edge stays.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ReviewerP814MixedTwoNoExtra

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RawIncidence.OvSegment.GeneralCutRaw RawIncidence.OvSegment.GeneralCutRegular

noncomputable section

private theorem no_free_strand_of_whole_two
    (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom) (isO : data.incidence.atomKind site = .O)
    (emptyStrand otherStrand : OStrandAt data.incidence site)
    (bottomEdges : ∀ edge : data.incidence.Edge,
      data.incidence.EdgeAtAtomOnSide site .bottom edge ↔
        edge = emptyStrand.lower ∨ edge = otherStrand.lower)
    (topEdges : ∀ edge : data.incidence.Edge,
      data.incidence.EdgeAtAtomOnSide site .top edge ↔
        edge = emptyStrand.upper ∨ edge = otherStrand.upper)
    (lowerFree : data.incidence.edgeForm emptyStrand.lower = .nonemptyEnd .free)
    (upperFree : data.incidence.edgeForm emptyStrand.upper = .nonemptyEnd .free)
    (shape : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.PieceIsTwo
      Finset.univ Finset.univ) : False := by
  let S := Finset.univ.erase site
  let N := generalCutOutputData data wf S false
  let realization := generalCutOutputRealization data wf S false
  let decode := fun port : N.incidence.Port => realization.portEquiv.symm port
  have decode_map (port : N.incidence.Port) : realization.portEquiv (decode port) = port :=
    realization.portEquiv.apply_symm_apply port
  have based (port : N.incidence.Port) : data.incidence.portAtom (decode port).val = site := by
    have outside := of_decide_eq_false
      ((generalCutOutput_port_mem_iff data wf S false (decode port).val).mp
        (decode port).property)
    by_contra different
    exact outside (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩)
  have side_read (port : N.incidence.Port) :
      N.incidence.portSide port = data.incidence.portSide (decode port).val := by
    exact (congrArg N.incidence.portSide (decode_map port)).symm.trans
      (realization.portSide_map (decode port))
  have atom_read (port : N.incidence.Port) :
      N.incidence.portAtom port = realization.atomEquiv (decode port).atom := by
    exact (congrArg N.incidence.portAtom (decode_map port)).symm.trans
      (realization.portAtom_map (decode port))
  have edge_read (port : N.incidence.Port) :
      N.incidence.portEdge port = realization.edgeEquiv (decode port).edge := by
    exact (congrArg N.incidence.portEdge (decode_map port)).symm.trans
      (realization.portEdge_map (decode port))
  have fixed_not_free (port : N.incidence.Port)
      (fixed : N.incidence.edgeForm (N.incidence.portEdge port) = .nonemptyEnd .fixed) :
      data.incidence.edgeForm (data.incidence.portEdge (decode port).val) ≠
        .nonemptyEnd .free := by
    intro free
    rw [edge_read, realization.edgeForm_map] at fixed
    change (generalCutRaw wf.linePathWellFormed wf.parentAcyclic S).edgeForm
      ((generalCutRaw wf.linePathWellFormed wf.parentAcyclic S).portEdge
        (decode port).val) = .nonemptyEnd .fixed at fixed
    rw [generalCutRaw_inherited_portForm _ _ _ _ (by rw [free]; decide), free] at fixed
    cases fixed
  have bottom_read (port : N.incidence.Port)
      (fixed : N.incidence.edgeForm (N.incidence.portEdge port) = .nonemptyEnd .fixed)
      (side : data.incidence.portSide (decode port).val = .bottom) :
      data.incidence.portEdge (decode port).val = otherStrand.lower := by
    have incident : data.incidence.EdgeAtAtomOnSide site .bottom
        (data.incidence.portEdge (decode port).val) :=
      (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
        ⟨(decode port).val, based port, side, rfl⟩
    rcases (bottomEdges _).mp incident with empty | other
    · exact False.elim (fixed_not_free port fixed (empty.symm ▸ lowerFree))
    · exact other
  have top_read (port : N.incidence.Port)
      (fixed : N.incidence.edgeForm (N.incidence.portEdge port) = .nonemptyEnd .fixed)
      (side : data.incidence.portSide (decode port).val = .top) :
      data.incidence.portEdge (decode port).val = otherStrand.upper := by
    have incident : data.incidence.EdgeAtAtomOnSide site .top
        (data.incidence.portEdge (decode port).val) :=
      (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
        ⟨(decode port).val, based port, side, rfl⟩
    rcases (topEdges _).mp incident with empty | other
    · exact False.elim (fixed_not_free port fixed (empty.symm ▸ upperFree))
    · exact other
  have owner (port : N.incidence.Port)
      (fixed : N.incidence.edgeForm (N.incidence.portEdge port) = .nonemptyEnd .fixed) :
      data.incidence.lineOfEdge (data.incidence.portEdge (decode port).val) =
        data.incidence.lineOfEdge otherStrand.lower := by
    cases side : data.incidence.portSide (decode port).val with
    | bottom => rw [bottom_read port fixed side]
    | top =>
        rw [top_read port fixed side]
        exact otherStrand.lineOfEdge_upper_eq_lower
  obtain ⟨atom, _, two⟩ := shape
  have wfN := generalCutOutputData_wellFormed data wf S false
  have balance := N.incidence.pieceDegree_add_card_fixedPiecePortsAt
    wfN.atomsHaveTwoTopPorts wfN.atomsHaveTwoBottomPorts Finset.univ Finset.univ atom
  have card : (N.incidence.fixedPiecePortsAt Finset.univ Finset.univ atom).card = 2 := by
    have degree : N.incidence.pieceDegree Finset.univ Finset.univ atom = 2 := two.1
    omega
  obtain ⟨p, q, distinct, pair⟩ := Finset.card_eq_two.mp card
  have pMem : p ∈ N.incidence.fixedPiecePortsAt Finset.univ Finset.univ atom := by
    rw [pair]
    exact Finset.mem_insert_self _ _
  have qMem : q ∈ N.incidence.fixedPiecePortsAt Finset.univ Finset.univ atom := by
    rw [pair]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have whole (port : N.incidence.Port) :
      port ∈ N.incidence.fixedPiecePortsAt Finset.univ Finset.univ atom ↔
        N.incidence.portAtom port = atom ∧
          N.incidence.edgeForm (N.incidence.portEdge port) = .nonemptyEnd .fixed := by
    rw [N.incidence.mem_fixedPiecePortsAt,
      N.incidence.piecePortForm_of_inside (N.incidence.segmentIntact_univ _)
        (N.incidence.segmentIntact_univ _)]
  have pData := (whole p).mp pMem
  have qData := (whole q).mp qMem
  have distinct_original : (decode p).val ≠ (decode q).val := by
    intro same
    have retained : decode p = decode q := Subtype.ext same
    exact distinct ((decode_map p).symm.trans
      ((congrArg realization.portEquiv retained).trans (decode_map q)))
  have opposite : data.incidence.portSide (decode p).val ≠
      data.incidence.portSide (decode q).val := by
    intro same
    cases pSide : data.incidence.portSide (decode p).val with
    | bottom =>
        have qSide := same.symm.trans pSide
        have edges := (bottom_read p pData.2 pSide).trans (bottom_read q qData.2 qSide).symm
        exact distinct_original (wf.linePathWellFormed.eq_port_of_same_edge_on_side
          edges pSide qSide)
    | top =>
        have qSide := same.symm.trans pSide
        have edges := (top_read p pData.2 pSide).trans (top_read q qData.2 qSide).symm
        exact distinct_original (wf.linePathWellFormed.eq_port_of_same_edge_on_side
          edges pSide qSide)
  have originalSerial : data.incidence.SerialPortsAt (decode p).val (decode q).val :=
    ⟨(based p).trans (based q).symm, opposite, (owner p pData.2).trans (owner q qData.2).symm⟩
  have cutSerial := generalCutIncidence_serialPair_of_original_ports
    wf.linePathWellFormed wf.parentAcyclic S (decode p).val (decode q).val originalSerial
  have cutLine : (generalCutData data wf S).incidence.lineOfEdge (decode p).edge.val =
      (generalCutData data wf S).incidence.lineOfEdge (decode q).edge.val := by
    rcases cutSerial with forward | backward
    · exact forward.2.2
    · exact backward.2.2.symm
  have outputLine : N.incidence.lineOfEdge (N.incidence.portEdge p) =
      N.incidence.lineOfEdge (N.incidence.portEdge q) := by
    rw [edge_read, edge_read, realization.lineOfEdge_map, realization.lineOfEdge_map]
    apply congrArg realization.lineEquiv
    exact Subtype.ext cutLine
  have outputO : N.incidence.atomKind atom = .O := by
    rw [← pData.1, atom_read, realization.atomKind_map]
    change data.incidence.atomKind (data.incidence.portAtom (decode p).val) = .O
    rw [based]
    exact isO
  apply two.2.2 outputO p pMem q qMem distinct
  refine ⟨pData.1.trans qData.1.symm, ?_, outputLine⟩
  rw [side_read, side_read]
  exact opposite

/-- The literal two replacements of the actual deletion are both nonempty
when THIS complement fixed output has the whole elementary {2} shape. -/
theorem replacement_not_empty {source target : MoleculeData}
    (deletion : ODeletion source target)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsTwo
        Finset.univ Finset.univ) :
    target.incidence.edgeForm deletion.firstReplacement ≠ .emptyEnd ∧
      target.incidence.edgeForm deletion.secondReplacement ≠ .emptyEnd := by
  constructor
  · intro empty
    have forms := deletion.firstReplacement_isEmptyEnd_iff.mp empty
    exact no_free_strand_of_whole_two source deletion.sourceWellFormed
      deletion.site.atom deletion.site.isO deletion.site.first deletion.site.second
      deletion.site.bottom_edges deletion.site.top_edges forms.1 forms.2 shape
  · intro empty
    have forms := deletion.secondReplacement_isEmptyEnd_iff.mp empty
    apply no_free_strand_of_whole_two source deletion.sourceWellFormed
      deletion.site.atom deletion.site.isO deletion.site.second deletion.site.first
      (fun edge => (deletion.site.bottom_edges edge).trans or_comm)
      (fun edge => (deletion.site.top_edges edge).trans or_comm) forms.1 forms.2 shape

/-- Exactly C2189's replacement-only Extra carrier is empty. This statement
does not remove or constrain any old isolated empty edge of the free output. -/
theorem extra_isEmpty {source target : MoleculeData}
    (deletion : ODeletion source target)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsTwo
        Finset.univ Finset.univ) :
    IsEmpty {edge : target.incidence.Edge //
      (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
        target.incidence.edgeForm edge = EdgeForm.emptyEnd} := by
  have nonempty := replacement_not_empty deletion shape
  refine ⟨?_⟩
  rintro ⟨edge, ⟨first | second, empty⟩⟩
  · exact nonempty.1 (first ▸ empty)
  · exact nonempty.2 (second ▸ empty)

end

end Boltzmann.Molecule.ReviewerP814MixedTwoNoExtra
