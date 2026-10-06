module

public import Boltzmann.Molecule.Definition818ActualCreatedFixedOrigin
public import Boltzmann.Molecule.ActualSingleFixedComponentPresentation
public import Boltzmann.Molecule.OSurgery

/-!
# The empty partner of the actual singleton-complement normal O cut

The shape premise concerns THIS fixed output, for selection univ.erase site,
not a terminal of an earlier cut tree. A nonempty splice supplies a genuine
bond and hence an affected class with a created fixed copy. The two serial
strands have different original lines. Whole-{3} allows only one fixed edge.
Conversely, two empty splices would make every site port inherited free.
All unrelated fixed and isolated empty components remain untouched.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSingletonComplementEmpty

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOrderedCoordinates
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutRaw RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutFixedData ActualCreatedFixedOrigin

noncomputable section

private theorem whole_three_fixed (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsThree Finset.univ Finset.univ) :
    ∃ port : data.incidence.Port,
      data.incidence.edgeForm (data.incidence.portEdge port) = .nonemptyEnd .fixed ∧
      ∀ edge : Definition73FixedEdge data.incidence, edge.val = data.incidence.portEdge port := by
  obtain ⟨atom, atoms, degree⟩ := shape
  have only (other : data.incidence.Atom) : other = atom := by
    have member := Finset.mem_univ other
    rw [atoms] at member
    exact Finset.mem_singleton.mp member
  have balance := data.incidence.pieceDegree_add_card_fixedPiecePortsAt
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts Finset.univ Finset.univ atom
  have card : (data.incidence.fixedPiecePortsAt Finset.univ Finset.univ atom).card = 1 := by
    omega
  obtain ⟨port, singleton⟩ := Finset.card_eq_one.mp card
  have whole (other : data.incidence.Port) :
      other ∈ data.incidence.fixedPiecePortsAt Finset.univ Finset.univ atom ↔
      data.incidence.portAtom other = atom ∧
        data.incidence.edgeForm (data.incidence.portEdge other) = .nonemptyEnd .fixed := by
    rw [data.incidence.mem_fixedPiecePortsAt,
      data.incidence.piecePortForm_of_inside (data.incidence.segmentIntact_univ _)
        (data.incidence.segmentIntact_univ _)]
  have member : port ∈ data.incidence.fixedPiecePortsAt Finset.univ Finset.univ atom := by
    rw [singleton]
    exact Finset.mem_singleton_self _
  refine ⟨port, ((whole port).mp member).2, ?_⟩
  intro edge
  have form := (data.incidence.mem_fixedEndEdges edge.val).mp edge.property
  have arity := wf.nonemptyEndsHaveOnePort edge.val .fixed form
  obtain ⟨other, incident⟩ := Finset.card_pos.mp
    (by omega : 0 < (data.incidence.portsOfEdge edge.val).card)
  have read := (data.incidence.mem_portsOfEdge edge.val other).mp incident
  have fixed : data.incidence.edgeForm (data.incidence.portEdge other) = .nonemptyEnd .fixed := by
    rw [read]
    exact form
  have belongs := (whole other).mpr ⟨only _, fixed⟩
  rw [singleton, Finset.mem_singleton] at belongs
  exact read.symm.trans (congrArg data.incidence.portEdge belongs)

private theorem canonical_member {M : RawIncidence} (path : M.LinePathWellFormed)
    (edgeClass : M.MaximalOvSegment) (edge : M.Edge) (member : edge ∈ edgeClass.val)
    (atom : M.Atom) (side : Side) (incident : M.EdgeAtAtomOnSide atom side edge) :
    atom ∈ M.segmentAtoms (canonicalOriginalSegment path edgeClass).firstEdge := by
  have first : (canonicalOriginalSegment path edgeClass).firstEdge ∈ edgeClass.val := by
    rw [← canonicalOriginalSegment_edges path edgeClass]
    exact List.mem_toFinset.mpr (canonicalOriginalSegment path edgeClass).firstEdge_mem
  obtain ⟨port, based, _, read⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp incident
  refine (M.mem_segmentAtoms _ _).mpr ⟨port, based, ?_⟩
  rw [read]
  exact M.sameMaximalOvSegment_of_mem_maximalOvSegment edgeClass first member

private theorem nonempty_splice_copy (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom) (isO : data.incidence.atomKind site = .O)
    (strand : OStrandAt data.incidence site) (result : EdgeForm)
    (splice : OSpliceEdgeForms (data.incidence.edgeForm strand.lower)
      (data.incidence.edgeForm strand.upper) result) (nonempty : result ≠ .emptyEnd) :
    ∃ (edgeClass : AffectedOriginalClass wf.linePathWellFormed (Finset.univ.erase site))
      (_ : AffectedFixedCopy wf.linePathWellFormed wf.parentAcyclic
        (Finset.univ.erase site) edgeClass),
      edgeClass.val = data.incidence.maximalOvSegmentOf strand.lower := by
  let M := data.incidence
  let c := M.maximalOvSegmentOf strand.lower
  have upperMember : strand.upper ∈ c.val :=
    (M.mem_maximalOvSegmentEdges _ _).mpr
      (M.sameMaximalOvSegment_of_oSerialNext (strand.oSerialNext isO))
  obtain ⟨bond, bondForm, bondMember⟩ :
      ∃ edge : M.Edge, M.edgeForm edge = .bond ∧ edge ∈ c.val := by
    rcases splice.exact_cases with h | h | h | h
    · exact ⟨strand.lower, h.1, M.mem_maximalOvSegmentOf _⟩
    · exact ⟨strand.lower, h.1, M.mem_maximalOvSegmentOf _⟩
    · exact ⟨strand.upper, h.2.1, upperMember⟩
    · exact False.elim (nonempty h.2.2)
  have siteMember := canonical_member wf.linePathWellFormed c strand.lower
    (M.mem_maximalOvSegmentOf _) site .bottom strand.serial.1
  let endpoints := wf.bondOrientation.parentVia_endpoints ⟨bond, bondForm⟩
  have distinct := wf.parentAcyclic.parent_ne ⟨bond, endpoints⟩
  have parentMember := canonical_member wf.linePathWellFormed c bond bondMember
    _ .bottom endpoints.2.1
  have childMember := canonical_member wf.linePathWellFormed c bond bondMember
    _ .top endpoints.2.2
  have selected : ∃ atom ∈ M.segmentAtoms (canonicalOriginalSegment wf.linePathWellFormed c).firstEdge,
      atom ∈ Finset.univ.erase site := by
    by_cases same : wf.bondOrientation.parentAtom ⟨bond, bondForm⟩ = site
    · refine ⟨_, childMember, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      intro childSame
      exact distinct (same.trans childSame.symm)
    · exact ⟨_, parentMember, Finset.mem_erase.mpr ⟨same, Finset.mem_univ _⟩⟩
  let edgeClass : AffectedOriginalClass wf.linePathWellFormed (Finset.univ.erase site) :=
    ⟨c, selected, site, siteMember, Finset.notMem_erase site Finset.univ⟩
  let indices := atomBondCountIndexEquiv wf.linePathWellFormed wf.parentAcyclic
    (canonicalOriginalSegment wf.linePathWellFormed c)
    (canonicalOriginalSegment_isMaximal wf.linePathWellFormed c)
    (affectedClass_atoms_nonempty wf.linePathWellFormed (Finset.univ.erase site) edgeClass)
  let index := indices.symm ⟨site, siteMember⟩
  have outside : index ∉ originalSelectedIndices wf.linePathWellFormed wf.parentAcyclic
      (canonicalOriginalSegment wf.linePathWellFormed c)
      (canonicalOriginalSegment_isMaximal wf.linePathWellFormed c)
      (affectedClass_atoms_nonempty wf.linePathWellFormed (Finset.univ.erase site) edgeClass)
      (Finset.univ.erase site) := by
    rw [mem_originalSelectedIndices]
    change (indices (indices.symm ⟨site, siteMember⟩)).val ∉ Finset.univ.erase site
    rw [Equiv.apply_symm_apply]
    exact Finset.notMem_erase site Finset.univ
  exact ⟨edgeClass, ⟨index, outside⟩, rfl⟩

private theorem not_both_empty {source target : MoleculeData}
    (deletion : ODeletion source target)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
        Finset.univ Finset.univ)
    (first : target.incidence.edgeForm deletion.firstReplacement = .emptyEnd)
    (second : target.incidence.edgeForm deletion.secondReplacement = .emptyEnd) : False := by
  let S := Finset.univ.erase deletion.site.atom
  let N := generalCutOutputData source deletion.sourceWellFormed S false
  obtain ⟨port, fixed, _⟩ := whole_three_fixed N
    (generalCutOutputData_wellFormed source deletion.sourceWellFormed S false) shape
  let p := generalCutOutputPortEquiv source deletion.sourceWellFormed S false port
  have based : source.incidence.portAtom p.val = deletion.site.atom := by
    have outside := of_decide_eq_false p.property
    by_contra different
    exact outside (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩)
  have formsFirst := deletion.firstReplacement_isEmptyEnd_iff.mp first
  have formsSecond := deletion.secondReplacement_isEmptyEnd_iff.mp second
  have free : source.incidence.edgeForm (source.incidence.portEdge p.val) = .nonemptyEnd .free := by
    have incidence : source.incidence.EdgeAtAtomOnSide deletion.site.atom
        (source.incidence.portSide p.val) (source.incidence.portEdge p.val) :=
      (source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨p.val, based, rfl, rfl⟩
    cases side : source.incidence.portSide p.val with
    | bottom =>
        rw [side] at incidence
        rcases (deletion.site.bottom_edges _).mp incidence with h | h
        · exact h.symm ▸ formsFirst.1
        · exact h.symm ▸ formsSecond.1
    | top =>
        rw [side] at incidence
        rcases (deletion.site.top_edges _).mp incidence with h | h
        · exact h.symm ▸ formsFirst.2
        · exact h.symm ▸ formsSecond.2
  let realization := generalCutOutputRealization source deletion.sourceWellFormed S false
  have cutRead := realization.portEdge_map (realization.portEquiv.symm port)
  rw [realization.portEquiv.apply_symm_apply] at cutRead
  rw [cutRead, realization.edgeForm_map] at fixed
  change (generalCutRaw deletion.sourceWellFormed.linePathWellFormed
    deletion.sourceWellFormed.parentAcyclic S).edgeForm
      ((generalCutRaw deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic S).portEdge p.val) = .nonemptyEnd .fixed at fixed
  rw [generalCutRaw_inherited_portForm _ _ _ _ (by rw [free]; decide), free] at fixed
  cases fixed

/-- Whole-{3} of this actual singleton-complement fixed output forces exactly
one of the two literal replacement edges to be empty. No old terminal shape
is transported into this premise. -/
theorem replacement_empty_exclusive {source target : MoleculeData}
    (deletion : ODeletion source target)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
        Finset.univ Finset.univ) :
    (target.incidence.edgeForm deletion.firstReplacement = .emptyEnd ∧
      target.incidence.edgeForm deletion.secondReplacement ≠ .emptyEnd) ∨
    (target.incidence.edgeForm deletion.secondReplacement = .emptyEnd ∧
      target.incidence.edgeForm deletion.firstReplacement ≠ .emptyEnd) := by
  by_cases first : target.incidence.edgeForm deletion.firstReplacement = .emptyEnd
  · exact Or.inl ⟨first, fun second => not_both_empty deletion shape first second⟩
  by_cases second : target.incidence.edgeForm deletion.secondReplacement = .emptyEnd
  · exact Or.inr ⟨second, first⟩
  obtain ⟨c₁, f₁, class₁⟩ := nonempty_splice_copy source deletion.sourceWellFormed
    deletion.site.atom deletion.site.isO deletion.site.first _ deletion.firstReplacementForm first
  obtain ⟨c₂, f₂, class₂⟩ := nonempty_splice_copy source deletion.sourceWellFormed
    deletion.site.atom deletion.site.isO deletion.site.second _ deletion.secondReplacementForm second
  let S := Finset.univ.erase deletion.site.atom
  obtain ⟨_, _, unique⟩ := whole_three_fixed
    (generalCutOutputData source deletion.sourceWellFormed S false)
    (generalCutOutputData_wellFormed source deletion.sourceWellFormed S false) shape
  have copies : createdFixedOutput source deletion.sourceWellFormed S c₁ f₁ =
      createdFixedOutput source deletion.sourceWellFormed S c₂ f₂ :=
    Subtype.ext ((unique _).trans (unique _).symm)
  have whole := congrArg (generalCutOutputFixedEdge source deletion.sourceWellFormed S false) copies
  rw [createdFixedOutput_whole, createdFixedOutput_whole] at whole
  have equal := (generalCutFixedEdgeEquiv deletion.sourceWellFormed.linePathWellFormed
    deletion.sourceWellFormed.parentAcyclic S).symm.injective whole
  have classes := congrArg (fun copy : Σ c : AffectedOriginalClass
    deletion.sourceWellFormed.linePathWellFormed S,
      AffectedFixedCopy deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic S c => copy.1.val) (Sum.inr.inj equal)
  rw [class₁, class₂] at classes
  have member : deletion.site.second.lower ∈
      (source.incidence.maximalOvSegmentOf deletion.site.first.lower).val := by
    rw [classes]
    exact source.incidence.mem_maximalOvSegmentOf _
  exact False.elim (deletion.site.distinct_lines
    (source.incidence.lineOfEdge_eq_of_sameMaximalOvSegment
      ((source.incidence.mem_maximalOvSegmentEdges _ _).mp member)))

/-- The literal Extra predicate has one unique edge, not merely a chosen
phase coordinate or a supplied cardinality. All old empty edges are outside
this replacement-only predicate and are not removed. -/
theorem exists_unique_empty_replacement {source target : MoleculeData}
    (deletion : ODeletion source target)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
        Finset.univ Finset.univ) :
    ∃! edge : target.incidence.Edge,
      (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
        target.incidence.edgeForm edge = .emptyEnd := by
  rcases replacement_empty_exclusive deletion shape with ⟨first, second⟩ | ⟨second, first⟩
  · refine ⟨deletion.firstReplacement, ⟨Or.inl rfl, first⟩, ?_⟩
    rintro edge ⟨equal | equal, empty⟩
    · exact equal
    · exact False.elim (second (equal ▸ empty))
  · refine ⟨deletion.secondReplacement, ⟨Or.inr rfl, second⟩, ?_⟩
    rintro edge ⟨equal | equal, empty⟩
    · exact False.elim (first (equal ▸ empty))
    · exact equal

end
end Boltzmann.Molecule.ActualSingletonComplementEmpty
