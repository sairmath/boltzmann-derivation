module

public import Boltzmann.Estimates.Prop97ActualRecLargeMarkedFreePortForms
public import Boltzmann.Molecule.EdgeEquivOfPortKernel
public import Boltzmann.Molecule.Cutting.ToyCutEmptyOutputs
public import Boltzmann.Molecule.Definition83GeneralCutLayers

/-!
# Complete marked free edge carriers

Both free outputs retain each original empty edge exactly once. Their
nonempty edges are the literal port fibers proved equal on the same marked
union. The resulting edge equivalence includes every empty edge, and
commutes with the already fixed atom and port decoders. It asserts no link
or particle-line map and does not identify the toy tally with a general tally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents
open OvSegment.GeneralCutLinePath OvSegment.GeneralCutInheritedEnds
open OvSegment.GeneralCutLayers

noncomputable section

attribute [local instance] Classical.propDecidable

private theorem component_serial_ports
    {source target : MoleculeData} {components : Finset source.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source target components)
    (p q : target.incidence.Port) :
    target.incidence.SerialPortsAt p q ↔ source.incidence.SerialPortsAt
      (restriction.portEquiv.symm p).val (restriction.portEquiv.symm q).val := by
  have owner (port : target.incidence.Port) :
      source.incidence.portAtom (restriction.portEquiv.symm port).val =
        (restriction.atomEquiv.symm (target.incidence.portAtom port)).val := by
    have mapped := restriction.portAtom_map (restriction.portEquiv.symm port)
    rw [Equiv.apply_symm_apply] at mapped
    have decoded := congrArg restriction.atomEquiv.symm mapped
    rw [Equiv.symm_apply_apply] at decoded
    exact (congrArg Subtype.val decoded).symm
  have sides (port : target.incidence.Port) :
      target.incidence.portSide port = source.incidence.portSide
        (restriction.portEquiv.symm port).val := by
    simpa only [Equiv.apply_symm_apply] using
      restriction.portSide_map (restriction.portEquiv.symm port)
  have edge (port : target.incidence.Port) : target.incidence.portEdge port =
      restriction.edgeEquiv (restriction.portEquiv.symm port).edge := by
    simpa only [Equiv.apply_symm_apply] using
      restriction.portEdge_map (restriction.portEquiv.symm port)
  have lines (port : target.incidence.Port) :
      target.incidence.lineOfEdge (target.incidence.portEdge port) =
        restriction.lineEquiv
          ((restriction.portEquiv.symm port).edge.line restriction.sourceWellFormed) := by
    rw [edge]
    exact restriction.lineOfEdge_map _
  have ownerIff : target.incidence.portAtom p = target.incidence.portAtom q ↔
      source.incidence.portAtom (restriction.portEquiv.symm p).val =
        source.incidence.portAtom (restriction.portEquiv.symm q).val := by
    rw [owner p, owner q]
    constructor
    · exact fun same => congrArg (fun atom => (restriction.atomEquiv.symm atom).val) same
    · exact fun same => restriction.atomEquiv.symm.injective (Subtype.ext same)
  have lineIff : target.incidence.lineOfEdge (target.incidence.portEdge p) =
      target.incidence.lineOfEdge (target.incidence.portEdge q) ↔
      source.incidence.lineOfEdge
        (source.incidence.portEdge (restriction.portEquiv.symm p).val) =
        source.incidence.lineOfEdge
          (source.incidence.portEdge (restriction.portEquiv.symm q).val) := by
    rw [lines p, lines q]
    constructor
    · exact fun same => congrArg Subtype.val (restriction.lineEquiv.injective same)
    · exact fun same => congrArg restriction.lineEquiv (Subtype.ext same)
  unfold SerialPortsAt
  rw [ownerIff, sides p, sides q, lineIff]

private theorem reline_serial_ports (M : RawIncidence) (p q : M.Port) :
    M.toyCutReline.SerialPortsAt p q ↔ M.SerialPortsAt p q := by
  constructor
  · rintro ⟨owner, opposite, line⟩
    refine ⟨owner, opposite, ?_⟩
    have original := congrArg M.toyCutRelineOldLine line
    exact (toyCutRelineOldLine_lineOfEdge M (M.portEdge p)).symm.trans
      (original.trans (toyCutRelineOldLine_lineOfEdge M (M.portEdge q)))
  · rintro ⟨owner, opposite, line⟩
    refine ⟨owner, opposite, ?_⟩
    cases first : M.portSide p <;> cases second : M.portSide q
    · exact False.elim (opposite (first.trans second.symm))
    · have serial : M.SerialAt (M.portAtom p) (M.portEdge p) (M.portEdge q) :=
        ⟨(M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, first, rfl⟩,
          (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, owner.symm, second, rfl⟩, line⟩
      exact congrArg M.toyCutLineEquivIdentity (M.toyCutLineOwner_eq_of_serialAt serial)
    · have serial : M.SerialAt (M.portAtom p) (M.portEdge q) (M.portEdge p) :=
        ⟨(M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, owner.symm, second, rfl⟩,
          (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, first, rfl⟩, line.symm⟩
      exact (congrArg M.toyCutLineEquivIdentity
        (M.toyCutLineOwner_eq_of_serialAt serial)).symm
    · exact False.elim (opposite (first.trans second.symm))

private theorem toy_free_serial_ports
    (data : MoleculeData) (wf : data.WellFormed) (Y : Finset data.incidence.Atom)
    (p q : (data.toyCutOutput wf Y true).incidence.Port) :
    (data.toyCutOutput wf Y true).incidence.SerialPortsAt p q ↔
      data.incidence.SerialPortsAt (data.toyCutOutputPorts wf Y true p).val
        (data.toyCutOutputPorts wf Y true q).val := by
  let restriction := data.incidence.toyCutOutputRealization Y
    (data.toyCutLayers wf Y) (data.toyCutLinks wf Y)
    (data.toyCutData_wellFormed wf Y) true
  have restricted := component_serial_ports restriction p q
  change (data.toyCutOutput wf Y true).incidence.SerialPortsAt p q ↔
    (data.incidence.toyCutRaw Y).toyCutReline.SerialPortsAt
      (data.toyCutOutputPorts wf Y true p).val
      (data.toyCutOutputPorts wf Y true q).val at restricted
  refine restricted.trans ?_
  refine (reline_serial_ports (data.incidence.toyCutRaw Y) _ _).trans ?_
  simp only [SerialPortsAt, Equiv.symm_apply_apply, toyCutPortCopy]

private theorem actual_free_edge_form
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (edge : (generalCutOutputData data wf A true).incidence.Edge) :
    (generalCutOutputData data wf A true).incidence.edgeForm edge =
      (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic A).edgeForm
        (generalCutOutputEdgeEquiv data wf A true edge).val := by
  let restriction := generalCutOutputRealization data wf A true
  have form := restriction.edgeForm_map (restriction.edgeEquiv.symm edge)
  change (generalCutOutputData data wf A true).incidence.edgeForm
      (restriction.edgeEquiv (restriction.edgeEquiv.symm edge)) =
    (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic A).edgeForm
      (generalCutOutputEdgeEquiv data wf A true edge).val at form
  rwa [Equiv.apply_symm_apply] at form

private def actual_free_empty_edge
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (edge : ↥data.incidence.emptyEndEdges) :
    ↥(generalCutOutputData data wf A true).incidence.emptyEndEdges := by
  let original : ↥data.incidence.endEdges :=
    ⟨edge.val, (data.incidence.mem_endEdges _).mpr
      (Or.inr (Or.inr ((data.incidence.mem_emptyEndEdges _).mp edge.property)))⟩
  let retained := generalCutRetainedEnd wf.linePathWellFormed wf.parentAcyclic A original
  have empty :
      (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic A).edgeForm retained = .emptyEnd :=
    (generalCutRetainedEnd_form wf.linePathWellFormed wf.parentAcyclic A original).trans
      ((data.incidence.mem_emptyEndEdges _).mp edge.property)
  let selected : {edge : (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic A).Edge //
      decide (GeneralCutEdgeFree data wf A edge) = true} :=
    ⟨retained, decide_eq_true (generalCutEdgeFree_of_emptyEnd data wf A retained empty)⟩
  refine ⟨(generalCutOutputEdgeEquiv data wf A true).symm selected, ?_⟩
  apply ((generalCutOutputData data wf A true).incidence.mem_emptyEndEdges _).mpr
  rw [actual_free_edge_form, Equiv.apply_symm_apply]
  exact empty

private theorem actual_free_empty_edge_decode
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (edge : ↥data.incidence.emptyEndEdges) :
    (generalCutOutputEdgeEquiv data wf A true (actual_free_empty_edge data wf A edge).val).val =
      generalCutRetainedEnd wf.linePathWellFormed wf.parentAcyclic A
        ⟨edge.val, (data.incidence.mem_endEdges _).mpr
          (Or.inr (Or.inr ((data.incidence.mem_emptyEndEdges _).mp edge.property)))⟩ := by
  change ((generalCutOutputEdgeEquiv data wf A true)
    ((generalCutOutputEdgeEquiv data wf A true).symm _)).val = _
  rw [Equiv.apply_symm_apply]

/-- The actual free general output retains precisely the original empty
edges, by their original identities, including an empty whole selection. -/
def q97ActualGeneralFreeEmptyEdgeEquiv
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom) :
    ↥data.incidence.emptyEndEdges ≃
      ↥(generalCutOutputData data wf A true).incidence.emptyEndEdges := by
  apply Equiv.ofBijective (actual_free_empty_edge data wf A)
  constructor
  · intro first second same
    apply Subtype.ext
    have decoded := congrArg
      (fun edge => (generalCutOutputEdgeEquiv data wf A true edge.val).val) same
    rw [actual_free_empty_edge_decode, actual_free_empty_edge_decode] at decoded
    have original := generalCutRetainedEnd_injective wf.linePathWellFormed
      wf.parentAcyclic A decoded
    exact congrArg (fun edge : ↥data.incidence.endEdges => edge.val) original
  · intro edge
    have empty :
        (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic A).edgeForm
          (generalCutOutputEdgeEquiv data wf A true edge.val).val = .emptyEnd :=
      (actual_free_edge_form data wf A edge.val).symm.trans
        (((generalCutOutputData data wf A true).incidence.mem_emptyEndEdges _).mp edge.property)
    obtain ⟨original, originalEmpty, retained⟩ := generalCut_emptyEnd_inherited
      wf.linePathWellFormed wf.parentAcyclic A
      (generalCutOutputEdgeEquiv data wf A true edge.val).val empty
    let source : ↥data.incidence.emptyEndEdges :=
      ⟨original, (data.incidence.mem_emptyEndEdges _).mpr originalEmpty⟩
    refine ⟨source, Subtype.ext ?_⟩
    apply (generalCutOutputEdgeEquiv data wf A true).injective
    apply Subtype.ext
    rw [actual_free_empty_edge_decode]
    exact retained

private def marked_free_empty_edges
    (data : MoleculeData) (wf : data.WellFormed) (Y : Finset data.incidence.Atom) :
    {edge : (data.toyCutOutput wf Y true).incidence.Edge //
      (data.toyCutOutput wf Y true).incidence.edgeForm edge = .emptyEnd} ≃
    {edge : (generalCutOutputData data wf Y true).incidence.Edge //
      (generalCutOutputData data wf Y true).incidence.edgeForm edge = .emptyEnd} :=
  (Equiv.subtypeEquivRight (fun edge =>
    ((data.toyCutOutput wf Y true).incidence.mem_emptyEndEdges edge).symm)).trans
    ((data.incidence.toyCutFreeEmptyEquiv Y wf.linePathWellFormed.emptyEndArity
      (data.toyCutLayers wf Y) (data.toyCutLinks wf Y)
      (data.toyCutData_wellFormed wf Y)).symm.trans
      ((q97ActualGeneralFreeEmptyEdgeEquiv data wf Y).trans
        (Equiv.subtypeEquivRight (fun edge =>
          (generalCutOutputData data wf Y true).incidence.mem_emptyEndEdges edge))))

/-- Literal atom correspondence on the same marked free output. -/
def q97ActualMarkedFreeAtomEquiv
    (data : MoleculeData) (wf : data.WellFormed) (Y : Finset data.incidence.Atom) :
    (data.toyCutOutput wf Y true).incidence.Atom ≃
      (generalCutOutputData data wf Y true).incidence.Atom :=
  (data.toyCutOutputAtoms wf Y true).trans
    (generalCutOutputAtomEquiv data wf Y true).symm

/-- Full edge correspondence supplied by the same marked union. It uses
the real empty-edge identities separately from the nonempty port fibers. -/
def q97ActualMarkedFreeEdgeEquiv
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement)
    (empty : R.deleted = ∅)
    (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) {J : Type*}
    (X : J → Finset data.incidence.Atom) :
    let Y := data.incidence.p1211MarkedUnion (R.atomsThinIcc lower upper) X
    (data.toyCutOutput wf Y true).incidence.Edge ≃
      (generalCutOutputData data wf Y true).incidence.Edge := by
  intro Y
  exact edgeEquivOfPortKernelAndEmptyEdges
    (data.toyCutOutput wf Y true).incidence (generalCutOutputData data wf Y true).incidence
    (data.toyCutOutput_wellFormed wf Y true).linePathWellFormed
    (generalCutOutputData_wellFormed data wf Y true).linePathWellFormed
    (q97ActualMarkedFreePortEquiv data wf Y)
    (fun first second =>
      ((q97_actual_marked_thin_free_port_forms data wf R empty ordered lower upper X).2
        first second).symm)
    (marked_free_empty_edges data wf Y)

/-- Every mapped marked port lands at its actual mapped edge. Forms
agree on the entire edge carrier, including all original empty edges. -/
theorem q97_actual_marked_free_edge_carrier_readback
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement)
    (empty : R.deleted = ∅)
    (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) {J : Type*}
    (X : J → Finset data.incidence.Atom) :
    let Y := data.incidence.p1211MarkedUnion (R.atomsThinIcc lower upper) X
    let toy := (data.toyCutOutput wf Y true).incidence
    let actual := (generalCutOutputData data wf Y true).incidence
    let ports := q97ActualMarkedFreePortEquiv data wf Y
    let edges := q97ActualMarkedFreeEdgeEquiv data wf R empty ordered lower upper X
    (∀ port, edges (toy.portEdge port) = actual.portEdge (ports port)) ∧
      (∀ edge, actual.edgeForm (edges edge) = toy.edgeForm edge) := by
  intro Y toy actual ports edges
  have kernel := (q97_actual_marked_thin_free_port_forms data wf R empty ordered lower upper X).2
  have forms := (q97_actual_marked_thin_free_port_forms data wf R empty ordered lower upper X).1
  have portEdge (port : toy.Port) : edges (toy.portEdge port) = actual.portEdge (ports port) :=
    edgeEquivOfPortKernelAndEmptyEdges_portEdge toy actual
      (data.toyCutOutput_wellFormed wf Y true).linePathWellFormed
      (generalCutOutputData_wellFormed data wf Y true).linePathWellFormed
      ports (fun first second => (kernel first second).symm)
      (marked_free_empty_edges data wf Y) port
  refine ⟨portEdge, ?_⟩
  intro edge
  by_cases sourceEmpty : toy.edgeForm edge = .emptyEnd
  · have mapped := edgeEquivOfPortKernelAndEmptyEdges_empty toy actual
      (data.toyCutOutput_wellFormed wf Y true).linePathWellFormed
      (generalCutOutputData_wellFormed data wf Y true).linePathWellFormed
      ports (fun first second => (kernel first second).symm)
      (marked_free_empty_edges data wf Y) ⟨edge, sourceEmpty⟩
    have same : edges edge =
        ((marked_free_empty_edges data wf Y) ⟨edge, sourceEmpty⟩).val := mapped
    rw [same]
    exact ((marked_free_empty_edges data wf Y) ⟨edge, sourceEmpty⟩).property.trans sourceEmpty.symm
  · obtain ⟨port, same⟩ := (toy.edge_ne_emptyEnd_iff_exists_port
      (data.toyCutOutput_wellFormed wf Y true).linePathWellFormed edge).mp sourceEmpty
    rw [← same, portEdge]
    exact forms port

/-- Actual atom, side and O-serial readback on the same free selection.
This uses local serial pairing, including retained O atoms, rather than
asserting a whole particle-line or initial-link isomorphism. -/
theorem q97_actual_marked_free_local_incidence
    (data : MoleculeData) (wf : data.WellFormed) (Y : Finset data.incidence.Atom) :
    let toy := (data.toyCutOutput wf Y true).incidence
    let actual := (generalCutOutputData data wf Y true).incidence
    let atoms := q97ActualMarkedFreeAtomEquiv data wf Y
    let ports := q97ActualMarkedFreePortEquiv data wf Y
    (∀ atom, actual.atomKind (atoms atom) = toy.atomKind atom) ∧
      (∀ port, actual.portAtom (ports port) = atoms (toy.portAtom port)) ∧
      (∀ port, actual.portSide (ports port) = toy.portSide port) ∧
      (∀ first second, actual.SerialPortsAt (ports first) (ports second) ↔
        toy.SerialPortsAt first second) := by
  intro toy actual atoms ports
  have atomRead (atom : toy.Atom) :
      generalCutOutputAtomEquiv data wf Y true (atoms atom) =
        data.toyCutOutputAtoms wf Y true atom := by
    change (generalCutOutputAtomEquiv data wf Y true)
      ((generalCutOutputAtomEquiv data wf Y true).symm _) = _
    rw [Equiv.apply_symm_apply]
  have portRead (port : toy.Port) :
      generalCutOutputPortEquiv data wf Y true (ports port) =
        data.toyCutOutputPorts wf Y true port := by
    change (generalCutOutputPortEquiv data wf Y true)
      ((generalCutOutputPortEquiv data wf Y true).symm _) = _
    rw [Equiv.apply_symm_apply]
  obtain ⟨kinds, owners, _, sides, serial⟩ := p1218_actual_output_literal_decoders data wf Y true
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro atom
    rw [kinds, atomRead]
    exact (data.incidence.toyCutOutput_atomKind Y
      (data.toyCutLayers wf Y) (data.toyCutLinks wf Y)
      (data.toyCutData_wellFormed wf Y) true atom).symm
  · intro port
    apply (generalCutOutputAtomEquiv data wf Y true).injective
    apply Subtype.ext
    rw [atomRead]
    have actualOwner := owners (ports port)
    rw [portRead] at actualOwner
    have toyOwner := (data.toyCutOutput_port_incidence wf Y true port).1
    exact actualOwner.symm.trans toyOwner.symm
  · intro port
    rw [sides, portRead]
    exact (data.toyCutOutput_port_incidence wf Y true port).2.1.symm
  · intro first second
    rw [serial, portRead, portRead]
    exact (toy_free_serial_ports data wf Y first second).symm

end
end Boltzmann.Molecule.RawIncidence
