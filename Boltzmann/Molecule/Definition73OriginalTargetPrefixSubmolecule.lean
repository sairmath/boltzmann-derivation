module

public import Boltzmann.Molecule.Definition73OriginalTargetPrefixPortEdges
public import Boltzmann.Molecule.Definition73OriginalTargetPrefixEdgeForms

/-!
# The actual prescribed word realizes the original strict atom prefix

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.17,
including Footnote 6 and the final all-O-deletion paragraph, and
Definition 8.1(3). The source here is the ORIGINAL supplied C-target,
with its original atom, port, edge and particle-line identities.

The existing chronological atom, port and complete edge decoders construct
the existing `AtomSubmoleculeRealization`, not a newly weakened predicate.
Every incident word edge is decoded through an actual port, and every
retained original edge is lifted through an actual retained port. Thus
incident-edge coverage and the full serial relation are proved without a
cardinality or incidence-alignment assumption. Original fullness is explicit
and is used only to identify the induced edge forms.

This bare incidence certificate needs a positive prescribed layer count,
but no Footnote-6 band premise. The actual prescribed target has its own
proved well-formedness; the clipped layer reader in a genuine band remains
separate. Initial links, empty-line completion and layer/lifespan comparison
are outside this existing certificate. In particular, this is neither a
RawIncidenceIso nor the old uncapped positive-candidate certificate, and
asserts no semantic oracle acceptance or terminal-germ identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Boltzmann.HardSphere Classical
open scoped NNReal

noncomputable section

/-- Assemble only the existing incidence certificate from complete literal
decoders. The incident-edge carrier and serial reflection are derived here. -/
private def submoleculeOfPrefixDecoders
    {ambient actual : MoleculeData} {selected : AtomSubmolecule ambient}
    (ambientWF : ambient.WellFormed) (actualWF : actual.WellFormed)
    (atoms : actual.incidence.Atom ≃ RetainedSubmoleculeAtom ambient selected)
    (ports : actual.incidence.Port ≃ RetainedSubmoleculePort ambient selected)
    (edges : actual.incidence.Edge ≃ ambient.AllLineAtomPrefixEdge selected)
    (lines : actual.incidence.Line ≃ ambient.incidence.Line)
    (portAtom : ∀ port, (ports port).atom = atoms (actual.incidence.portAtom port))
    (portSide : ∀ port,
      ambient.incidence.portSide (ports port).1 = actual.incidence.portSide port)
    (portEdge : ∀ port,
      edges (actual.incidence.portEdge port) = Sum.inl (ports port).edge)
    (edgeLine : ∀ edge,
      lines (actual.incidence.lineOfEdge edge) =
        ambient.allLineAtomPrefixEdgeLine selected (edges edge))
    (atomKind : ∀ atom : RetainedSubmoleculeAtom ambient selected,
      actual.incidence.atomKind (atoms.symm atom) = ambient.incidence.atomKind atom.1)
    (edgeForm : ∀ edge : RetainedSubmoleculeEdge ambient selected,
      AtomSubmoleculeInducedEdgeForm ambient selected edge.1
        (actual.incidence.edgeForm (edges.symm (Sum.inl edge)))) :
    AtomSubmoleculeRealization ambient actual selected := by
  have portEdgeInverse (port : RetainedSubmoleculePort ambient selected) :
      actual.incidence.portEdge (ports.symm port) = edges.symm (Sum.inl port.edge) := by
    apply edges.injective
    simpa only [ports.apply_symm_apply, edges.apply_symm_apply] using
      portEdge (ports.symm port)
  let incidentMap : RetainedSubmoleculeEdge ambient selected →
      AtomIncidentTargetEdge actual := fun edge =>
    ⟨edges.symm (Sum.inl edge), by
      obtain ⟨port, sameEdge, retained⟩ := edge.2
      let keptPort : RetainedSubmoleculePort ambient selected := ⟨port, retained⟩
      refine ⟨ports.symm keptPort, ?_⟩
      have keptEdge : keptPort.edge = edge := Subtype.ext sameEdge
      exact (portEdgeInverse keptPort).trans (congrArg (fun e => edges.symm (Sum.inl e))
        keptEdge)⟩
  have incidentBijective : Function.Bijective incidentMap := by
    constructor
    · intro first second same
      apply Subtype.ext
      have values := congrArg Subtype.val same
      have sums : (Sum.inl first : ambient.AllLineAtomPrefixEdge selected) =
          Sum.inl second := edges.symm.injective values
      exact congrArg Subtype.val (Sum.inl.inj sums)
    · intro edge
      obtain ⟨port, sameEdge⟩ := edge.2
      refine ⟨(ports port).edge, ?_⟩
      apply Subtype.ext
      change edges.symm (Sum.inl (ports port).edge) = edge.1
      exact (congrArg edges.symm (portEdge port)).symm.trans
        ((edges.symm_apply_apply _).trans sameEdge)
  let incidentEquiv : RetainedSubmoleculeEdge ambient selected ≃
      AtomIncidentTargetEdge actual := Equiv.ofBijective incidentMap incidentBijective
  have portAtomInverse (port : RetainedSubmoleculePort ambient selected) :
      actual.incidence.portAtom (ports.symm port) = atoms.symm port.atom := by
    apply atoms.injective
    simpa only [ports.apply_symm_apply, atoms.apply_symm_apply] using
      (portAtom (ports.symm port)).symm
  have portSideInverse (port : RetainedSubmoleculePort ambient selected) :
      actual.incidence.portSide (ports.symm port) = ambient.incidence.portSide port.1 := by
    simpa only [ports.apply_symm_apply] using (portSide (ports.symm port)).symm
  have incidentLine (edge : RetainedSubmoleculeEdge ambient selected) :
      lines (actual.incidence.lineOfEdge (incidentEquiv edge).1) =
        ambient.incidence.lineOfEdge edge.1 := by
    change lines (actual.incidence.lineOfEdge (edges.symm (Sum.inl edge))) = _
    simpa only [edges.apply_symm_apply, allLineAtomPrefixEdgeLine] using
      edgeLine (edges.symm (Sum.inl edge))
  have edgeAt (atom : RetainedSubmoleculeAtom ambient selected)
      (side : Side) (edge : RetainedSubmoleculeEdge ambient selected) :
      actual.incidence.EdgeAtAtomOnSide (atoms.symm atom) side (incidentEquiv edge).1 ↔
        ambient.incidence.EdgeAtAtomOnSide atom.1 side edge.1 := by
    rw [RawIncidence.edgeAtAtomOnSide_iff, RawIncidence.edgeAtAtomOnSide_iff]
    constructor
    · rintro ⟨port, sameAtom, sameSide, sameEdge⟩
      have decodedAtom : (ports port).atom = atom :=
        (portAtom port).trans ((congrArg atoms sameAtom).trans (atoms.apply_symm_apply atom))
      have decodedEdge : (ports port).edge = edge := by
        apply Sum.inl.inj
        exact (portEdge port).symm.trans
          ((congrArg edges sameEdge).trans (edges.apply_symm_apply (Sum.inl edge)))
      exact ⟨(ports port).1, congrArg Subtype.val decodedAtom,
        (portSide port).trans sameSide, congrArg Subtype.val decodedEdge⟩
    · rintro ⟨port, sameAtom, sameSide, sameEdge⟩
      let keptPort : RetainedSubmoleculePort ambient selected := ⟨port, by
        rw [sameAtom]
        exact atom.2⟩
      have keptAtom : keptPort.atom = atom := Subtype.ext sameAtom
      have keptEdge : keptPort.edge = edge := Subtype.ext sameEdge
      refine ⟨ports.symm keptPort, ?_, ?_, ?_⟩
      · exact (portAtomInverse keptPort).trans (congrArg atoms.symm keptAtom)
      · exact (portSideInverse keptPort).trans sameSide
      · exact (portEdgeInverse keptPort).trans
          (congrArg (fun e => edges.symm (Sum.inl e)) keptEdge)
  refine
    { ambientWellFormed := ambientWF
      targetWellFormed := actualWF
      atomEquiv := atoms.symm
      edgeEquiv := incidentEquiv
      portEquiv := ports.symm
      lineSource := fun line => lines line.1
      atomKind_map := atomKind
      edgeForm_map := edgeForm
      portEdge_map := portEdgeInverse
      portAtom_map := portAtomInverse
      portSide_map := portSideInverse
      lineOfEdge_map := incidentLine
      serialAt_map_iff := ?_ }
  intro atom bottom top
  simp only [RawIncidence.SerialAt, edgeAt]
  constructor
  · rintro ⟨atBottom, atTop, sameLine⟩
    exact ⟨atBottom, atTop, (incidentLine bottom).symm.trans
      ((congrArg lines sameLine).trans (incidentLine top))⟩
  · rintro ⟨atBottom, atTop, sameLine⟩
    refine ⟨atBottom, atTop, lines.injective ?_⟩
    exact (incidentLine bottom).trans (sameLine.trans (incidentLine top).symm)

variable {target : MoleculeData} {d : ℕ}
    (hWF : target.WellFormed) (hC : target.IsCMolecule)
    (firstLayer : target.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling target.incidence)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau)
    (hinjective : Function.Injective state.2) (query : ℝ≥0)

local notation "Regular" =>
  RawIncidence.LinePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
    (MoleculeData.WellFormed.linePathWellFormed hWF) labels presentations hepsilon state hregular
      (And.right hD) hinjective query
local notation "Word" => RegularTrajectoryOn.strictPastCollisionOrderedPairs Regular
local notation "WordRaw" => physicalCollisionWordRawIncidence Word
local notation "AtomEquiv" => definition73OriginalTargetPrefixAtomEquiv
  hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
local notation "PortEquiv" => definition73OriginalTargetPrefixPortEquiv
  hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
local notation "EdgeEquiv" => definition73OriginalTargetPrefixEdgeEquiv
  hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
local notation "LineEquiv" => definition73OriginalTargetPrefixLineEquiv
  hWF labels presentations tau hepsilon state hregular hD hinjective query
local notation "Selected" => Finset.univ.filter
  (fun atom : target.incidence.Atom => Prod.snd state atom < (query : ℝ))

/-- The genuine existing Definition 8.1 atom-incidence certificate from the
original strict-past atom set to the independently constructed prescribed
collision-word molecule. Original fullness is explicit; no band, layer
alignment, initial-link deletion or semantic-acceptance premise is used. -/
def definition73OriginalTargetPrefixSubmoleculeRealization
    (hfull : target.IsFull) (prescribedEll : ℕ) (positive : 1 ≤ prescribedEll) :
    AtomSubmoleculeRealization target
      ((Regular).strictPastCollisionWordPrescribedMoleculeData prescribedEll positive tau)
      Selected := by
  let atoms : (WordRaw).Atom ≃ RetainedSubmoleculeAtom target Selected :=
    (AtomEquiv).trans (Equiv.subtypeEquivRight (by
      intro atom
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]))
  let ports : (WordRaw).Port ≃ RetainedSubmoleculePort target Selected :=
    (PortEquiv).trans (Equiv.subtypeEquivRight (by
      intro port
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]))
  refine submoleculeOfPrefixDecoders hWF
    ((Regular).strictPastCollisionWordPrescribedMoleculeData_wellFormed
      prescribedEll positive tau) atoms ports (EdgeEquiv) (LineEquiv) ?_ ?_ ?_ ?_ ?_ ?_
  · intro port
    apply Subtype.ext
    exact definition73OriginalTargetPrefixPortEquiv_atom hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query port
  · intro port
    exact definition73OriginalTargetPrefixPortEquiv_side hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query port
  · intro port
    exact definition73OriginalTargetPrefixEdgeEquiv_portEdge hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query port
  · intro edge
    apply labels.injective
    change labels (labels.symm ((physicalCollisionWordLineEquivIdentity Word).symm
      ((WordRaw).lineOfEdge edge))) = _
    rw [labels.apply_symm_apply]
    exact (definition73OriginalTargetPrefixEdgeEquiv_physicalOwner hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query edge).symm
  · intro atom
    exact (physicalCollisionWordRawIncidence_isCMolecule Word (atoms.symm atom)).trans
      (hC atom.1).symm
  · intro edge
    exact definition73OriginalTargetPrefixEdgeEquiv_inducedEdgeForm hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query hfull edge

/-- The certificate uses the SAME actual chronological original-atom decoder. -/
theorem definition73OriginalTargetPrefixSubmoleculeRealization_atom
    (hfull : target.IsFull) (prescribedEll : ℕ) (positive : 1 ≤ prescribedEll)
    (atom : RetainedSubmoleculeAtom target Selected) :
    ((AtomEquiv) ((definition73OriginalTargetPrefixSubmoleculeRealization hWF hC firstLayer
      labels presentations tau hepsilon state hregular hD hinjective query hfull
        prescribedEll positive).atomEquiv atom)).1 = atom.1 := by
  change ((AtomEquiv) ((AtomEquiv).symm _)).1 = atom.1
  rw [(AtomEquiv).apply_symm_apply]
  rfl

/-- Every retained original edge uses the inverse of the SAME full gap
decoder, on its real-edge summand rather than a synthetic empty edge. -/
theorem definition73OriginalTargetPrefixSubmoleculeRealization_edge
    (hfull : target.IsFull) (prescribedEll : ℕ) (positive : 1 ≤ prescribedEll)
    (edge : RetainedSubmoleculeEdge target Selected) :
    ((definition73OriginalTargetPrefixSubmoleculeRealization hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query hfull prescribedEll
        positive).edgeEquiv edge).1 = (EdgeEquiv).symm (Sum.inl edge) := rfl

/-- The incident-line reader is the existing complete physical-line
equivalence; no new line naming or root renumbering is introduced. -/
theorem definition73OriginalTargetPrefixSubmoleculeRealization_line
    (hfull : target.IsFull) (prescribedEll : ℕ) (positive : 1 ≤ prescribedEll)
    (line : AtomIncidentTargetLine
      ((Regular).strictPastCollisionWordPrescribedMoleculeData prescribedEll positive tau)) :
    (definition73OriginalTargetPrefixSubmoleculeRealization hWF hC firstLayer labels
      presentations tau hepsilon state hregular hD hinjective query hfull prescribedEll
        positive).lineSource line = (LineEquiv) line.1 := rfl

end

end Boltzmann.Molecule.MoleculeData.WellFormed
