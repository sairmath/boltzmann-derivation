module

public import Boltzmann.HardSphere.AlexanderPrescribedPrefixOrder
public import Mathlib.Data.Fintype.EquivFin

/-!
# Actual finite incidence carriers for an all-particle incoming prefix

Retained atoms and ports are literal ambient identities. Every ambient
edge meeting a retained atom survives, with exactly the induced edge form
of Definition 8.1(3). In addition, each ambient particle line meeting NO
retained atom receives its own zero-port empty edge. These two edge carriers
are disjoint by construction; neither parallel bonds nor isolated particles
are collapsed. Finite namings transport these carriers to `RawIncidence`.

This explicitly chooses the ALL-ambient-particle completion appropriate to
a full-particle history. It is not a claim that an arbitrary atom submolecule
alone determines its empty-line allocation. For an arbitrary subset, the
constructed line fibers need not be paths; the parsed descendant-closed
case is handled separately. Layer data, initial-link endpoints, a full
well-formed molecule and a physical topological reduction are not supplied
or assumed here. The raw link identity count is preserved without asserting
an endpoint law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

/-- An ambient physical line with no retained atom, whether or not it was
already atom-free in the full ambient molecule. -/
abbrev VacantLine (data : MoleculeData) (completed : AtomSubmolecule data) :=
  {line : data.incidence.Line //
    ∀ atom, data.incidence.AtomOnLine atom line → atom ∉ completed}

/-- Actual retained incident edges, plus one distinct empty edge for every
vacant particle line. No identity is obtained from a cardinality equality. -/
abbrev Edge (data : MoleculeData) (completed : AtomSubmolecule data) :=
  RetainedSubmoleculeEdge data completed ⊕ VacantLine data completed

/-- Finite naming of the literal retained atom carrier. -/
def atomNaming (data : MoleculeData) (completed : AtomSubmolecule data) :
    RetainedSubmoleculeAtom data completed ≃ AtomId completed.card :=
  completed.equivFin.trans Identity.equivFin.symm

/-- Finite naming of the disjoint actual edge carrier. -/
def edgeNaming (data : MoleculeData) (completed : AtomSubmolecule data) :
    Edge data completed ≃ EdgeId (Fintype.card (Edge data completed)) :=
  (Fintype.equivFin _).trans Identity.equivFin.symm

/-- Finite naming of exactly the ports based at retained atoms. -/
def portNaming (data : MoleculeData) (completed : AtomSubmolecule data) :
    RetainedSubmoleculePort data completed ≃
      PortId (Fintype.card (RetainedSubmoleculePort data completed)) :=
  (Fintype.equivFin _).trans Identity.equivFin.symm

/-- Select the unique already proved induced form of a retained edge. -/
def retainedEdgeForm {data : MoleculeData} {completed : AtomSubmolecule data}
    (edge : RetainedSubmoleculeEdge data completed) : EdgeForm :=
  (atomSubmoleculeInducedEdgeForm_existsUnique completed edge.1 edge.2).choose

/-- The selected form is literally the existing induced-edge relation. -/
theorem retainedEdgeForm_spec {data : MoleculeData} {completed : AtomSubmolecule data}
    (edge : RetainedSubmoleculeEdge data completed) :
    AtomSubmoleculeInducedEdgeForm data completed edge.1 (retainedEdgeForm edge) :=
  (atomSubmoleculeInducedEdgeForm_existsUnique completed edge.1 edge.2).choose_spec.1

/-- Construct the all-particle raw prefix incidence on the exact carriers.
All ambient particle-line identities are retained, including vacant ones. -/
abbrev incidence (data : MoleculeData) (completed : AtomSubmolecule data) : RawIncidence where
  atomCount := completed.card
  edgeCount := Fintype.card (Edge data completed)
  portCount := Fintype.card (RetainedSubmoleculePort data completed)
  lineCount := data.incidence.lineCount
  linkCount := data.incidence.linkCount
  atomKind atom := data.incidence.atomKind ((atomNaming data completed).symm atom).1
  edgeForm edge := match (edgeNaming data completed).symm edge with
    | .inl retained => retainedEdgeForm retained
    | .inr _ => .emptyEnd
  portEdge port := edgeNaming data completed
    (.inl ((portNaming data completed).symm port).edge)
  portAtom port := atomNaming data completed ((portNaming data completed).symm port).atom
  portSide port := data.incidence.portSide ((portNaming data completed).symm port).1
  lineOfEdge edge := match (edgeNaming data completed).symm edge with
    | .inl retained => data.incidence.lineOfEdge retained.1
    | .inr vacant => vacant.1

variable {data : MoleculeData} {completed : AtomSubmolecule data}

/-- Atom kind is transported on the literal retained atom. -/
@[simp] theorem atomKind_naming (atom : RetainedSubmoleculeAtom data completed) :
    (incidence data completed).atomKind (atomNaming data completed atom) =
      data.incidence.atomKind atom.1 := by
  simp

/-- The actual source incidence relation determines every retained form. -/
theorem edgeForm_retained (edge : RetainedSubmoleculeEdge data completed) :
    AtomSubmoleculeInducedEdgeForm data completed edge.1
      ((incidence data completed).edgeForm (edgeNaming data completed (.inl edge))) := by
  simpa only [incidence, Equiv.symm_apply_apply] using retainedEdgeForm_spec edge

/-- A vacant particle has its own empty edge, regardless of its later atoms. -/
@[simp] theorem edgeForm_vacant (line : VacantLine data completed) :
    (incidence data completed).edgeForm (edgeNaming data completed (.inr line)) = .emptyEnd := by
  simp

/-- Each retained port stays on its literal incident source edge. -/
@[simp] theorem portEdge_naming (port : RetainedSubmoleculePort data completed) :
    (incidence data completed).portEdge (portNaming data completed port) =
      edgeNaming data completed (.inl port.edge) := by
  simp [incidence]

/-- Each retained port stays based at its literal retained source atom. -/
@[simp] theorem portAtom_naming (port : RetainedSubmoleculePort data completed) :
    (incidence data completed).portAtom (portNaming data completed port) =
      atomNaming data completed port.atom := by
  simp [incidence]

/-- The local temporal side is not changed by the finite naming. -/
@[simp] theorem portSide_naming (port : RetainedSubmoleculePort data completed) :
    (incidence data completed).portSide (portNaming data completed port) =
      data.incidence.portSide port.1 := by
  simp

/-- A retained edge keeps its actual ambient particle-line owner. -/
@[simp] theorem lineOfEdge_retained (edge : RetainedSubmoleculeEdge data completed) :
    (incidence data completed).lineOfEdge (edgeNaming data completed (.inl edge)) =
      data.incidence.lineOfEdge edge.1 := by
  simp [incidence]

/-- The empty edge represents the same literal vacant particle line. -/
@[simp] theorem lineOfEdge_vacant (line : VacantLine data completed) :
    (incidence data completed).lineOfEdge (edgeNaming data completed (.inr line)) = line.1 := by
  simp [incidence]

/-- Synthetic empty edges have no atomic incidences, by disjointness of
the two literal edge carriers, not by a count assertion. -/
theorem portEdge_ne_vacant (port : (incidence data completed).Port)
    (line : VacantLine data completed) :
    (incidence data completed).portEdge port ≠ edgeNaming data completed (.inr line) := by
  intro same
  have equal := (edgeNaming data completed).injective same
  cases equal

end Boltzmann.Molecule.AlexanderPrescribedPrefix
