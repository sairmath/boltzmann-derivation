module

public import Boltzmann.Molecule.Submolecule
public import Boltzmann.Molecule.Connections

/-!
# Literal raw prefixes retaining every original particle line

Locked source: arXiv:2408.07818v3, Definitions 3.1--3.6, Definition
3.17 with Footnote 6, and Definition 8.1(3), printed pages 25--27,
30 and 67--68. The retained atom and port carriers are literal original
subtypes. The edge carrier is the sum of every original edge meeting a
selected atom and ONE synthetic empty edge for each original line meeting
no selected atom. Every original line identity is retained unchanged.

The retained-edge form is determined by the already proved UNIQUE induced
form: an internal bond stays a bond, a crossing bond becomes a free end,
and an inherited non-bond keeps its original form and free/fixed status.
Synthetic edges are empty, hence free by the original convention. The
actual finite carriers are explicitly encoded in the raw Identity types;
port, side, owner, incidence and seriality readers commute exactly.

This RAW construction is defined even without descendant closure. For a
descendant-closed selection, the preceding original-traversal prefix result
provides the source path needed for the subsequent well-formedness proof.
No path or realization is supplied here, and no such target certificate is
claimed merely from these carrier maps. For arbitrary selections, one
original line can have several disconnected retained pieces.

Only the original raw link identity count is retained; no initial-link
endpoint, target layer bound, lifespan or shortened terminal band is
assigned. In particular Footnote 6 is not implemented by clamping original
layers. No completed-before/history-oracle identification, prescribed
trajectory, complete MoleculeData well-formedness or Proposition 7.5 is
asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Classical

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- Every retained original edge, plus one empty edge on each original
line having no selected atom. No original particle line is removed. -/
abbrev AllLineAtomPrefixEdge (data : MoleculeData) (selected : AtomSubmolecule data) :=
  RetainedSubmoleculeEdge data selected ⊕
    {line : data.incidence.Line // ¬ data.incidence.LineIntersectsAtomSet selected line}

/-- Original owners are preserved on retained edges; each synthetic empty
edge has precisely the original line identity that indexes it. -/
def allLineAtomPrefixEdgeLine (data : MoleculeData) (selected : AtomSubmolecule data) :
    data.AllLineAtomPrefixEdge selected → data.incidence.Line
  | .inl edge => data.incidence.lineOfEdge edge.1
  | .inr line => line.1

/-- The unique source-determined induced form on retained edges, and the
literal empty-end form on each synthetic edge. -/
def allLineAtomPrefixEdgeForm (data : MoleculeData) (selected : AtomSubmolecule data) :
    data.AllLineAtomPrefixEdge selected → EdgeForm
  | .inl edge => Classical.choose
      (atomSubmoleculeInducedEdgeForm_existsUnique selected edge.1 edge.2)
  | .inr _ => .emptyEnd

/-- The retained form satisfies the original three-branch relation, so
crossing bonds and inherited free/fixed statuses are not chosen arbitrarily. -/
theorem allLineAtomPrefixEdgeForm_retained (data : MoleculeData)
    (selected : AtomSubmolecule data) (edge : RetainedSubmoleculeEdge data selected) :
    AtomSubmoleculeInducedEdgeForm data selected edge.1
      (data.allLineAtomPrefixEdgeForm selected (.inl edge)) :=
  (Classical.choose_spec
    (atomSubmoleculeInducedEdgeForm_existsUnique selected edge.1 edge.2)).1

/-- Exact finite naming of the retained original atoms. -/
def allLineAtomPrefixAtomEquivIdentity (data : MoleculeData)
    (selected : AtomSubmolecule data) :
    RetainedSubmoleculeAtom data selected ≃
      Identity .atom (Fintype.card (RetainedSubmoleculeAtom data selected)) :=
  (Fintype.equivFin _).trans Identity.equivFin.symm

/-- Exact finite naming of all original ports based at retained atoms. -/
def allLineAtomPrefixPortEquivIdentity (data : MoleculeData)
    (selected : AtomSubmolecule data) :
    RetainedSubmoleculePort data selected ≃
      Identity .port (Fintype.card (RetainedSubmoleculePort data selected)) :=
  (Fintype.equivFin _).trans Identity.equivFin.symm

/-- Exact finite naming of the complete retained/synthetic edge sum. -/
def allLineAtomPrefixEdgeEquivIdentity (data : MoleculeData)
    (selected : AtomSubmolecule data) :
    data.AllLineAtomPrefixEdge selected ≃
      Identity .edge (Fintype.card (data.AllLineAtomPrefixEdge selected)) :=
  (Fintype.equivFin _).trans Identity.equivFin.symm

/-- Actual raw incidence of the all-line prefix. The original line and
link carriers remain literal Identity types with their original counts;
retaining a link count does not assert any endpoint or layer rule. -/
def allLineAtomPrefixRawIncidence (data : MoleculeData)
    (selected : AtomSubmolecule data) : RawIncidence where
  atomCount := Fintype.card (RetainedSubmoleculeAtom data selected)
  edgeCount := Fintype.card (data.AllLineAtomPrefixEdge selected)
  portCount := Fintype.card (RetainedSubmoleculePort data selected)
  lineCount := data.incidence.lineCount
  linkCount := data.incidence.linkCount
  atomKind atom := data.incidence.atomKind
    ((data.allLineAtomPrefixAtomEquivIdentity selected).symm atom).1
  edgeForm edge := data.allLineAtomPrefixEdgeForm selected
    ((data.allLineAtomPrefixEdgeEquivIdentity selected).symm edge)
  portEdge port := data.allLineAtomPrefixEdgeEquivIdentity selected
    (.inl ((data.allLineAtomPrefixPortEquivIdentity selected).symm port).edge)
  portAtom port := data.allLineAtomPrefixAtomEquivIdentity selected
    ((data.allLineAtomPrefixPortEquivIdentity selected).symm port).atom
  portSide port := data.incidence.portSide
    ((data.allLineAtomPrefixPortEquivIdentity selected).symm port).1
  lineOfEdge edge := data.allLineAtomPrefixEdgeLine selected
    ((data.allLineAtomPrefixEdgeEquivIdentity selected).symm edge)

/-- Encoded retained atoms keep their actual original C/O kind. -/
@[simp] theorem allLineAtomPrefixRawIncidence_atomKind_naming (data : MoleculeData)
    (selected : AtomSubmolecule data) (atom : RetainedSubmoleculeAtom data selected) :
    (data.allLineAtomPrefixRawIncidence selected).atomKind
      (data.allLineAtomPrefixAtomEquivIdentity selected atom) =
        data.incidence.atomKind atom.1 := by
  simp only [allLineAtomPrefixRawIncidence, Equiv.symm_apply_apply]

/-- Encoded edges have exactly the derived retained form or synthetic
empty form, with no target realization premise. -/
@[simp] theorem allLineAtomPrefixRawIncidence_edgeForm_naming (data : MoleculeData)
    (selected : AtomSubmolecule data) (edge : data.AllLineAtomPrefixEdge selected) :
    (data.allLineAtomPrefixRawIncidence selected).edgeForm
      (data.allLineAtomPrefixEdgeEquivIdentity selected edge) =
        data.allLineAtomPrefixEdgeForm selected edge := by
  simp only [allLineAtomPrefixRawIncidence, Equiv.symm_apply_apply]

/-- Every encoded port is attached to its literal retained original edge,
never to a synthetic empty edge. -/
@[simp] theorem allLineAtomPrefixRawIncidence_portEdge_naming (data : MoleculeData)
    (selected : AtomSubmolecule data) (port : RetainedSubmoleculePort data selected) :
    (data.allLineAtomPrefixRawIncidence selected).portEdge
      (data.allLineAtomPrefixPortEquivIdentity selected port) =
        data.allLineAtomPrefixEdgeEquivIdentity selected (.inl port.edge) := by
  simp only [allLineAtomPrefixRawIncidence, Equiv.symm_apply_apply]

/-- The actual port-to-atom incidence commutes with finite naming. -/
@[simp] theorem allLineAtomPrefixRawIncidence_portAtom_naming (data : MoleculeData)
    (selected : AtomSubmolecule data) (port : RetainedSubmoleculePort data selected) :
    (data.allLineAtomPrefixRawIncidence selected).portAtom
      (data.allLineAtomPrefixPortEquivIdentity selected port) =
        data.allLineAtomPrefixAtomEquivIdentity selected port.atom := by
  simp only [allLineAtomPrefixRawIncidence, Equiv.symm_apply_apply]

/-- Every retained port keeps its original local top/bottom side. -/
@[simp] theorem allLineAtomPrefixRawIncidence_portSide_naming (data : MoleculeData)
    (selected : AtomSubmolecule data) (port : RetainedSubmoleculePort data selected) :
    (data.allLineAtomPrefixRawIncidence selected).portSide
      (data.allLineAtomPrefixPortEquivIdentity selected port) =
        data.incidence.portSide port.1 := by
  simp only [allLineAtomPrefixRawIncidence, Equiv.symm_apply_apply]

/-- Every edge retains its actual original line identity, including the
synthetic edge of a line with no selected atom. -/
@[simp] theorem allLineAtomPrefixRawIncidence_lineOfEdge_naming (data : MoleculeData)
    (selected : AtomSubmolecule data) (edge : data.AllLineAtomPrefixEdge selected) :
    (data.allLineAtomPrefixRawIncidence selected).lineOfEdge
      (data.allLineAtomPrefixEdgeEquivIdentity selected edge) =
        data.allLineAtomPrefixEdgeLine selected edge := by
  simp only [allLineAtomPrefixRawIncidence, Equiv.symm_apply_apply]

/-- Incidence at each retained atom is both preserved and reflected on
the original retained edge identities and original local side. -/
theorem allLineAtomPrefixRawIncidence_edgeAtAtomOnSide_iff (data : MoleculeData)
    (selected : AtomSubmolecule data) (atom : RetainedSubmoleculeAtom data selected)
    (side : Side) (edge : RetainedSubmoleculeEdge data selected) :
    (data.allLineAtomPrefixRawIncidence selected).EdgeAtAtomOnSide
        (data.allLineAtomPrefixAtomEquivIdentity selected atom) side
        (data.allLineAtomPrefixEdgeEquivIdentity selected (.inl edge)) ↔
      data.incidence.EdgeAtAtomOnSide atom.1 side edge.1 := by
  rw [RawIncidence.edgeAtAtomOnSide_iff, RawIncidence.edgeAtAtomOnSide_iff]
  constructor
  · rintro ⟨targetPort, atAtom, atSide, atEdge⟩
    obtain ⟨port, rfl⟩ := (data.allLineAtomPrefixPortEquivIdentity selected).surjective targetPort
    rw [allLineAtomPrefixRawIncidence_portAtom_naming] at atAtom
    rw [allLineAtomPrefixRawIncidence_portSide_naming] at atSide
    rw [allLineAtomPrefixRawIncidence_portEdge_naming] at atEdge
    have atomEq := (data.allLineAtomPrefixAtomEquivIdentity selected).injective atAtom
    have edgeEq := Sum.inl.inj
      ((data.allLineAtomPrefixEdgeEquivIdentity selected).injective atEdge)
    exact ⟨port.1, congrArg Subtype.val atomEq, atSide, congrArg Subtype.val edgeEq⟩
  · rintro ⟨port, atAtom, atSide, atEdge⟩
    have retained : data.incidence.portAtom port ∈ selected := by
      rw [atAtom]
      exact atom.2
    let source : RetainedSubmoleculePort data selected := ⟨port, retained⟩
    have atomEq : source.atom = atom := Subtype.ext atAtom
    have edgeEq : source.edge = edge := Subtype.ext atEdge
    refine ⟨data.allLineAtomPrefixPortEquivIdentity selected source, ?_, ?_, ?_⟩
    · rw [allLineAtomPrefixRawIncidence_portAtom_naming, atomEq]
    · exact (data.allLineAtomPrefixRawIncidence_portSide_naming selected source).trans atSide
    · rw [allLineAtomPrefixRawIncidence_portEdge_naming, edgeEq]

/-- Local seriality is exact: neither sides nor original particle-line
ownership are changed at a retained atom. -/
theorem allLineAtomPrefixRawIncidence_serialAt_iff (data : MoleculeData)
    (selected : AtomSubmolecule data) (atom : RetainedSubmoleculeAtom data selected)
    (bottom top : RetainedSubmoleculeEdge data selected) :
    (data.allLineAtomPrefixRawIncidence selected).SerialAt
        (data.allLineAtomPrefixAtomEquivIdentity selected atom)
        (data.allLineAtomPrefixEdgeEquivIdentity selected (.inl bottom))
        (data.allLineAtomPrefixEdgeEquivIdentity selected (.inl top)) ↔
      data.incidence.SerialAt atom.1 bottom.1 top.1 := by
  simp only [RawIncidence.SerialAt, allLineAtomPrefixRawIncidence_edgeAtAtomOnSide_iff,
    allLineAtomPrefixRawIncidence_lineOfEdge_naming, allLineAtomPrefixEdgeLine]
  rfl

/-- The complete target edge fiber of every nonintersecting original line
is EXACTLY its single synthetic empty edge, even if the source line was
nonempty before restricting atoms. -/
theorem allLineAtomPrefixRawIncidence_nonintersectingLine_fiber (data : MoleculeData)
    (selected : AtomSubmolecule data) (line : data.incidence.Line)
    (noAtoms : ¬ data.incidence.LineIntersectsAtomSet selected line)
    (targetEdge : (data.allLineAtomPrefixRawIncidence selected).Edge) :
    (data.allLineAtomPrefixRawIncidence selected).lineOfEdge targetEdge = line ↔
      targetEdge = data.allLineAtomPrefixEdgeEquivIdentity selected (.inr ⟨line, noAtoms⟩) := by
  obtain ⟨edge, rfl⟩ := (data.allLineAtomPrefixEdgeEquivIdentity selected).surjective targetEdge
  rw [allLineAtomPrefixRawIncidence_lineOfEdge_naming]
  cases edge with
  | inl retained =>
      constructor
      · intro owner
        obtain ⟨port, portEdge, selectedAtom⟩ := retained.2
        apply False.elim
        apply noAtoms
        refine ⟨data.incidence.portAtom port, selectedAtom, port, rfl, ?_⟩
        exact (congrArg data.incidence.lineOfEdge portEdge).trans owner
      · intro equal
        cases (data.allLineAtomPrefixEdgeEquivIdentity selected).injective equal
  | inr empty =>
      constructor
      · intro owner
        apply congrArg (data.allLineAtomPrefixEdgeEquivIdentity selected)
        exact congrArg Sum.inr (Subtype.ext owner)
      · intro equal
        have sourceEq := Sum.inr.inj
          ((data.allLineAtomPrefixEdgeEquivIdentity selected).injective equal)
        exact congrArg Subtype.val sourceEq

end

end Boltzmann.Molecule.MoleculeData
