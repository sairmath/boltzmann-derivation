module

public import Boltzmann.Molecule.AllLineAtomPrefixOriginalBoundsMolecule
public import Boltzmann.Molecule.Submolecule

/-!
# Actual original-bounds all-line prefix as a certified sub-molecule

Locked source: arXiv:2408.07818v3, Definition 8.1(3), printed page
68, with the complete molecule data of Definitions 3.1--3.8, pages
25--28. The already constructed ORIGINAL-BOUNDS all-line prefix realizes
the existing atom-incidence sub-molecule relation on the selected atoms.
Every field of that relation is constructed, including both complete
well-formedness certificates and the exact retained edge/port carriers.

The edge bijection is between retained ORIGINAL edges and target edges
having an ACTUAL atomic port. A retained original port proves forward
incidence; decoding an arbitrary target port proves surjectivity.
Synthetic empty edges remain in the full target, one on each original
nonintersecting line, but never enter the atom-incident edge carrier.
No count comparison, endpoint assumption or supplied realization is used.

All original C/O kinds, local sides, line owners and seriality are exact.
Internal bonds, crossing free ends and inherited end statuses satisfy the
literal Definition 8.1 induced-form relation. The target keeps its actual
original-bounds layer and initial-link completion; the realization does
not add a shortened Footnote 6 convention, a governing atom-layer map,
prefix associated reduction, history oracle or physical indicator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- The complete atom-incident target edge carrier is exactly the named
retained original edge carrier, excluding the actual synthetic empty edges. -/
def allLineAtomPrefixAtomIncidentEdgeEquiv (data : MoleculeData)
    (hWF : data.WellFormed) (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected) :
    RetainedSubmoleculeEdge data selected ≃
      AtomIncidentTargetEdge
        (data.allLineAtomPrefixOriginalBoundsMolecule hWF selected hclosed) := by
  let embed : RetainedSubmoleculeEdge data selected →
      AtomIncidentTargetEdge
        (data.allLineAtomPrefixOriginalBoundsMolecule hWF selected hclosed) :=
    fun edge ↦ ⟨data.allLineAtomPrefixEdgeEquivIdentity selected (.inl edge), by
      obtain ⟨port, atEdge, retained⟩ := edge.2
      let source : RetainedSubmoleculePort data selected := ⟨port, retained⟩
      have sourceEdge : source.edge = edge := Subtype.ext atEdge
      refine ⟨data.allLineAtomPrefixPortEquivIdentity selected source, ?_⟩
      change (data.allLineAtomPrefixRawIncidence selected).portEdge
        (data.allLineAtomPrefixPortEquivIdentity selected source) =
          data.allLineAtomPrefixEdgeEquivIdentity selected (.inl edge)
      rw [data.allLineAtomPrefixRawIncidence_portEdge_naming, sourceEdge]⟩
  refine Equiv.ofBijective embed ⟨?_, ?_⟩
  · intro first second equal
    have named : data.allLineAtomPrefixEdgeEquivIdentity selected (.inl first) =
        data.allLineAtomPrefixEdgeEquivIdentity selected (.inl second) :=
      congrArg Subtype.val equal
    exact Sum.inl.inj ((data.allLineAtomPrefixEdgeEquivIdentity selected).injective named)
  · rintro ⟨targetEdge, port, atEdge⟩
    obtain ⟨source, rfl⟩ :=
      (data.allLineAtomPrefixPortEquivIdentity selected).surjective port
    refine ⟨source.edge, ?_⟩
    apply Subtype.ext
    exact (data.allLineAtomPrefixRawIncidence_portEdge_naming selected source).symm.trans atEdge

/-- The edge equivalence uses the original retained-edge sum injection,
not a separately selected edge or an arbitrary finite-carrier permutation. -/
@[simp] theorem allLineAtomPrefixAtomIncidentEdgeEquiv_apply
    (data : MoleculeData) (hWF : data.WellFormed) (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (edge : RetainedSubmoleculeEdge data selected) :
    (data.allLineAtomPrefixAtomIncidentEdgeEquiv hWF selected hclosed edge).1 =
      data.allLineAtomPrefixEdgeEquivIdentity selected (.inl edge) := rfl

/-- The complete actual original-bounds molecule realizes every clause of
the existing Definition 8.1 atom-incidence certificate. Its line-source map
is the literal original line identity, including no invented fragment map. -/
def allLineAtomPrefixOriginalBoundsSubmoleculeRealization
    (data : MoleculeData) (hWF : data.WellFormed) (selected : AtomSubmolecule data)
    (hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected) :
    AtomSubmoleculeRealization data
      (data.allLineAtomPrefixOriginalBoundsMolecule hWF selected hclosed) selected where
  ambientWellFormed := hWF
  targetWellFormed := data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed hWF selected hclosed
  atomEquiv := data.allLineAtomPrefixAtomEquivIdentity selected
  edgeEquiv := data.allLineAtomPrefixAtomIncidentEdgeEquiv hWF selected hclosed
  portEquiv := data.allLineAtomPrefixPortEquivIdentity selected
  lineSource line := line.1
  atomKind_map := data.allLineAtomPrefixRawIncidence_atomKind_naming selected
  edgeForm_map := by
    intro edge
    change AtomSubmoleculeInducedEdgeForm data selected edge.1
      ((data.allLineAtomPrefixRawIncidence selected).edgeForm
        (data.allLineAtomPrefixEdgeEquivIdentity selected (.inl edge)))
    rw [data.allLineAtomPrefixRawIncidence_edgeForm_naming]
    exact data.allLineAtomPrefixEdgeForm_retained selected edge
  portEdge_map := data.allLineAtomPrefixRawIncidence_portEdge_naming selected
  portAtom_map := data.allLineAtomPrefixRawIncidence_portAtom_naming selected
  portSide_map := data.allLineAtomPrefixRawIncidence_portSide_naming selected
  lineOfEdge_map := by
    intro edge
    exact data.allLineAtomPrefixRawIncidence_lineOfEdge_naming selected (.inl edge)
  serialAt_map_iff := data.allLineAtomPrefixRawIncidence_serialAt_iff selected

end

end Boltzmann.Molecule.MoleculeData
