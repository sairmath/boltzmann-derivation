module

public import Boltzmann.Molecule.LayerCutCSkeletonAnchors
public import Boltzmann.Combinatorics.FiniteMultigraphIso

/-!
# Complete actual temporal-cut C-skeleton bond equivalence

Injectivity uses the exact named canonical first edge. Conversely, each
actual cut bond has two actual C-anchors: their first and last edges are
decoded through the complete retained-edge carrier, and the exact
layer-restricted ov relation constructs an original anchored bond. The
canonical first-edge uniqueness theorem proves it maps back to the given
actual bond. Both ordered boundary names and both endpoint slots survive.

Source: Definitions 3.1, 3.5--3.13 and 3.18, printed pages 25--31, and
the merge around (5.88), pages 57--58, of locked arXiv:2408.07818v3.
No orientation bridge, forest, recollision bound or F qualification is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Boltzmann.Combinatorics

noncomputable section

/-- No two original skeleton bonds have the same actual cut image: the
literal canonical first boundary already determines their full identity. -/
theorem layerCutCSkeletonBondToCut_injective (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    Function.Injective (data.layerCutCSkeletonBondToCut h layer) := by
  intro first second equal
  apply data.layerCSkeletonBond_eq_of_firstEdge_eq h layer first second
  have edges := congrArg (fun bond =>
    ((data.layerCutMoleculeData h layer).incidence.orientedCSkeletonEdge
      (data.layerCutMoleculeData_wellFormed h layer).linePathWellFormed
      bond.1.1).firstEdge) equal
  rw [data.layerCutCSkeletonBondToCut_firstEdge,
    data.layerCutCSkeletonBondToCut_firstEdge] at edges
  have retained := Sum.inl.inj ((data.layerCutEdgeEquivIdentity layer).injective edges)
  have raw := congrArg Subtype.val retained
  simpa only [data.layerCSkeletonBondFirstRetained_val] using raw

/-- Every actual cut skeleton bond is reconstructed from its genuine
decoded C-anchors and the exact original layer-restricted ov relation. -/
theorem layerCutCSkeletonBondToCut_surjective (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    Function.Surjective (data.layerCutCSkeletonBondToCut h layer) := by
  intro bond
  let cut := data.layerCutMoleculeData h layer
  let hc := data.layerCutMoleculeData_wellFormed h layer
  let sole := data.layerCutSoleLayer layer
  have firstIncident := (cut.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
    (cut.layerCSkeletonBondLowerCAtom_mem hc sole bond)
  have lastIncident := (cut.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
    (cut.layerCSkeletonBondUpperCAtom_mem hc sole bond)
  obtain ⟨first, firstName⟩ :=
    data.layerCutRawIncidence_exists_retained_of_edgeAtAtomOnSide
      h layer (data.layerCutInitialLinkCount layer)
      (cut.layerCSkeletonBondLowerEndpoint hc sole bond).1.1 .top
      (cut.incidence.orientedCSkeletonEdge hc.linePathWellFormed bond.1.1).firstEdge
      firstIncident
  obtain ⟨last, lastName⟩ :=
    data.layerCutRawIncidence_exists_retained_of_edgeAtAtomOnSide
      h layer (data.layerCutInitialLinkCount layer)
      (cut.layerCSkeletonBondUpperEndpoint hc sole bond).1.1 .bottom
      (cut.incidence.orientedCSkeletonEdge hc.linePathWellFormed bond.1.1).lastEdge
      lastIncident
  let lower := (data.layerCutLayerCAtomEquiv h layer).symm
    (cut.layerCSkeletonBondLowerEndpoint hc sole bond)
  let upper := (data.layerCutLayerCAtomEquiv h layer).symm
    (cut.layerCSkeletonBondUpperEndpoint hc sole bond)
  have firstAt : data.incidence.EdgeAtAtomOnSide lower.1.1 .top first.1 := by
    apply (data.layerCutCAtom_edgeAtAtomOnSide_iff h layer lower .top first).mp
    dsimp only [lower]
    rw [Equiv.apply_symm_apply, firstName]
    exact firstIncident
  have lastAt : data.incidence.EdgeAtAtomOnSide upper.1.1 .bottom last.1 := by
    apply (data.layerCutCAtom_edgeAtAtomOnSide_iff h layer upper .bottom last).mp
    dsimp only [upper]
    rw [Equiv.apply_symm_apply, lastName]
    exact lastIncident
  have same : data.SameLayerOvSegment layer first.1 last.1 := by
    apply (data.layerCutMoleculeData_sameLayerOvSegment_naming_iff
      h layer first last).mp
    rw [firstName, lastName]
    exact bond.2.2
  let original := data.layerCSkeletonBondOfCAnchors h layer lower upper
    first.1 last.1 firstAt lastAt same
  refine ⟨original, ?_⟩
  apply cut.layerCSkeletonBond_eq_of_firstEdge_eq hc sole
  rw [data.layerCutCSkeletonBondToCut_firstEdge, ← firstName]
  apply congrArg (data.layerCutEdgeEquivIdentity layer)
  apply congrArg Sum.inl
  apply Subtype.ext
  rw [data.layerCSkeletonBondFirstRetained_val]
  exact data.layerCSkeletonBondOfCAnchors_firstEdge h layer lower upper
    first.1 last.1 firstAt lastAt same

/-- The complete layer C-skeleton bond carriers are equivalent, including
all segment identities and possible coincident endpoint slots. -/
def layerCutCSkeletonBondEquiv (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    data.LayerCSkeletonBond h layer ≃
      (data.layerCutMoleculeData h layer).LayerCSkeletonBond
        (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer) :=
  Equiv.ofBijective (data.layerCutCSkeletonBondToCut h layer)
    ⟨data.layerCutCSkeletonBondToCut_injective h layer,
      data.layerCutCSkeletonBondToCut_surjective h layer⟩

/-- The full bond equivalence preserves the actual canonical first boundary name. -/
@[simp] theorem layerCutCSkeletonBondEquiv_firstEdge (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (bond : data.LayerCSkeletonBond h layer) :
    ((data.layerCutMoleculeData h layer).incidence.orientedCSkeletonEdge
      (data.layerCutMoleculeData_wellFormed h layer).linePathWellFormed
      (data.layerCutCSkeletonBondEquiv h layer bond).1.1).firstEdge =
      data.layerCutEdgeEquivIdentity layer
        (Sum.inl (data.layerCSkeletonBondFirstRetained h layer bond)) :=
  data.layerCutCSkeletonBondToCut_firstEdge h layer bond

/-- The full bond equivalence preserves the actual canonical last boundary name. -/
@[simp] theorem layerCutCSkeletonBondEquiv_lastEdge (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (bond : data.LayerCSkeletonBond h layer) :
    ((data.layerCutMoleculeData h layer).incidence.orientedCSkeletonEdge
      (data.layerCutMoleculeData_wellFormed h layer).linePathWellFormed
      (data.layerCutCSkeletonBondEquiv h layer bond).1.1).lastEdge =
      data.layerCutEdgeEquivIdentity layer
        (Sum.inl (data.layerCSkeletonBondLastRetained h layer bond)) :=
  data.layerCutCSkeletonBondToCut_lastEdge h layer bond

/-- The lower endpoint of every actual corresponding bond commutes with
the complete actual C-atom equivalence. -/
@[simp] theorem layerCutCSkeletonBondEquiv_lowerEndpoint (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (bond : data.LayerCSkeletonBond h layer) :
    (data.layerCutMoleculeData h layer).layerCSkeletonBondLowerEndpoint
        (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer)
        (data.layerCutCSkeletonBondEquiv h layer bond) =
      data.layerCutLayerCAtomEquiv h layer
        (data.layerCSkeletonBondLowerEndpoint h layer bond) :=
  data.layerCutCSkeletonBondToCut_lowerEndpoint h layer bond

/-- The upper endpoint slot commutes independently, without identifying
the two endpoint atoms or the order of a graph's unordered pair. -/
@[simp] theorem layerCutCSkeletonBondEquiv_upperEndpoint (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (bond : data.LayerCSkeletonBond h layer) :
    (data.layerCutMoleculeData h layer).layerCSkeletonBondUpperEndpoint
        (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer)
        (data.layerCutCSkeletonBondEquiv h layer bond) =
      data.layerCutLayerCAtomEquiv h layer
        (data.layerCSkeletonBondUpperEndpoint h layer bond) :=
  data.layerCutCSkeletonBondToCut_upperEndpoint h layer bond

/-- The full layer C-skeleton multigraph is preserved, with complete
actual vertex and edge carriers and their unordered endpoint square. -/
def layerCutCSkeletonMultigraphIso (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    FiniteUndirectedMultigraphIso (data.layerCSkeletonMultigraph h layer)
      ((data.layerCutMoleculeData h layer).layerCSkeletonMultigraph
        (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer)) where
  vertexEquiv := data.layerCutLayerCAtomEquiv h layer
  edgeEquiv := data.layerCutCSkeletonBondEquiv h layer
  endpoints_map bond := by
    change Sym2.mk _ _ = Sym2.map _ (Sym2.mk _ _)
    rw [data.layerCutCSkeletonBondEquiv_lowerEndpoint,
      data.layerCutCSkeletonBondEquiv_upperEndpoint]
    rfl

end

end Boltzmann.Molecule.MoleculeData
