module

public import Boltzmann.HardSphere.Section5RetainedComplementRoots
public import Boltzmann.HardSphere.Section5ComplementBaseRestriction
public import Boltzmann.HardSphere.Section5RetainedForestRealization

/-!
# Actual selection forest on the constructed complementary C-base

The retained molecule's own regular forest is extended using the actual
literal summand restriction. The supplied complementary C-molecule changes
neither selected edge pairs nor the external roots. This constructs the
ORIGINAL global selection-range witness needed for equation (5.25).
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (right : Definition57OneLayerMolecule ell)
  (rightLabels : right.molecule.labels.labelSet = Finset.Icc 1 N \ (retainedPhysicalBase split).labels.labelSet)
  (rightC : right.molecule.data.IsCMolecule)
  (rightNoLinks : right.molecule.data.incidence.linkCount = 0)
  (rightBounds : ∀ component, physicalComponentBound right.molecule
    parameters.Lambda parameters.Gamma component)

local notation "newBase" => definition510Equation525PhysicalUnderlyingBase
  (retainedComplementCBase split right rightLabels rightC rightNoLinks rightBounds)
private abbrev retainedComplementLeftRegion := MoleculeData.disjointUnionDataLeftComponents
  (retainedPhysicalBase split).data right.molecule.data
  (definition57OneLayerDisjointUnion_bounds_eq (retainedCBaseOneLayer split) right)

local notation "leftRegion" => retainedComplementLeftRegion split right

/-- The original retained physical C-base is an actual restriction of the new base. -/
def retainedComplementBaseRestriction :
    ComponentRestrictionRealization (newBase).1.data (retainedPhysicalBase split).data leftRegion :=
  disjointUnionLeftPhysicalRestriction (retainedPhysicalBase split) right.molecule
    (definition57OneLayerDisjointUnion_bounds_eq (retainedCBaseOneLayer split) right)
    (retainedComplement_labels_disjoint split right rightLabels)

/-- The new base's canonical physical labels read the unchanged retained labels. -/
theorem retainedComplementBaseRestriction_labels
    (line : ComponentRestrictionLine (newBase).1.data (newBase).1.wellFormed.lineEndWellFormed leftRegion) :
    (retainedPhysicalBase split).labels
        ((retainedComplementBaseRestriction split right rightLabels rightC rightNoLinks rightBounds).lineEquiv line) =
      definition510BaseLineLabeling newBase line.1 :=
  disjointUnionLeftPhysicalRestriction_labels (retainedPhysicalBase split) right.molecule
    (definition57OneLayerDisjointUnion_bounds_eq (retainedCBaseOneLayer split) right)
    (retainedComplement_labels_disjoint split right rightLabels) line

/-- The actual physical pair embedding into the newly constructed C-base. -/
def retainedComplementOverlapEmbedding :
    Definition510LabeledPossibleOverlap (retainedPhysicalBase split) ↪ Definition510PossibleOverlap newBase :=
  definition510RestrictionOverlapEmbedding
    (base := newBase) (target := retainedPhysicalBase split) (selected := leftRegion)
    (retainedComplementBaseRestriction split right rightLabels rightC rightNoLinks rightBounds)
    (retainedComplementBaseRestriction_labels split right rightLabels rightC rightNoLinks rightBounds)

/-- Both selected raw edges are precisely the original left-summand injections. -/
theorem retainedComplementOverlapEmbedding_pair
    (overlap : Definition510LabeledPossibleOverlap (retainedPhysicalBase split)) :
    Sym2.mk (retainedComplementOverlapEmbedding split right rightLabels rightC rightNoLinks rightBounds overlap).firstEdge
        (retainedComplementOverlapEmbedding split right rightLabels rightC rightNoLinks rightBounds overlap).secondEdge =
      Sym2.map (RawIncidence.inlEdge (retainedPhysicalBase split).data.incidence right.molecule.data.incidence)
        (Sym2.mk overlap.1.1.1 overlap.1.1.2) := by
  change Sym2.mk
    (((disjointUnionLeftPhysicalRestriction (retainedPhysicalBase split) right.molecule _ _).edgeEquiv.symm overlap.1.1.1).1)
    (((disjointUnionLeftPhysicalRestriction (retainedPhysicalBase split) right.molecule _ _).edgeEquiv.symm overlap.1.1.2).1) = _
  rw [disjointUnionLeftPhysicalRestriction_edge_source, disjointUnionLeftPhysicalRestriction_edge_source, Sym2.map_mk]
  rfl

variable (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N
  ).AllRootComponentsSmall parameters.Lambda split.source.2.1.1)

/-- An actual global selection forest, constructed from the retained forest
and an arbitrary bounded complementary C-molecule. No global selection or
creation certificate is assumed for the new base. -/
def retainedComplementSelectionForest :
    Definition510SelectionForest newBase s_le_N parameters.Lambda :=
  definition510RestrictionPhysicalExtendedSelectionForest
    (base := newBase) (target := retainedPhysicalBase split) (selected := leftRegion)
    (retainedComplementBaseRestriction split right rightLabels rightC rightNoLinks rightBounds)
    (retainedComplementBaseRestriction_labels split right rightLabels rightC rightNoLinks rightBounds)
    s_le_N parameters.Lambda split.two_le_Lambda
    (retainedComplementCBase_roots_kept split right rightLabels rightC rightNoLinks rightBounds)
    (retainedPhysicalSelectionForest split small) (retainedPhysicalSelectionForest_regular split small)

/-- The ambient forest has exactly the original local selected edges. -/
theorem retainedComplementSelectionForest_val :
    (retainedComplementSelectionForest split right rightLabels rightC rightNoLinks rightBounds small).1 =
      (retainedPhysicalSelectionForest split small).1.map
        (retainedComplementOverlapEmbedding split right rightLabels rightC rightNoLinks rightBounds) := rfl

/-- Its unordered pair support is exactly the left-injected local pair support. -/
theorem retainedComplementSelectionForest_pairs
    (pair : Sym2 (newBase).1.data.incidence.Edge) :
    (∃ overlap ∈ (retainedComplementSelectionForest split right rightLabels rightC rightNoLinks rightBounds small).1,
      Sym2.mk overlap.firstEdge overlap.secondEdge = pair) ↔
    ∃ overlap ∈ (retainedPhysicalSelectionForest split small).1,
      Sym2.map (RawIncidence.inlEdge (retainedPhysicalBase split).data.incidence right.molecule.data.incidence)
        (Sym2.mk overlap.1.1.1 overlap.1.1.2) = pair := by
  rw [retainedComplementSelectionForest_val]
  constructor
  · rintro ⟨overlap, member, pairEq⟩
    obtain ⟨localEdge, localMember, rfl⟩ := Finset.mem_map.mp member
    exact ⟨localEdge, localMember,
      (retainedComplementOverlapEmbedding_pair split right rightLabels rightC rightNoLinks rightBounds localEdge).symm.trans pairEq⟩
  · rintro ⟨overlap, member, pairEq⟩
    refine ⟨retainedComplementOverlapEmbedding split right rightLabels rightC rightNoLinks rightBounds overlap,
      Finset.mem_map.mpr ⟨overlap, member, rfl⟩, ?_⟩
    exact (retainedComplementOverlapEmbedding_pair split right rightLabels rightC rightNoLinks rightBounds overlap).trans pairEq

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
