module

public import Boltzmann.HardSphere.Section5RetainedComplementCBase

/-!
# The complementary C-base adds no external Penrose roots

Every label in [s] already occurs in the retained C-region. Exact
complementary physical labels therefore put every ambient external root
in the left summand of the newly constructed full C-base.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

/-- The retained original C-region contains every external physical root label. -/
theorem retainedBase_externalRootLabels :
    Finset.Icc 1 s ⊆ (retainedPhysicalBase split).labels.labelSet := by
  intro label member
  let root : Definition510Root s := ⟨label, member⟩
  let original := definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N
  let line := definition510RootLine (retainedBaseOriginal split) s_le_N root
  have kept : (retainedBaseOriginal split).1.data.LineInMoleculeComponents
      (retainedBaseOriginal split).1.wellFormed.lineEndWellFormed (retainedBaseRegion split) line :=
    (original.mem_rootedComponentUnion_iff _ (original.rootCluster root)).mpr
      ⟨root, original.rootCluster_mem_rootComponentVertices split.source.2.1.1 root⟩
  refine ((retainedPhysicalBase split).labels.mem_labelSet label).mpr
    ⟨(retainedBaseRestriction split).lineEquiv ⟨line,
      ((retainedBaseOriginal split).1.data.mem_linesInMoleculeComponents_iff _ _ _).mpr kept⟩, ?_⟩
  rw [retainedBase_labels]
  exact definition510RootLine_particleLabel (retainedBaseOriginal split) s_le_N root

variable (right : Definition57OneLayerMolecule ell)
  (rightLabels : right.molecule.labels.labelSet = Finset.Icc 1 N \ (retainedPhysicalBase split).labels.labelSet)

/-- A line labeled in [s] cannot lie in the complementary summand. -/
theorem retainedComplement_externalRootLine_in_left
    (line : (retainedComplementCUnion split right rightLabels).molecule.data.incidence.Line)
    (root : (retainedComplementCUnion split right rightLabels).molecule.labels line ∈ Finset.Icc 1 s) :
    (retainedComplementCUnion split right rightLabels).molecule.data.LineInMoleculeComponents
      (retainedComplementCUnion split right rightLabels).molecule.wellFormed.lineEndWellFormed
      (MoleculeData.disjointUnionDataLeftComponents (retainedPhysicalBase split).data right.molecule.data
        (definition57OneLayerDisjointUnion_bounds_eq (retainedCBaseOneLayer split) right)) line := by
  let left := retainedPhysicalBase split
  obtain ⟨origin, rfl⟩ := (RawIncidence.disjointUnionLineEquiv left.data.incidence right.molecule.data.incidence).surjective line
  cases origin with
  | inl original =>
      exact MoleculeData.lineInDisjointUnionLeftComponents_inl left.data right.molecule.data _
        left.wellFormed.lineEndWellFormed right.molecule.wellFormed.lineEndWellFormed original
  | inr original =>
      change (LabeledMolecule.disjointUnion left right.molecule _ _).labels
        (RawIncidence.inrLine left.data.incidence right.molecule.data.incidence original) ∈ Finset.Icc 1 s at root
      rw [LabeledMolecule.disjointUnion_label_inr] at root
      have own : right.molecule.labels original ∈ right.molecule.labels.labelSet :=
        (right.molecule.labels.mem_labelSet _).mpr ⟨original, rfl⟩
      rw [rightLabels] at own
      exact False.elim ((Finset.mem_sdiff.mp own).2 (retainedBase_externalRootLabels split root))

/-- Every external root of the constructed ORIGINAL full-base data is
retained; this discharges the root premise of physical forest extension. -/
theorem retainedComplementCBase_roots_kept
    (rightC : right.molecule.data.IsCMolecule)
    (rightNoLinks : right.molecule.data.incidence.linkCount = 0)
    (rightBounds : ∀ component, physicalComponentBound right.molecule
      parameters.Lambda parameters.Gamma component)
    (root : Definition510Root s) :
    (definition510RootedTruncatedPenroseData
      (definition510Equation525PhysicalUnderlyingBase
        (retainedComplementCBase split right rightLabels rightC rightNoLinks rightBounds)) s_le_N).rootCluster root ∈
      MoleculeData.disjointUnionDataLeftComponents (retainedPhysicalBase split).data right.molecule.data
        (definition57OneLayerDisjointUnion_bounds_eq (retainedCBaseOneLayer split) right) := by
  let base := definition510Equation525PhysicalUnderlyingBase
    (retainedComplementCBase split right rightLabels rightC rightNoLinks rightBounds)
  let line := definition510RootLine base s_le_N root
  apply retainedComplement_externalRootLine_in_left split right rightLabels line
  have label := definition510RootLine_particleLabel base s_le_N root
  change (retainedComplementCUnion split right rightLabels).molecule.labels line = root.1 at label
  rw [label]
  exact root.2

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
