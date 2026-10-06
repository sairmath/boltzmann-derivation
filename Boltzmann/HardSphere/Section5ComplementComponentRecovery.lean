module

public import Boltzmann.HardSphere.Section5RetainedComplementCreation
public import Boltzmann.HardSphere.RootedPenroseRetainedNaturality
public import Boltzmann.Molecule.ComponentRestrictionNaturality

/-!
# Intrinsic component recovery after complementary creation

The retained components are exactly those owning a physical label in
`[1,s]`. Every original retained component owns such a label, and none of
the complementary components can own one. Physical target isomorphisms
preserve this criterion, so the new trace recovers the literal summands.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

/-- Every actual retained component owns an original external particle label. -/
theorem retainedCanonical_component_has_externalLabel
    (component : Definition57ExactComponent (retainedCanonicalOneLayer split).molecule) :
    ∃ line : (retainedCanonicalOneLayer split).molecule.data.incidence.Line,
      definition57ExactComponentOfLine (retainedCanonicalOneLayer split).molecule line = component ∧
        (retainedCanonicalOneLayer split).molecule.labels line ∈ Finset.Icc 1 s := by
  let pair := (canonicalSourceSplit split).physicalEquation526Pair
  obtain ⟨line, root, owner⟩ := pair.retained_exactCommonRepresentativeConditions.2.2.2.1 component
  refine ⟨line, owner, ?_⟩
  have label := (pair.retained.1.labels.mem_rootLabelSet pair.retained.1.data.layers
    (pair.retained.1.labels line)).mpr ⟨line, root, rfl⟩
  rw [pair.retained_rootLabelSet_eq] at label
  exact label

variable (right : Definition57OneLayerMolecule ell)
  (rightLabels : right.molecule.labels.labelSet = Finset.Icc 1 N \ (retainedPhysicalBase split).labels.labelSet)

private abbrev createdLeftComponents := MoleculeData.disjointUnionDataLeftComponents
  (retainedCanonicalOneLayer split).molecule.data right.molecule.data
  (definition57OneLayerDisjointUnion_bounds_eq (retainedCanonicalOneLayer split) right)

private abbrev createdRightComponents := MoleculeData.disjointUnionDataRightComponents
  (retainedCanonicalOneLayer split).molecule.data right.molecule.data
  (definition57OneLayerDisjointUnion_bounds_eq (retainedCanonicalOneLayer split) right)

/-- The left summand is intrinsically singled out by the external labels. -/
theorem retainedComplementCreated_left_iff
    (component : Definition57ExactComponent (retainedComplementCreatedUnion split right rightLabels).molecule) :
    component ∈ createdLeftComponents split right ↔
      ∃ line : (retainedComplementCreatedUnion split right rightLabels).molecule.data.incidence.Line,
        definition57ExactComponentOfLine (retainedComplementCreatedUnion split right rightLabels).molecule line = component ∧
          (retainedComplementCreatedUnion split right rightLabels).molecule.labels line ∈ Finset.Icc 1 s := by
  let left := (retainedCanonicalOneLayer split).molecule
  constructor
  · intro member
    obtain ⟨sourceComponent, componentEq⟩ := (RawIncidence.mem_disjointUnionLeftComponents_iff
      left.data.incidence right.molecule.data.incidence component).mp member
    obtain ⟨line, owner, label⟩ := retainedCanonical_component_has_externalLabel split sourceComponent
    refine ⟨RawIncidence.inlLine left.data.incidence right.molecule.data.incidence line, ?_, ?_⟩
    · change (RawIncidence.disjointUnion left.data.incidence right.molecule.data.incidence).moleculeComponentOfLine
        (RawIncidence.disjointUnionLineEndWellFormed left.data.incidence right.molecule.data.incidence
          left.wellFormed.lineEndWellFormed right.molecule.wellFormed.lineEndWellFormed)
        (RawIncidence.inlLine left.data.incidence right.molecule.data.incidence line) = component
      rw [← RawIncidence.disjointUnionComponentEquiv_componentOfLine_inl
        left.data.incidence right.molecule.data.incidence
        left.wellFormed.lineEndWellFormed right.molecule.wellFormed.lineEndWellFormed line,
        RawIncidence.disjointUnionComponentEquiv_inl]
      change left.data.incidence.moleculeComponentOfLine left.wellFormed.lineEndWellFormed line = sourceComponent at owner
      rw [owner]
      exact componentEq.symm
    · change (LabeledMolecule.disjointUnion left right.molecule _ _).labels
        (RawIncidence.inlLine left.data.incidence right.molecule.data.incidence line) ∈ Finset.Icc 1 s
      rw [LabeledMolecule.disjointUnion_label_inl]
      exact label
  · rintro ⟨line, owner, label⟩
    refine (RawIncidence.disjointUnion_line_cases left.data.incidence right.molecule.data.incidence
      (fun line => definition57ExactComponentOfLine
        (retainedComplementCreatedUnion split right rightLabels).molecule line = component →
        (retainedComplementCreatedUnion split right rightLabels).molecule.labels line ∈ Finset.Icc 1 s →
        component ∈ createdLeftComponents split right) ?_ ?_ line) owner label
    · intro original owner _
      rw [← owner]
      exact MoleculeData.lineInDisjointUnionLeftComponents_inl _ _ _
        left.wellFormed.lineEndWellFormed right.molecule.wellFormed.lineEndWellFormed original
    · intro original _ root
      change (LabeledMolecule.disjointUnion left right.molecule _ _).labels
        (RawIncidence.inrLine left.data.incidence right.molecule.data.incidence original) ∈ Finset.Icc 1 s at root
      rw [LabeledMolecule.disjointUnion_label_inr] at root
      have member := (right.molecule.labels.mem_labelSet (right.molecule.labels original)).mpr ⟨original, rfl⟩
      rw [rightLabels] at member
      exact False.elim ((Finset.mem_sdiff.mp member).2 (retainedBase_externalRootLabels split root))

variable {base : Definition55FullOneLayerCMolecule N ell}
  {G : Finset (Definition510PossibleOverlap base)}
  {schedule : Definition510OverlapSchedule base G} {target : LabeledMolecule}
  (trace : Definition510CreationTrace base G schedule target)
  (iso : PhysicalLabeledMoleculeIso (retainedComplementCreatedUnion split right rightLabels).molecule target)

/-- The actual trace's retained components are exactly the image of the left summand. -/
theorem retainedComplementCreated_retained_map :
    (createdLeftComponents split right).map iso.exactComponentEquiv.toEmbedding =
      trace.targetRetainedComponents s_le_N := by
  have membership : ∀ component,
      iso.exactComponentEquiv component ∈ trace.targetRetainedComponents s_le_N ↔
        component ∈ createdLeftComponents split right := by
    intro component
    rw [trace.mem_targetRetainedComponents_iff_exists_line_label_mem_Icc,
      retainedComplementCreated_left_iff split right rightLabels]
    constructor
    · rintro ⟨line, owner, label⟩
      let source := iso.dataIso.incidenceIso.lineEquiv.symm line
      refine ⟨source, ?_, ?_⟩
      · apply iso.exactComponentEquiv.injective
        rw [iso.exactComponentEquiv_componentOfLine]
        simpa only [source, Equiv.apply_symm_apply] using owner
      · have read := iso.label_map source
        rw [Equiv.apply_symm_apply] at read
        exact read ▸ label
    · rintro ⟨line, owner, label⟩
      refine ⟨iso.dataIso.incidenceIso.lineEquiv line, ?_, ?_⟩
      · rw [← iso.exactComponentEquiv_componentOfLine, owner]
      · rw [iso.label_map]; exact label
  ext component
  constructor
  · intro member
    obtain ⟨original, kept, rfl⟩ := Finset.mem_map.mp member
    exact (membership original).mpr kept
  · intro member
    exact Finset.mem_map.mpr ⟨iso.exactComponentEquiv.symm component,
      (membership _).mp (by simpa only [Equiv.apply_symm_apply] using member),
      iso.exactComponentEquiv.apply_symm_apply component⟩

/-- The same physical transport recovers exactly the complementary components. -/
theorem retainedComplementCreated_discarded_map :
    (createdRightComponents split right).map iso.exactComponentEquiv.toEmbedding =
      trace.targetDiscardedComponents s_le_N := by
  have partition : createdRightComponents split right = Finset.univ \ createdLeftComponents split right := by
    ext component
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro dropped kept
      exact (Finset.disjoint_left.mp (RawIncidence.disjointUnion_leftComponents_disjoint_rightComponents
        (retainedCanonicalOneLayer split).molecule.data.incidence right.molecule.data.incidence)) kept dropped
    · intro notKept
      rcases RawIncidence.disjointUnion_component_mem_left_or_right
        (retainedCanonicalOneLayer split).molecule.data.incidence right.molecule.data.incidence component with kept | dropped
      · exact False.elim (notKept kept)
      · exact dropped
  rw [partition, Finset.map_sdiff, retainedComplementCreated_retained_map split right rightLabels trace iso]
  ext component
  rw [Finset.mem_sdiff, trace.mem_targetDiscardedComponents_iff]
  have all : component ∈ Finset.univ.map iso.exactComponentEquiv.toEmbedding :=
    Finset.mem_map.mpr ⟨iso.exactComponentEquiv.symm component, Finset.mem_univ _,
      iso.exactComponentEquiv.apply_symm_apply component⟩
  simp only [all, true_and]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
