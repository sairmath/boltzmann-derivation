module

public import Boltzmann.HardSphere.Section5RegularCUnionRealization
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526GluingComponents

/-!
# Recover the marked summands of an arbitrary printed pair

The existing disjoint-union component and label readers identify the left
summand with the components owning external physical labels.
Transporting that criterion along a physical isomorphism identifies the
actual trace restrictions. No prior realized-pair premise is used.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (pair : Definition510Equation526PhysicalPairRepresentative N ell s parameters)

/-- Literal union retaining the original physical root marks. -/
abbrev markedPairUnion : LabeledMolecule :=
  LabeledMolecule.disjointUnion pair.retained.1 pair.discarded
    pair.retainedBeforeExternalReroot_bounds_eq_discarded
    pair.retainedBeforeExternalReroot_labels_disjoint_discarded

private abbrev markedLeftComponents := MoleculeData.disjointUnionDataLeftComponents
  pair.retained.1.data pair.discarded.data pair.retainedBeforeExternalReroot_bounds_eq_discarded

private abbrev markedRightComponents := MoleculeData.disjointUnionDataRightComponents
  pair.retained.1.data pair.discarded.data pair.retainedBeforeExternalReroot_bounds_eq_discarded

/-- Existing native component and label readers recover the original
external-label criterion while keeping the physical root marking. -/
theorem markedPairUnion_left_iff (component : Definition57ExactComponent (markedPairUnion pair)) :
    component ∈ markedLeftComponents pair ↔
      ∃ line : (markedPairUnion pair).data.incidence.Line,
        definition57ExactComponentOfLine (markedPairUnion pair) line = component ∧
          (markedPairUnion pair).labels line ∈ Finset.Icc 1 s := by
  constructor
  · apply disjointUnionLeft_has_externalLabel pair.retained.1 pair.discarded
      pair.retainedBeforeExternalReroot_bounds_eq_discarded
      pair.retainedBeforeExternalReroot_labels_disjoint_discarded
    intro original
    obtain ⟨line, root, owner⟩ := pair.retained_exactCommonRepresentativeConditions.2.2.2.1 original
    refine ⟨line, owner, ?_⟩
    rw [← pair.retained_rootLabelSet_eq]
    exact (pair.retained.1.labels.mem_rootLabelSet pair.retained.1.data.layers _).mpr ⟨line, root, rfl⟩
  · rintro ⟨line, owner, label⟩
    refine (RawIncidence.disjointUnion_line_cases pair.retained.1.data.incidence pair.discarded.data.incidence
      (fun line => definition57ExactComponentOfLine (markedPairUnion pair) line = component →
        (markedPairUnion pair).labels line ∈ Finset.Icc 1 s →
        component ∈ markedLeftComponents pair) ?_ ?_ line) owner label
    · intro original owner _
      rw [← owner]
      exact MoleculeData.lineInDisjointUnionLeftComponents_inl _ _ _
        pair.retained.1.wellFormed.lineEndWellFormed pair.discarded.wellFormed.lineEndWellFormed original
    · intro original _ label
      change (LabeledMolecule.disjointUnion pair.retained.1 pair.discarded _ _).labels
        (RawIncidence.inrLine pair.retained.1.data.incidence pair.discarded.data.incidence original) ∈ Finset.Icc 1 s at label
      rw [LabeledMolecule.disjointUnion_label_inr] at label
      have rootLabel : pair.discarded.labels original ∈
          pair.retained.1.labels.rootLabelSet pair.retained.1.data.layers := by
        rw [pair.retained_rootLabelSet_eq]
        exact label
      obtain ⟨rootLine, _, equal⟩ := (pair.retained.1.labels.mem_rootLabelSet _ _).mp rootLabel
      have leftLabel := (pair.retained.1.labels.mem_labelSet _).mpr ⟨rootLine, equal⟩
      have rightLabel := (pair.discarded.labels.mem_labelSet _).mpr ⟨original, rfl⟩
      exact False.elim (Finset.disjoint_left.mp
        pair.retainedBeforeExternalReroot_labels_disjoint_discarded leftLabel rightLabel)

variable {base : Definition55FullOneLayerCMolecule N ell}
  {G : Finset (Definition510PossibleOverlap base)}
  {schedule : Definition510OverlapSchedule base G} {target : LabeledMolecule}
  (trace : Definition510CreationTrace base G schedule target)
  (iso : PhysicalLabeledMoleculeIso (markedPairUnion pair) target)

/-- The actual trace's retained components are exactly the image of the left summand. -/
theorem markedPairUnion_retained_map :
    (markedLeftComponents pair).map iso.exactComponentEquiv.toEmbedding =
      trace.targetRetainedComponents s_le_N := by
  have membership : ∀ component,
      iso.exactComponentEquiv component ∈ trace.targetRetainedComponents s_le_N ↔
        component ∈ markedLeftComponents pair := by
    intro component
    rw [trace.mem_targetRetainedComponents_iff_exists_line_label_mem_Icc,
      markedPairUnion_left_iff pair]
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
theorem markedPairUnion_discarded_map :
    (markedRightComponents pair).map iso.exactComponentEquiv.toEmbedding =
      trace.targetDiscardedComponents s_le_N := by
  have partition : markedRightComponents pair = Finset.univ \ markedLeftComponents pair := by
    ext component
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro dropped kept
      exact (Finset.disjoint_left.mp (RawIncidence.disjointUnion_leftComponents_disjoint_rightComponents
        pair.retained.1.data.incidence pair.discarded.data.incidence)) kept dropped
    · intro notKept
      rcases RawIncidence.disjointUnion_component_mem_left_or_right
        pair.retained.1.data.incidence pair.discarded.data.incidence component with kept | dropped
      · exact False.elim (notKept kept)
      · exact dropped
  rw [partition, Finset.map_sdiff, markedPairUnion_retained_map (s_le_N := s_le_N) pair trace iso]
  ext component
  rw [Finset.mem_sdiff, trace.mem_targetDiscardedComponents_iff]
  have all : component ∈ Finset.univ.map iso.exactComponentEquiv.toEmbedding :=
    Finset.mem_map.mpr ⟨iso.exactComponentEquiv.symm component, Finset.mem_univ _,
      iso.exactComponentEquiv.apply_symm_apply component⟩
  simp only [all, true_and]


/-- The retained restriction recovers the original fully marked molecule. -/
def markedPairUnion_retainedPhysicalIso :
    PhysicalLabeledMoleculeIso pair.retained.1
      (canonicalComponentRestrictionLabeledMolecule target (trace.targetRetainedComponents s_le_N)) :=
  (LabeledMolecule.disjointUnionLeftCanonicalRestrictionPhysicalIso
    pair.retained.1 pair.discarded pair.retainedBeforeExternalReroot_bounds_eq_discarded
    pair.retainedBeforeExternalReroot_labels_disjoint_discarded).trans
      (iso.canonicalComponentRestrictionPhysicalIsoOfMapEq _ _
        (markedPairUnion_retained_map (s_le_N := s_le_N) pair trace iso))

/-- The discarded restriction recovers the specified complementary molecule. -/
def markedPairUnion_discardedPhysicalIso :
    PhysicalLabeledMoleculeIso pair.discarded
      (canonicalComponentRestrictionLabeledMolecule target (trace.targetDiscardedComponents s_le_N)) :=
  (LabeledMolecule.disjointUnionRightCanonicalRestrictionPhysicalIso
    pair.retained.1 pair.discarded pair.retainedBeforeExternalReroot_bounds_eq_discarded
    pair.retainedBeforeExternalReroot_labels_disjoint_discarded).trans
      (iso.canonicalComponentRestrictionPhysicalIsoOfMapEq _ _
        (markedPairUnion_discarded_map (s_le_N := s_le_N) pair trace iso))

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
