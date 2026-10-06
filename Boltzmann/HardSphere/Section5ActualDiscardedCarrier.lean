module

public import Boltzmann.HardSphere.Section5SubsetCRerooting
public import Boltzmann.HardSphere.Section5DiscardedCanonicalOperator

/-!
# Exact original support of the actual complementary C-molecule

The canonical discarded molecule is full, rootless, bounded, and carries
exactly the missing physical labels. On a fixed printed retained fiber its
literal particle subset is constant. These statements concern the original
actual molecules, including an empty complement.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}

/-- The proper-subset packaging changes no discarded physical datum or label. -/
theorem discardedCanonicalCMolecule_physical
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N) :
    (physicalOneLayerOfSubsetC (discardedCanonicalCMolecule split)).molecule =
      (discardedCanonicalOneLayer split).molecule := by
  change LabeledMolecule.mk _ _ _ = LabeledMolecule.mk _ _ _
  congr 1

/-- The discarded labels are precisely the original retained-base complement. -/
theorem discardedCanonical_labels
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N) :
    (discardedCanonicalOneLayer split).molecule.labels.labelSet =
      Finset.Icc 1 N \ (retainedPhysicalBase split).labels.labelSet := by
  have labels := (canonicalSourceSplit split).physicalEquation526Pair.discardedLabels_eq
  change (discardedCanonicalOneLayer split).molecule.labels.labelSet =
    Finset.Icc 1 N \ (retainedCanonicalOneLayer split).molecule.labels.labelSet at labels
  rwa [retainedCanonical_labelSet_eq_base] at labels

/-- The inherited canonical discarded C-molecule has no initial links. -/
theorem discardedCanonical_noLinks
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N) :
    (discardedCanonicalOneLayer split).molecule.data.incidence.linkCount = 0 :=
  (canonicalSourceSplit split).physicalEquation526Pair.discarded_linkCount_eq_zero

/-- Every actual discarded component obeys the ORIGINAL source caps. -/
theorem discardedCanonical_componentBounds
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
    (component : (discardedCanonicalOneLayer split).molecule.data.incidence.MoleculeComponent) :
    physicalComponentBound (discardedCanonicalOneLayer split).molecule
      parameters.Lambda parameters.Gamma component := by
  apply (physicalComponentBound_iso (discardedCanonicalBasePhysicalIso split)
    parameters.Lambda parameters.Gamma component).mpr
  exact physicalComponentBounds_restriction
    (definition510BaseLabeledMolecule (retainedBaseOriginal split)) (discardedBaseRegion split)
    parameters.Lambda parameters.Gamma split.source.1.allComponentsBounded _

variable (two : 2 ≤ parameters.Lambda)
  (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)

/-- Original actual free ends survive in the complementary canonical restriction. -/
theorem actualDiscarded_isFull :
    (discardedCanonicalOneLayer (actualRealizedPairSplit two pair)).molecule.data.IsFull := by
  have full := ((fullCreatedPaperPairEquiv two).symm pair).2.1
  rw [← actualRealizedPairSplit_createdProjection two pair] at full
  exact ((physicalSplit_isFull_iff (canonicalSourceSplit (actualRealizedPairSplit two pair))).mp full).2

/-- The actual complementary molecule has exactly the paper's empty root marking. -/
theorem actualDiscarded_rootLabelSet :
    (discardedCanonicalOneLayer (actualRealizedPairSplit two pair)).molecule.labels.rootLabelSet
      (discardedCanonicalOneLayer (actualRealizedPairSplit two pair)).molecule.data.layers = ∅ := by
  let split := actualRealizedPairSplit two pair
  let canonical := canonicalSourceSplit split
  have targetRoots : split.source.2.2.1.labels.rootLabelSet split.source.2.2.1.data.layers = Finset.Icc 1 s :=
    split.trace.target_rootLabelSet_eq_base.trans (actualRealizedPairSplit_hasPaperRoots two pair)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro label member
  obtain ⟨line, root, lineLabel⟩ := (canonical.realization.discarded.labels.mem_rootLabelSet
    canonical.realization.discarded.data.layers label).mp member
  let original := canonical.realization.discardedRestriction.lineEquiv.symm line
  have rootOriginal : split.source.2.2.1.data.layers.IsRootLine original.1 := by
    apply (canonical.realization.discardedRestriction.isRootLine_iff original).mp
    simpa only [original, Equiv.apply_symm_apply] using root
  have originalLabel : split.source.2.2.1.labels original.1 = label := by
    exact (canonical.realization.discardedLabel_map original).symm.trans
      (by simpa only [original, Equiv.apply_symm_apply] using lineLabel)
  have external : label ∈ Finset.Icc 1 s := by
    rw [← targetRoots]
    exact (split.source.2.2.1.labels.mem_rootLabelSet _ label).mpr ⟨original.1, rootOriginal, originalLabel⟩
  have discardedMember : label ∈ (discardedCanonicalOneLayer split).molecule.labels.labelSet :=
    (canonical.realization.discarded.labels.mem_labelSet label).mpr ⟨line, lineLabel⟩
  rw [discardedCanonical_labels] at discardedMember
  exact (Finset.mem_sdiff.mp discardedMember).2 (retainedBase_externalRootLabels split external)

/-- A fixed printed retained fiber fixes the complete literal discarded label set. -/
theorem actualDiscarded_labelSet_eq_on_fiber
    (other : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
    (same : actualPairRetainedClass two other = actualPairRetainedClass two pair) :
    (discardedCanonicalOneLayer (actualRealizedPairSplit two other)).molecule.labels.labelSet =
      (discardedCanonicalOneLayer (actualRealizedPairSplit two pair)).molecule.labels.labelSet := by
  obtain ⟨iso⟩ := actualPairRetainedClass_eq_physical two other pair same
  rw [discardedCanonical_labels, discardedCanonical_labels,
    ← retainedCanonical_labelSet_eq_base, ← retainedCanonical_labelSet_eq_base, iso.labelSet_eq]

/-- The actual proper-subset carrier, including its physical names, is constant
on a printed retained fiber; no cardinality-only replacement is used. -/
theorem actualDiscarded_particleSet_eq_on_fiber
    (other : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
    (same : actualPairRetainedClass two other = actualPairRetainedClass two pair) :
    (discardedCanonicalCMolecule (actualRealizedPairSplit two other)).particleSet =
      (discardedCanonicalCMolecule (actualRealizedPairSplit two pair)).particleSet := by
  have labels := actualDiscarded_labelSet_eq_on_fiber two pair other same
  rw [← discardedCanonicalCMolecule_physical, ← discardedCanonicalCMolecule_physical,
    physicalOneLayerOfSubsetC_labelSet, physicalOneLayerOfSubsetC_labelSet] at labels
  ext particle
  constructor
  · intro member
    have mapped : particle.1 ∈ (discardedCanonicalCMolecule (actualRealizedPairSplit two other)).particleSet.image Subtype.val :=
      Finset.mem_image.mpr ⟨particle, member, rfl⟩
    rw [labels] at mapped
    obtain ⟨original, member, equal⟩ := Finset.mem_image.mp mapped
    exact (Subtype.ext equal : original = particle) ▸ member
  · intro member
    have mapped : particle.1 ∈ (discardedCanonicalCMolecule (actualRealizedPairSplit two pair)).particleSet.image Subtype.val :=
      Finset.mem_image.mpr ⟨particle, member, rfl⟩
    rw [← labels] at mapped
    obtain ⟨original, member, equal⟩ := Finset.mem_image.mp mapped
    exact (Subtype.ext equal : original = particle) ▸ member

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
