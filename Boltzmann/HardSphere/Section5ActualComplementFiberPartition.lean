module

public import Boltzmann.HardSphere.Section5ActualSubsetRootlessExistence

/-!
# Complete actual C partition in a fixed regular retained fiber

Every actual rootless C witness is realized by the constructed complement
replacement. Conversely, two active complements in one retained fiber agree
by the original actual BODY uniqueness theorem and the original pair
quotient. Thus this is the complete coefficient-one partition, with no
assumed coverage, operator identity, or summability certificate.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (two : 2 ≤ parameters.Lambda)

/-- The literal fiber of the already used printed retained coordinate. -/
abbrev ActualRetainedFiber
    (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two) :=
  {other : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two //
    actualPairRetainedClass two other = actualPairRetainedClass two pair}

/-- Finiteness comes from the already proved original created-class carrier. -/
theorem actualRetainedFiber_finite
    (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two) :
    Finite (ActualRetainedFiber two pair) := by
  letI := definition510PhysicalCreatedClass_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  letI : Finite (ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two) :=
    Finite.of_surjective (fullCreatedPaperPairEquiv two) (fullCreatedPaperPairEquiv two).surjective
  infer_instance

/-- A printed retained coordinate and the full physical discarded coordinate
jointly determine the original actual pair, with coefficient one. -/
theorem actualPair_eq_of_retained_and_discarded
    (first second : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
    (retained : actualPairRetainedClass two first = actualPairRetainedClass two second)
    (discarded : PhysicalLabeledMoleculeIso
      (discardedCanonicalOneLayer (actualRealizedPairSplit two first)).molecule
      (discardedCanonicalOneLayer (actualRealizedPairSplit two second)).molecule) : first = second := by
  obtain ⟨retainedIso⟩ := actualPairRetainedClass_eq_physical two first second retained
  apply Subtype.ext
  apply Subtype.ext
  rw [← actualRealizedPairSplit_pairProjection two first, ← actualRealizedPairSplit_pairProjection two second]
  apply Quotient.sound
  exact ⟨⟨(actualRealizedPairRetainedPhysicalIso two first).symm.trans
    (retainedIso.trans (actualRealizedPairRetainedPhysicalIso two second))⟩, ⟨discarded⟩⟩

variable (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- Two active actual C complements in the same retained fiber are the same
original index. This uses proper-subset physical BODY uniqueness. -/
theorem actualRetainedFiber_body_unique
    (first second : ActualRetainedFiber two pair) (initial : Definition51FullConfiguration d N)
    (firstEvent : actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1
      (discardedCanonicalCMolecule (actualRealizedPairSplit two first.1)) initial)
    (secondEvent : actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1
      (discardedCanonicalCMolecule (actualRealizedPairSplit two second.1)) initial) : first = second := by
  have sets := (actualDiscarded_particleSet_eq_on_fiber two pair first.1 first.2).trans
    (actualDiscarded_particleSet_eq_on_fiber two pair second.1 second.2).symm
  have roots : (physicalOneLayerOfSubsetC (discardedCanonicalCMolecule (actualRealizedPairSplit two first.1))).molecule.labels.rootLabelSet
      (discardedCanonicalCMolecule (actualRealizedPairSplit two first.1)).data.layers =
    (physicalOneLayerOfSubsetC (discardedCanonicalCMolecule (actualRealizedPairSplit two second.1))).molecule.labels.rootLabelSet
      (discardedCanonicalCMolecule (actualRealizedPairSplit two second.1)).data.layers := by
    change (physicalOneLayerOfSubsetC (discardedCanonicalCMolecule (actualRealizedPairSplit two first.1))).molecule.labels.rootLabelSet
        (physicalOneLayerOfSubsetC (discardedCanonicalCMolecule (actualRealizedPairSplit two first.1))).molecule.data.layers =
      (physicalOneLayerOfSubsetC (discardedCanonicalCMolecule (actualRealizedPairSplit two second.1))).molecule.labels.rootLabelSet
        (physicalOneLayerOfSubsetC (discardedCanonicalCMolecule (actualRealizedPairSplit two second.1))).molecule.data.layers
    rw [discardedCanonicalCMolecule_physical, discardedCanonicalCMolecule_physical,
      actualDiscarded_rootLabelSet, actualDiscarded_rootLabelSet]
  obtain ⟨iso⟩ := actualTopologicalMoleculeEvent_subset_fixedRoots_unique hd positive
    parameters.Lambda parameters.Gamma tau.1 _ _ sets
    (actualDiscarded_isFull two first.1) (actualDiscarded_isFull two second.1)
    (discardedCanonical_noLinks _) (discardedCanonical_noLinks _) roots firstEvent secondEvent
  rw [discardedCanonicalCMolecule_physical, discardedCanonicalCMolecule_physical] at iso
  apply Subtype.ext
  exact actualPair_eq_of_retained_and_discarded two first.1 second.1 (first.2.trans second.2.symm) iso

/-- The genuine complement replacement plus the old actual C existence and
uniqueness give a unique active original fiber index at almost every input. -/
theorem ae_existsUnique_actualRetainedFiber_body
    (regular : actualRealizedPairIsRegular two pair) (ellPositive : 1 ≤ ell) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∃! other : ActualRetainedFiber two pair,
        actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1
          (discardedCanonicalCMolecule (actualRealizedPairSplit two other.1)) initial := by
  let split := actualRealizedPairSplit two pair
  let lambda := (discardedCanonicalCMolecule split).particleSet
  filter_upwards [ae_exists_actualSubset_rootlessC (Gamma := parameters.Gamma) lambda hd positive
    (show 1 ≤ parameters.Lambda by omega) tau ellPositive] with initial existsM
  obtain ⟨M, particles, full, noLinks, roots, bounds, event⟩ := existsM
  have labels : (physicalOneLayerOfSubsetC M).molecule.labels.labelSet =
      Finset.Icc 1 N \ (retainedPhysicalBase split).labels.labelSet := by
    rw [physicalOneLayerOfSubsetC_labelSet, particles]
    change (discardedCanonicalCMolecule split).particleSet.image Subtype.val = _
    rw [← physicalOneLayerOfSubsetC_labelSet, discardedCanonicalCMolecule_physical, discardedCanonical_labels]
  obtain ⟨other, same, ⟨iso⟩⟩ := exists_actualPair_with_complement two pair regular
    (physicalOneLayerOfSubsetC M) labels M.isCMolecule noLinks bounds full roots
  let physical : PhysicalLabeledMoleculeIso (physicalOneLayerOfSubsetC M).molecule
      (physicalOneLayerOfSubsetC (discardedCanonicalCMolecule (actualRealizedPairSplit two other))).molecule := by
    rw [discardedCanonicalCMolecule_physical]
    exact iso
  have otherEvent := (actualTopologicalMoleculeEvent_physicalIso_iff hd positive
    parameters.Lambda parameters.Gamma tau.1 physical.dataIso
      (fun line => Subtype.ext (physical.label_map line)) initial).mp event
  refine ⟨⟨other, same⟩, otherEvent, ?_⟩
  intro candidate candidateEvent
  exact actualRetainedFiber_body_unique two pair hd positive tau candidate ⟨other, same⟩ initial candidateEvent otherEvent

/-- The actual discarded C BODY indicators sum to exactly one over the
ORIGINAL retained fiber. This identifies its complete complement sum. -/
theorem ae_actualRetainedFiber_body_indicator_sum
    (regular : actualRealizedPairIsRegular two pair) (ellPositive : 1 ≤ ell) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      (∑' other : ActualRetainedFiber two pair,
        if actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1
          (discardedCanonicalCMolecule (actualRealizedPairSplit two other.1)) initial then (1 : ℝ) else 0) = 1 := by
  filter_upwards [ae_existsUnique_actualRetainedFiber_body two pair hd positive tau regular ellPositive]
    with initial existsOther
  obtain ⟨other, event, unique⟩ := existsOther
  have outside (candidate : ActualRetainedFiber two pair) (different : candidate ≠ other) :
      (if actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1
        (discardedCanonicalCMolecule (actualRealizedPairSplit two candidate.1)) initial then (1 : ℝ) else 0) = 0 :=
    ite_eq_right (fun active => different (unique candidate active))
  rw [tsum_eq_single other outside, ite_eq_left event]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
