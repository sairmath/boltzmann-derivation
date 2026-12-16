module

public import Boltzmann.HardSphere.Section5FullRegularNormalization
public import Boltzmann.HardSphere.Section5ActualSubsetOperatorRelabel

/-!
# Normalize the complete full regular retained and complement term

The original split identifies the discarded particle set with the literal
complement. The actual subset operator transforms there, and the retained
geometric update's forward null-image theorem excludes every exceptional
intermediate predecessor before any signed density is chosen.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}

/-- The complete discarded C-block occupies exactly the missing labels. -/
theorem discardedCanonical_particleSet_eq_complement
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N) :
    (discardedCanonicalCMolecule split).particleSet =
      Finset.univ \ definition510Equation517LabeledMoleculeParticleSubset N (retainedCanonicalOneLayer split).molecule := by
  change definition510Equation517LabeledMoleculeParticleSubset N (discardedCanonicalOneLayer split).molecule = _
  ext label
  simp only [mem_definition510Equation517LabeledMoleculeParticleSubset_iff,
    Finset.mem_sdiff, Finset.mem_univ, true_and]
  rw [discardedCanonical_labels, ← retainedCanonical_labelSet_eq_base]
  simp only [Finset.mem_sdiff, label.2, true_and]

variable (two : 2 ≤ parameters.Lambda)
  (sigma : Equiv.Perm ℕ) (admissible : Definition537AmbientNormalizationPermutation N s sigma)
  (retained : FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters))

/-- The normalized full regular class carries exactly the physical image
of the original complementary particle set. -/
theorem fullRegularComplementParticles_normalize :
    (discardedCanonicalCMolecule (actualRealizedPairSplit two
      (fullRegularRetainedPair (s_le_N := s_le_N) two (fullRegularRetainedNormalize sigma admissible retained)))).particleSet =
      ((discardedCanonicalCMolecule (actualRealizedPairSplit two
        (fullRegularRetainedPair (s_le_N := s_le_N) two retained))).particleSet).image admissible.toParticleLabelPerm := by
  let source := actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := s_le_N) two retained)
  let target := actualRealizedPairSplit two
    (fullRegularRetainedPair (s_le_N := s_le_N) two (fullRegularRetainedNormalize sigma admissible retained))
  obtain ⟨iso⟩ := fullRegularRetainedNormalize_physicalIso (s_le_N := s_le_N) two sigma admissible retained
  have particles : definition510Equation517LabeledMoleculeParticleSubset N (retainedCanonicalOneLayer target).molecule =
      (definition510Equation517LabeledMoleculeParticleSubset N (retainedCanonicalOneLayer source).molecule).image
        admissible.toParticleLabelPerm := by
    calc
      _ = definition510Equation517LabeledMoleculeParticleSubset N
          (canonicalRelabeledOneLayer (retainedCanonicalOneLayer source) sigma).molecule := by
        ext label
        simp only [mem_definition510Equation517LabeledMoleculeParticleSubset_iff]
        exact Iff.of_eq (congrArg (fun labels : Finset ℕ => label.1 ∈ labels) iso.labelSet_eq)
      _ = _ := canonicalParticleSubset_relabel (retainedCanonicalOneLayer source) sigma admissible
  have allLabels : (Finset.univ : Finset (Definition46ParticleLabel N)).image admissible.toParticleLabelPerm = Finset.univ :=
    Finset.image_univ_of_surjective admissible.toParticleLabelPerm.surjective
  rw [discardedCanonical_particleSet_eq_complement, discardedCanonical_particleSet_eq_complement,
    Finset.image_sdiff _ _ admissible.toParticleLabelPerm.injective, allLabels, particles]

variable (preserving : Definition510RootedComponentLabelOrderPreserving (sigma := sigma)
    (retainedBaseOriginal (actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := s_le_N) two retained)))
    s_le_N (actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := s_le_N) two retained)).source.2.1.1)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- Read the genuine regular branch of the complete full quotient term. -/
theorem fullRegularRetainedComplementTerm_eq
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) :
    fullRegularRetainedComplementTerm (s_le_N := s_le_N) two hd positive tau retained density output =
      retainedActualPenroseOperator hd positive tau
        (actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := s_le_N) two retained))
        (fullRegularRetainedPair_regular (s_le_N := s_le_N) two retained)
        (phaseFiberSumReal (actualSubsetExtendedFlow
          (discardedCanonicalCMolecule (actualRealizedPairSplit two
            (fullRegularRetainedPair (s_le_N := s_le_N) two retained))).particleSet
          hd positive parameters.Lambda parameters.Gamma tau.1) density) output := by
  exact dite_eq_left (fullRegularRetainedPair_regular (s_le_N := s_le_N) two retained)

include preserving in
/-- The entire full regular summand, including actual complement dynamics,
normalizes on ONE output conull set before ALL signed densities. -/
theorem ae_fullRegularRetainedComplementTerm_normalize :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        fullRegularRetainedComplementTerm (s_le_N := s_le_N) two hd positive tau retained density
            (fun label => output (admissible.toParticleLabelPerm label)) =
          fullRegularRetainedComplementTerm (s_le_N := s_le_N) two hd positive tau
            (fullRegularRetainedNormalize sigma admissible retained)
            (fun initial => density (fun label => initial (admissible.toParticleLabelPerm label))) output := by
  let source := actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := s_le_N) two retained)
  let normalized := fullRegularRetainedNormalize sigma admissible retained
  let target := actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := s_le_N) two normalized)
  let targetSmall := fullRegularRetainedPair_regular (s_le_N := s_le_N) two normalized
  let P := particleRelabelEquiv (d := d) admissible.toParticleLabelPerm
  let firstFlow := actualSubsetExtendedFlow (discardedCanonicalCMolecule source).particleSet
    hd positive parameters.Lambda parameters.Gamma tau.1
  let secondFlow := actualSubsetExtendedFlow (discardedCanonicalCMolecule target).particleSet
    hd positive parameters.Lambda parameters.Gamma tau.1
  let good (output : Definition51FullConfiguration d N) :=
    ∀ density : Definition51FullConfiguration d N → ℝ,
      phaseFiberSumReal firstFlow density (P output) =
        phaseFiberSumReal secondFlow (fun initial => density (P initial)) output
  have inner : ∀ᵐ output ∂volume, good output := by
    have result := ae_actualSubsetOperator_relabel hd positive parameters.Lambda parameters.Gamma
      admissible.toParticleLabelPerm (discardedCanonicalCMolecule source).particleSet tau.1
    rw [← fullRegularComplementParticles_normalize (s_le_N := s_le_N) two sigma admissible retained] at result
    exact result
  have badNull : volume {output | ¬ good output} = 0 := ae_iff.mp inner
  have imageNull := canonicalGeometricUpdate_null_image (retainedCanonicalOneLayer target)
    (retainedCanonicalDeletion target) (retainedCanonical_labelBounds target) hd positive tau tau.1 _ badNull
  filter_upwards [ae_fullRegularRetainedOperator_normalize (s_le_N := s_le_N) two sigma admissible retained preserving hd positive tau,
    measure_eq_zero_iff_ae_notMem.mp imageNull] with output outer avoids
  intro density
  have outerDensity := outer (phaseFiberSumReal firstFlow density)
  simp only [actualRetainedRegularOperator, fullRegularRetainedPair_regular, dite_true] at outerDensity
  rw [fullRegularRetainedComplementTerm_eq, fullRegularRetainedComplementTerm_eq]
  rw [outerDensity]
  unfold retainedActualPenroseOperator
  apply tsum_congr
  intro initial
  have valid : good initial.1 := by
    by_contra invalid
    exact avoids ⟨initial.1, invalid, initial.2⟩
  exact congrArg (fun value => retainedActualPenroseWeight hd positive tau target targetSmall initial.1 * value)
    (valid density)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
