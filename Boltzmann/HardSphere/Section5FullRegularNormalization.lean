module

public import Boltzmann.HardSphere.Section5RegularSplitOperatorNormalization
public import Boltzmann.HardSphere.Section5FullRegularRetainedExpansion
public import Boltzmann.HardSphere.Definition537RegularNormalizedRetainedProjection

/-!
# Actual regular operators descend through the normalized full quotient

Use the existing complete regular coverage to choose the normalized target.
Equality in the original quotient supplies its physical identification;
the genuine relabelled split supplies the recomputed selection forest and
the complete signed operator. No new creation coverage is needed.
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
  (sigma : Equiv.Perm ℕ) (admissible : Definition537AmbientNormalizationPermutation N s sigma)

/-- The original normalization action preserves full regular classes. -/
def fullRegularRetainedNormalize
    (retained : FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters)) :
    FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters) := by
  refine ⟨retained.1.normalize sigma admissible,
    definition510Equation517PhysicalRetainedClassIsRegular_normalize retained.1 sigma admissible retained.2.1, ?_⟩
  have full := retained.2.2
  rw [← Quotient.out_eq retained.1] at full ⊢
  exact full

/-- Normalization in the printed quotient identifies the actual retained
carriers with precisely the same physical ambient label action. -/
theorem actualPairRetainedClass_normalize_eq_physical
    (first second : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
    (same : (actualPairRetainedClass two first).normalize sigma admissible = actualPairRetainedClass two second) :
    Nonempty (PhysicalLabeledMoleculeIso
      (canonicalRelabeledOneLayer (retainedCanonicalOneLayer (actualRealizedPairSplit two first)) sigma).molecule
      (retainedCanonicalOneLayer (actualRealizedPairSplit two second)).molecule) := by
  unfold actualPairRetainedClass at same
  rw [← actualRealizedPairSplit_pairProjection two first, ← actualRealizedPairSplit_pairProjection two second] at same
  change (definition510Equation517PhysicalRetainedClass
      (definition510Equation517PhysicalPairRetainedRepresentative
        (actualRealizedPairSplit two first).physicalEquation526Pair)).normalize sigma admissible =
    definition510Equation517PhysicalRetainedClass
      (definition510Equation517PhysicalPairRetainedRepresentative
        (actualRealizedPairSplit two second).physicalEquation526Pair) at same
  rw [Definition510Equation517PhysicalRetainedClass.normalize_mk] at same
  obtain ⟨physical⟩ := (definition510Equation517PhysicalRetainedClass_eq_iff _ _).mp same
  exact ⟨((actualRealizedPairRetainedPhysicalIso two first).postcomposeLabels sigma).trans
    (physical.trans (actualRealizedPairRetainedPhysicalIso two second).symm)⟩

/-- Reuse the existing actual representative of the complete regular class. -/
def fullRegularRetainedPair
    (retained : FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters)) :
    ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two :=
  actualRetainedImageRepresentative two (fullRegularRetainedToActualImage (s_le_N := s_le_N) two retained)

/-- The chosen complete representative has the original strict regularity. -/
theorem fullRegularRetainedPair_regular
    (retained : FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters)) :
    actualRealizedPairIsRegular two (fullRegularRetainedPair (s_le_N := s_le_N) two retained) := by
  apply (actualPairRetainedClass_regular_iff two _).mp
  rw [fullRegularRetainedPair, actualRetainedImageRepresentative_class]
  exact retained.2.1

variable (retained : FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters))

/-- The full regular target's actual retained molecule is the exact
physical relabeling of the original actual retained molecule. -/
theorem fullRegularRetainedNormalize_physicalIso :
    Nonempty (PhysicalLabeledMoleculeIso
      (canonicalRelabeledOneLayer
        (retainedCanonicalOneLayer (actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := s_le_N) two retained))) sigma).molecule
      (retainedCanonicalOneLayer (actualRealizedPairSplit two
        (fullRegularRetainedPair (s_le_N := s_le_N) two (fullRegularRetainedNormalize sigma admissible retained)))).molecule) := by
  apply actualPairRetainedClass_normalize_eq_physical two sigma admissible
  rw [fullRegularRetainedPair, fullRegularRetainedPair,
    actualRetainedImageRepresentative_class, actualRetainedImageRepresentative_class]
  rfl

variable (preserving : Definition510RootedComponentLabelOrderPreserving (sigma := sigma)
    (retainedBaseOriginal (actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := s_le_N) two retained)))
    s_le_N (actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := s_le_N) two retained)).source.2.1.1)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

include preserving in
/-- The original full regular quotient's retained operator obeys ambient
normalization on ONE output conull set before ALL signed densities. -/
theorem ae_fullRegularRetainedOperator_normalize :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        actualRetainedRegularOperator two hd positive tau (fullRegularRetainedPair (s_le_N := s_le_N) two retained)
            density (fun label => output (admissible.toParticleLabelPerm label)) =
          actualRetainedRegularOperator two hd positive tau
            (fullRegularRetainedPair (s_le_N := s_le_N) two (fullRegularRetainedNormalize sigma admissible retained))
            (fun initial => density (fun label => initial (admissible.toParticleLabelPerm label))) output := by
  let source := actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := s_le_N) two retained)
  let small := fullRegularRetainedPair_regular (s_le_N := s_le_N) two retained
  let normalized := fullRegularRetainedNormalize sigma admissible retained
  let target := actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := s_le_N) two normalized)
  let targetSmall := fullRegularRetainedPair_regular (s_le_N := s_le_N) two normalized
  obtain ⟨renamedIso⟩ := regularRelabeledSplit_retainedPhysicalIso admissible source small preserving
  obtain ⟨targetIso⟩ := fullRegularRetainedNormalize_physicalIso (s_le_N := s_le_N) two sigma admissible retained
  have compare := ae_retainedActualPenroseOperator_physical (renamedIso.symm.trans targetIso) hd positive tau
    (regularRelabeledSplit_small admissible source small preserving) targetSmall
  filter_upwards [ae_retainedActualPenroseOperator_regularRelabeledSplit admissible source small preserving hd positive tau,
    compare] with output relabel physical
  intro density
  simpa only [actualRetainedRegularOperator, fullRegularRetainedPair_regular, dite_true] using
    (relabel density).trans (physical _)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
