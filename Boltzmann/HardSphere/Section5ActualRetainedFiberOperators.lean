module

public import Boltzmann.HardSphere.Section5RetainedOperatorIndependence
public import Boltzmann.HardSphere.Section5ActualPairRegimeIdentification
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517RetainedFibers

/-!
# Actual retained operators are constant on the printed retained fibers

Use the original all-label-preserving retained quotient, including the
paper's external root marking. Its equality constructs the physical
isomorphism consumed by the actual operator independence theorem. A single
output conull set works for every pair presentation and density.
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

/-- The original printed retained quotient coordinate of an actual pair. -/
def actualPairRetainedClass (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two) :
    Definition510Equation517PhysicalRetainedClass N ell s parameters :=
  definition510Equation517PhysicalPairClassToRetainedClass pair.1.1

/-- Regularity is a property of the printed retained coordinate alone. -/
theorem actualPairRetainedClass_regular_iff
    (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two) :
    Definition510Equation517PhysicalRetainedClassIsRegular (actualPairRetainedClass two pair) ↔
      actualRealizedPairIsRegular two pair :=
  (definition510Equation517PhysicalPairRetainedClass_isRegular_iff pair.1.1).trans
    (actualRealizedPairIsRegular_iff_printed two pair).symm

/-- Equality in the original retained quotient supplies the complete
physical isomorphism of the actual retained molecule carriers. -/
theorem actualPairRetainedClass_eq_physical
    (first second : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
    (same : actualPairRetainedClass two first = actualPairRetainedClass two second) :
    Nonempty (PhysicalLabeledMoleculeIso
      (retainedCanonicalOneLayer (actualRealizedPairSplit two first)).molecule
      (retainedCanonicalOneLayer (actualRealizedPairSplit two second)).molecule) := by
  unfold actualPairRetainedClass at same
  rw [← actualRealizedPairSplit_pairProjection two first,
    ← actualRealizedPairSplit_pairProjection two second] at same
  change definition510Equation517PhysicalRetainedClass
      (definition510Equation517PhysicalPairRetainedRepresentative
        (actualRealizedPairSplit two first).physicalEquation526Pair) =
    definition510Equation517PhysicalRetainedClass
      (definition510Equation517PhysicalPairRetainedRepresentative
        (actualRealizedPairSplit two second).physicalEquation526Pair) at same
  obtain ⟨physical⟩ := (definition510Equation517PhysicalRetainedClass_eq_iff _ _).mp same
  exact ⟨(actualRealizedPairRetainedPhysicalIso two first).trans
    (physical.trans (actualRealizedPairRetainedPhysicalIso two second).symm)⟩

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- The regular retained operator, zero on the exact error branch. -/
def actualRetainedRegularOperator
    (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) : ℝ :=
  if regular : actualRealizedPairIsRegular two pair then
    retainedActualPenroseOperator hd positive tau (actualRealizedPairSplit two pair) regular density output
  else 0

/-- The unsigned retained operator with its full chronological support. -/
def actualRetainedUnsignedOperator
    (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) : ℝ :=
  retainedCanonicalUnsignedOperator hd positive tau (actualRealizedPairSplit two pair) density output

/-- Both actual retained factors are constant on the ORIGINAL retained
quotient fibers, on one output set before every pair and every density. -/
theorem ae_actualRetainedOperators_eq_on_fibers :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ (first second : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two),
        actualPairRetainedClass two first = actualPairRetainedClass two second →
        ∀ density : Definition51FullConfiguration d N → ℝ,
          actualRetainedRegularOperator two hd positive tau first density output =
              actualRetainedRegularOperator two hd positive tau second density output ∧
          actualRetainedUnsignedOperator two hd positive tau first density output =
              actualRetainedUnsignedOperator two hd positive tau second density output := by
  letI := definition510PhysicalCreatedClass_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  letI : Finite (ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two) :=
    Finite.of_surjective (fullCreatedPaperPairEquiv two) (fullCreatedPaperPairEquiv two).surjective
  apply ae_all_iff.mpr
  intro first
  apply ae_all_iff.mpr
  intro second
  by_cases same : actualPairRetainedClass two first = actualPairRetainedClass two second
  · obtain ⟨iso⟩ := actualPairRetainedClass_eq_physical two first second same
    have regulars : actualRealizedPairIsRegular two first ↔ actualRealizedPairIsRegular two second := by
      rw [← actualPairRetainedClass_regular_iff two first, ← actualPairRetainedClass_regular_iff two second, same]
    by_cases firstRegular : actualRealizedPairIsRegular two first
    · have secondRegular := regulars.mp firstRegular
      filter_upwards [ae_retainedActualPenroseOperator_physical iso hd positive tau firstRegular secondRegular,
        ae_retainedUnsignedOperator_physical iso hd positive tau] with output signed unsigned
      intro _ density
      simpa only [actualRetainedRegularOperator, actualRetainedUnsignedOperator, dite_eq_left firstRegular,
        dite_eq_left secondRegular] using And.intro (signed density) (unsigned density)
    · have secondRegular : ¬ actualRealizedPairIsRegular two second := mt regulars.mpr firstRegular
      filter_upwards [ae_retainedUnsignedOperator_physical iso hd positive tau] with output unsigned
      intro _ density
      simpa only [actualRetainedRegularOperator, actualRetainedUnsignedOperator, dite_eq_right firstRegular,
        dite_eq_right secondRegular, true_and] using unsigned density
  · exact Filter.Eventually.of_forall (fun _ impossible => (same impossible).elim)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
