module

public import Boltzmann.HardSphere.Section5FullRegularComplementNormalization
public import Boltzmann.HardSphere.Section5PenroseFootnote8Order
public import Boltzmann.HardSphere.Definition537NormalizationIsOrderPreserving

/-!
# Original equation-(5.37) normalization for complete actual regular terms

The existing tail-subset normalization is the original Footnote-8
relabeling of the printed retained representative. Its established
creation/restriction reader supplies the graph order internally. Therefore
the complete own retained operator and complementary dynamics normalize
without an extra graph-order or dynamics-invariance premise.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {ell s n q : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ s + n}
  (two : 2 ≤ parameters.Lambda)
  (retained : FullRegularRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters))
  (first second : Definition537FixedCardTailSubset n q)
  (carries : definition537PhysicalNonrootTailSubset retained.1 = first.1)

include carries in
/-- The existing literal tail normalization satisfies the actual split's
rooted-component order by the original retained Footnote-8 condition. -/
theorem fullRegularTailNormalization_preserving :
    Definition510RootedComponentLabelOrderPreserving
      (sigma := definition537TailSubsetNormalizationNatPermutation s first second)
      (retainedBaseOriginal (actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := s_le_N) two retained)))
      s_le_N (actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := s_le_N) two retained)).source.2.1.1 := by
  let pair := fullRegularRetainedPair (s_le_N := s_le_N) two retained
  let split := actualRealizedPairSplit two pair
  let representative := definition510Equation517PhysicalPairRetainedRepresentative split.physicalEquation526Pair
  have classes : definition510Equation517PhysicalRetainedClass representative = retained.1 := by
    have read := actualRetainedImageRepresentative_class two
      (fullRegularRetainedToActualImage (s_le_N := s_le_N) two retained)
    change actualPairRetainedClass two pair = retained.1 at read
    unfold actualPairRetainedClass at read
    rw [← actualRealizedPairSplit_pairProjection two pair] at read
    exact read
  let relabeling := definition537NormalizeRepresentative_orderPreservingRelabeling representative first second
    ((congrArg definition537PhysicalNonrootTailSubset classes).trans carries)
  exact definition510RootedComponentLabelOrderPreserving_of_retainedRelabeling split.trace split.realization
    (definition537TailSubsetNormalizationNatPermutation s first second) relabeling (fun _ => rfl)

include carries in
/-- The paper's original tail normalization of the complete actual full
regular term has ONE output AE domain before ALL signed input densities.
The order premise is proved, not requested from the consumer. -/
theorem ae_fullRegularRetainedComplementTerm_tailNormalize
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    let sigma := definition537TailSubsetNormalizationNatPermutation s first second
    let admissible := definition537TailSubsetNormalizationNatPermutation_admissible s first second
    ∀ᵐ output : Definition51FullConfiguration d (s + n) ∂volume,
      ∀ density : Definition51FullConfiguration d (s + n) → ℝ,
        fullRegularRetainedComplementTerm (s_le_N := s_le_N) two hd positive tau retained density
            (fun label => output (admissible.toParticleLabelPerm label)) =
          fullRegularRetainedComplementTerm (s_le_N := s_le_N) two hd positive tau
            (fullRegularRetainedNormalize sigma admissible retained)
            (fun initial => density (fun label => initial (admissible.toParticleLabelPerm label))) output :=
  ae_fullRegularRetainedComplementTerm_normalize (s_le_N := s_le_N) two
    (definition537TailSubsetNormalizationNatPermutation s first second)
    (definition537TailSubsetNormalizationNatPermutation_admissible s first second) retained
    (fullRegularTailNormalization_preserving (s_le_N := s_le_N) two retained first second carries) hd positive tau

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
