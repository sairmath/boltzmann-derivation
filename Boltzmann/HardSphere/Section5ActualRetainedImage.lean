module

public import Boltzmann.HardSphere.Section5ActualComplementFiberPartition

/-!
# Exact retained-class reindexing of the original actual pair sum

The outer carrier is explicitly the image of the ORIGINAL printed retained
coordinate on actual full paper-root pairs. The existing finite created
carrier makes this image and each actual fiber finite. Their sigma type is
bijective with the original pair carrier, so every coefficient stays one.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
open scoped BigOperators
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (two : 2 ≤ parameters.Lambda)

/-- The ORIGINAL printed retained coordinates that occur in actual pairs. -/
abbrev ActualRetainedImage := Set.range
  (actualPairRetainedClass (N := N) (ell := ell) (s_le_N := s_le_N) two)

/-- One original actual pair over the given retained coordinate. -/
def actualRetainedImageRepresentative (retained : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two) :
    ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two :=
  Classical.choose retained.2

/-- The selected pair has exactly the original printed retained coordinate. -/
theorem actualRetainedImageRepresentative_class
    (retained : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two) :
    actualPairRetainedClass two (actualRetainedImageRepresentative two retained) = retained.1 :=
  Classical.choose_spec retained.2

/-- The original finite actual pair carrier covers the outer image. -/
theorem actualRetainedImage_finite :
    Finite (ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two) := by
  letI := definition510PhysicalCreatedClass_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  letI : Finite (ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two) :=
    Finite.of_surjective (fullCreatedPaperPairEquiv two) (fullCreatedPaperPairEquiv two).surjective
  let project (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two) :
      ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two :=
    ⟨actualPairRetainedClass two pair, pair, rfl⟩
  apply Finite.of_surjective project
  intro retained
  exact ⟨actualRetainedImageRepresentative two retained, Subtype.ext (actualRetainedImageRepresentative_class two retained)⟩

/-- The actual retained image and its complete actual fiber recover each
original pair once, with no extra base, schedule or root-marking index. -/
def actualRetainedFiberEquiv :
    (Σ retained : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two,
      ActualRetainedFiber two (actualRetainedImageRepresentative two retained)) ≃
      ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two := by
  apply Equiv.ofBijective (fun fiber => fiber.2.1)
  constructor
  · intro first second same
    have classes : first.1 = second.1 := by
      apply Subtype.ext
      exact (first.2.2.trans (actualRetainedImageRepresentative_class two first.1)).symm.trans
        ((congrArg (actualPairRetainedClass two) same).trans
          (second.2.2.trans (actualRetainedImageRepresentative_class two second.1)))
    rcases first with ⟨first, firstFiber⟩
    rcases second with ⟨second, secondFiber⟩
    dsimp only at classes same
    subst second
    exact congrArg (Sigma.mk first) (Subtype.ext same)
  · intro pair
    let retained : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two :=
      ⟨actualPairRetainedClass two pair, pair, rfl⟩
    exact ⟨⟨retained, ⟨pair, (actualRetainedImageRepresentative_class two retained).symm⟩⟩, rfl⟩

/-- Exact coefficient-one grouping of any original actual pair scalar sum. -/
theorem actualPair_sum_eq_retained_sum
    (term : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two → ℝ) :
    (∑' pair, term pair) =
      ∑' retained : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two,
        ∑' other : ActualRetainedFiber two (actualRetainedImageRepresentative two retained), term other.1 := by
  letI := actualRetainedImage_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  letI (retained : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two) :=
    actualRetainedFiber_finite two (actualRetainedImageRepresentative two retained)
  calc
    _ = ∑' fiber : (Σ retained : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two,
        ActualRetainedFiber two (actualRetainedImageRepresentative two retained)), term fiber.2.1 :=
      ((actualRetainedFiberEquiv two).tsum_eq term).symm
    _ = _ := (Summable.of_finite (f := fun fiber :
      (Σ retained : ActualRetainedImage (N := N) (ell := ell) (s_le_N := s_le_N) two,
        ActualRetainedFiber two (actualRetainedImageRepresentative two retained)) => term fiber.2.1)).tsum_sigma

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
