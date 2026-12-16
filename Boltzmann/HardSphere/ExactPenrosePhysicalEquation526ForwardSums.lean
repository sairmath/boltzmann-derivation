module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526ForwardMap
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526Sums

/-!
# Unconditional fiberwise summation along equation (5.26)

The strict physical equation-(5.26) forward map is total and
choice-independent, but its injectivity and surjectivity are separate inverse
obligations.  Infinite sums can nevertheless be transported exactly by
grouping created classes over the fibers of this forward map.  The resulting
pair-class term is zero away from the map's range and automatically includes
any multiplicity inside a nontrivial fiber.

This is an unconditional pushforward identity, subject only to the printed
classification premise `2 <= Lambda` and summability of the source term.  It
does not identify the fiber sum with a pre-existing printed-pair summand and
does not assert that any fiber is a singleton.
-/

@[expose] public section

namespace Boltzmann.HardSphere

noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters}
  {s_le_N : s ≤ N}

/-- The created classes mapped to one strict physical equation-(5.26) pair
class. -/
abbrev Definition510Equation526PhysicalForwardFiber
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (pairClass : Definition510Equation526PhysicalPairClass
      N ell s parameters) :=
  ↑(Set.preimage
    (definition510Equation526PhysicalForwardMap
      (N := N) (ell := ell) (s := s) (parameters := parameters)
      (s_le_N := s_le_N) two_le_Lambda)
    ({pairClass} : Set
      (Definition510Equation526PhysicalPairClass N ell s parameters)))

/-- Push a real-valued created-class term forward by summing it over every
fiber of the choice-independent equation-(5.26) map. -/
def definition510Equation526PhysicalForwardFiberTerm
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdTerm : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → ℝ)
    (pairClass : Definition510Equation526PhysicalPairClass
      N ell s parameters) : ℝ :=
  ∑' createdClass : Definition510Equation526PhysicalForwardFiber
      two_le_Lambda pairClass,
    createdTerm createdClass.1

/-- The forward fiber term vanishes on every pair class outside the image of
the physical equation-(5.26) forward map. -/
theorem definition510Equation526PhysicalForwardFiberTerm_eq_zero_of_not_mem_range
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdTerm : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → ℝ)
    (pairClass : Definition510Equation526PhysicalPairClass
      N ell s parameters)
    (hnotRange : pairClass ∉ Set.range
      (definition510Equation526PhysicalForwardMap
        (N := N) (ell := ell) (s := s) (parameters := parameters)
        (s_le_N := s_le_N) two_le_Lambda)) :
    definition510Equation526PhysicalForwardFiberTerm
      two_le_Lambda createdTerm pairClass = 0 := by
  letI : IsEmpty
      (Definition510Equation526PhysicalForwardFiber
        two_le_Lambda pairClass) :=
    ⟨fun createdClass => hnotRange ⟨createdClass.1,
      Set.mem_singleton_iff.mp createdClass.2⟩⟩
  simp [definition510Equation526PhysicalForwardFiberTerm]

/-- If the forward map is injective, the fiber above the image of a created
class is exactly that one class, so its fiber term has no multiplicity. -/
theorem definition510Equation526PhysicalForwardFiberTerm_image_of_injective
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdTerm : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → ℝ)
    (hinjective : Function.Injective
      (definition510Equation526PhysicalForwardMap
        (N := N) (ell := ell) (s := s) (parameters := parameters)
        (s_le_N := s_le_N) two_le_Lambda))
    (createdClass : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N) :
    definition510Equation526PhysicalForwardFiberTerm two_le_Lambda createdTerm
        (definition510Equation526PhysicalForwardMap
          two_le_Lambda createdClass) =
      createdTerm createdClass := by
  let center : Definition510Equation526PhysicalForwardFiber two_le_Lambda
      (definition510Equation526PhysicalForwardMap
        two_le_Lambda createdClass) :=
    ⟨createdClass, Set.mem_singleton_iff.mpr rfl⟩
  calc
    definition510Equation526PhysicalForwardFiberTerm two_le_Lambda createdTerm
        (definition510Equation526PhysicalForwardMap
          two_le_Lambda createdClass) =
        createdTerm center.1 := by
      apply tsum_eq_single center
      intro other hne
      exfalso
      apply hne
      apply Subtype.ext
      apply hinjective
      exact Set.mem_singleton_iff.mp other.2
    _ = createdTerm createdClass := rfl

/-- Exact unconditional reindexing: a summable created-class series equals
the series of its forward fiber sums over all strict physical pair classes. -/
theorem definition510Equation526PhysicalForwardFiberTerm_summable_and_tsum_eq
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdTerm : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → ℝ)
    (createdSummable : Summable createdTerm) :
    Summable
        (definition510Equation526PhysicalForwardFiberTerm
          two_le_Lambda createdTerm) ∧
      (∑' createdClass, createdTerm createdClass) =
        ∑' pairClass,
          definition510Equation526PhysicalForwardFiberTerm
            two_le_Lambda createdTerm pairClass := by
  have hfiber := createdSummable.hasSum.tsum_fiberwise
    (definition510Equation526PhysicalForwardMap
      (N := N) (ell := ell) (s := s) (parameters := parameters)
      (s_le_N := s_le_N) two_le_Lambda)
  refine ⟨?_, ?_⟩
  · change Summable (fun pairClass =>
      ∑' createdClass : ↑(Set.preimage
        (definition510Equation526PhysicalForwardMap
          (N := N) (ell := ell) (s := s) (parameters := parameters)
          (s_le_N := s_le_N) two_le_Lambda)
        ({pairClass} : Set
          (Definition510Equation526PhysicalPairClass N ell s parameters))),
        createdTerm createdClass.1)
    exact hfiber.summable
  · change (∑' createdClass, createdTerm createdClass) =
      ∑' pairClass,
        ∑' createdClass : ↑(Set.preimage
          (definition510Equation526PhysicalForwardMap
            (N := N) (ell := ell) (s := s) (parameters := parameters)
            (s_le_N := s_le_N) two_le_Lambda)
          ({pairClass} : Set
            (Definition510Equation526PhysicalPairClass N ell s parameters))),
          createdTerm createdClass.1
    exact hfiber.tsum_eq.symm

/-! ## Reindexing without pair-carrier surjectivity -/

/-- The established split-class compatibility interface implies agreement
of the pair term with the created term on the total forward image. -/
theorem definition510Equation526PhysicalSplitClassTermCompatibility_forwardMap
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdTerm : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → ℝ)
    (pairTerm : Definition510Equation526PhysicalPairClass
      N ell s parameters → ℝ)
    (compatible : Definition510Equation526PhysicalSplitClassTermCompatibility
      createdTerm pairTerm)
    (createdClass : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N) :
    pairTerm (definition510Equation526PhysicalForwardMap
        two_le_Lambda createdClass) =
      createdTerm createdClass := by
  let split := definition510Equation526PhysicalSelectedSplit
    two_le_Lambda createdClass
  calc
    pairTerm (definition510Equation526PhysicalForwardMap
        two_le_Lambda createdClass) =
        pairTerm
          (definition510Equation526PhysicalSplitPairProjection split) := rfl
    _ = createdTerm
        (definition510Equation526PhysicalSplitCreatedProjection split) :=
      (compatible split).symm
    _ = createdTerm createdClass := congrArg createdTerm
      (definition510Equation526PhysicalSelectedSplit_createdProjection
        two_le_Lambda createdClass)

/-- If the forward map is injective, a pair-class term agrees pointwise with
the forward fiber term as soon as it has the prescribed value on the image
and vanishes off the image.  Surjectivity onto the entire printed pair carrier
is not required. -/
theorem definition510Equation526PhysicalPairTerm_eq_forwardFiberTerm_of_injective
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdTerm : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → ℝ)
    (pairTerm : Definition510Equation526PhysicalPairClass
      N ell s parameters → ℝ)
    (hinjective : Function.Injective
      (definition510Equation526PhysicalForwardMap
        (N := N) (ell := ell) (s := s) (parameters := parameters)
        (s_le_N := s_le_N) two_le_Lambda))
    (image_agreement : ∀ createdClass,
      pairTerm (definition510Equation526PhysicalForwardMap
          two_le_Lambda createdClass) =
        createdTerm createdClass)
    (off_range_zero : ∀ pairClass,
      pairClass ∉ Set.range
          (definition510Equation526PhysicalForwardMap
            (N := N) (ell := ell) (s := s) (parameters := parameters)
            (s_le_N := s_le_N) two_le_Lambda) →
        pairTerm pairClass = 0) :
    pairTerm =
      definition510Equation526PhysicalForwardFiberTerm
        two_le_Lambda createdTerm := by
  funext pairClass
  by_cases hpair : pairClass ∈ Set.range
      (definition510Equation526PhysicalForwardMap
        (N := N) (ell := ell) (s := s) (parameters := parameters)
        (s_le_N := s_le_N) two_le_Lambda)
  · rcases hpair with ⟨createdClass, rfl⟩
    exact (image_agreement createdClass).trans
      (definition510Equation526PhysicalForwardFiberTerm_image_of_injective
        two_le_Lambda createdTerm hinjective createdClass).symm
  · exact (off_range_zero pairClass hpair).trans
      (definition510Equation526PhysicalForwardFiberTerm_eq_zero_of_not_mem_range
        two_le_Lambda createdTerm pairClass hpair).symm

/-- Exact equation-(5.26) series transport under image agreement and
off-image vanishing.  This theorem deliberately avoids the stronger premise
that every element of the broad printed pair carrier is realized by a created
class. -/
theorem definition510Equation526PhysicalPairTerm_summable_and_tsum_eq_of_injective
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdTerm : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → ℝ)
    (pairTerm : Definition510Equation526PhysicalPairClass
      N ell s parameters → ℝ)
    (createdSummable : Summable createdTerm)
    (hinjective : Function.Injective
      (definition510Equation526PhysicalForwardMap
        (N := N) (ell := ell) (s := s) (parameters := parameters)
        (s_le_N := s_le_N) two_le_Lambda))
    (image_agreement : ∀ createdClass,
      pairTerm (definition510Equation526PhysicalForwardMap
          two_le_Lambda createdClass) =
        createdTerm createdClass)
    (off_range_zero : ∀ pairClass,
      pairClass ∉ Set.range
          (definition510Equation526PhysicalForwardMap
            (N := N) (ell := ell) (s := s) (parameters := parameters)
            (s_le_N := s_le_N) two_le_Lambda) →
        pairTerm pairClass = 0) :
    Summable pairTerm ∧
      (∑' createdClass, createdTerm createdClass) =
        ∑' pairClass, pairTerm pairClass := by
  have hterm :=
    definition510Equation526PhysicalPairTerm_eq_forwardFiberTerm_of_injective
      two_le_Lambda createdTerm pairTerm hinjective image_agreement
        off_range_zero
  have hfiber :=
    definition510Equation526PhysicalForwardFiberTerm_summable_and_tsum_eq
      two_le_Lambda createdTerm createdSummable
  rw [hterm]
  exact hfiber

/-- The established split compatibility, forward injectivity, and explicit
off-range vanishing give exact equation-(5.26) summation without the stronger
pair-carrier coverage premise. -/
theorem
    definition510Equation526Physical_summable_and_tsum_eq_of_compatible_injective
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdTerm : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N → ℝ)
    (pairTerm : Definition510Equation526PhysicalPairClass
      N ell s parameters → ℝ)
    (compatible : Definition510Equation526PhysicalSplitClassTermCompatibility
      createdTerm pairTerm)
    (createdSummable : Summable createdTerm)
    (hinjective : Function.Injective
      (definition510Equation526PhysicalForwardMap
        (N := N) (ell := ell) (s := s) (parameters := parameters)
        (s_le_N := s_le_N) two_le_Lambda))
    (off_range_zero : ∀ pairClass,
      pairClass ∉ Set.range
          (definition510Equation526PhysicalForwardMap
            (N := N) (ell := ell) (s := s) (parameters := parameters)
            (s_le_N := s_le_N) two_le_Lambda) →
        pairTerm pairClass = 0) :
    Summable pairTerm ∧
      (∑' createdClass, createdTerm createdClass) =
        ∑' pairClass, pairTerm pairClass :=
  definition510Equation526PhysicalPairTerm_summable_and_tsum_eq_of_injective
    two_le_Lambda createdTerm pairTerm createdSummable hinjective
    (definition510Equation526PhysicalSplitClassTermCompatibility_forwardMap
      two_le_Lambda createdTerm pairTerm compatible)
    off_range_zero

end

end Boltzmann.HardSphere
