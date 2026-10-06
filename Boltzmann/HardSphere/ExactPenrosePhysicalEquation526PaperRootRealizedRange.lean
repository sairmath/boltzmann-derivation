module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525ExtensionalSource
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526ComponentPartitionAssembly

/-!
# Exact paper-root realized range for physical equation (5.26)

The paper fixes the intrinsic root-label set to `[s]`.  On that support, the
physical equation-(5.26) forward map is injective.  It therefore identifies
paper-root created classes exactly with the subtype of strict printed-pair
classes which the map actually realizes.

This range subtype is deliberately not the full broad printed-pair carrier.
No pair-coverage theorem is used or asserted.  The broad carrier remains the
appropriate domain for independently defined printed formulas and for the
regular/error predicates; the subtype below records only the exact structural
image of paper-root created classes.

The equation-(5.17) source is indexed before equation (5.26) by the
paper-facing extensional equation-(5.25) quotient.  This file also restricts
that quotient to the inverse image of the paper-root created support.  Any
existing extensional equation-(5.25) boundary restricts to an equivalence on
these subtypes, and composing it with the realized-range equivalence gives the
exact paper-root source-to-pair carrier correspondence.

Only carrier and equivalence semantics are provided here.  Scalar sums,
operator families, and zero extensions to the broad pair carrier are consumer
layers and are not part of this minimal structural interface.
-/

@[expose] public section

namespace Boltzmann.HardSphere

noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters}
  {s_le_N : s ≤ N}

/-! ## The exact paper-root range of equation (5.26) -/

/-- The strict printed-pair classes actually realized by paper-root created
classes.  Membership is image-defined and does not claim coverage of the
broad printed-pair carrier. -/
abbrev Definition510Equation526PhysicalPaperRootRealizedPairClass
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) (two_le_Lambda : 2 ≤ parameters.Lambda) :=
  Set.range
    (definition510Equation526PhysicalPaperRootForwardMap
      (N := N) (ell := ell) (s := s) (parameters := parameters)
      (s_le_N := s_le_N) two_le_Lambda)

/-- Paper-root created classes are canonically equivalent to the exact range
of their proved injective equation-(5.26) forward map. -/
def definition510Equation526PhysicalPaperRootForwardRangeEquiv
    (two_le_Lambda : 2 ≤ parameters.Lambda) :
    Definition510Equation525PhysicalPaperRootCreatedClass
        N ell s parameters s_le_N ≃
      Definition510Equation526PhysicalPaperRootRealizedPairClass
        N ell s parameters s_le_N two_le_Lambda :=
  Equiv.ofInjective
    (definition510Equation526PhysicalPaperRootForwardMap two_le_Lambda)
    (definition510Equation526PhysicalPaperRootForwardMap_injective
      two_le_Lambda)

/-- The underlying broad pair class of the range equivalence is exactly the
paper-root forward image. -/
@[simp]
theorem definition510Equation526PhysicalPaperRootForwardRangeEquiv_apply_val
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdClass : Definition510Equation525PhysicalPaperRootCreatedClass
      N ell s parameters s_le_N) :
    (definition510Equation526PhysicalPaperRootForwardRangeEquiv
      two_le_Lambda createdClass).1 =
      definition510Equation526PhysicalPaperRootForwardMap
        two_le_Lambda createdClass :=
  rfl

/-- Applying the paper-root forward map to the inverse range representative
recovers the underlying broad pair class. -/
@[simp]
theorem
    definition510Equation526PhysicalPaperRootForwardRangeEquiv_symm_apply_val
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (pairClass : Definition510Equation526PhysicalPaperRootRealizedPairClass
      N ell s parameters s_le_N two_le_Lambda) :
    definition510Equation526PhysicalPaperRootForwardMap two_le_Lambda
        ((definition510Equation526PhysicalPaperRootForwardRangeEquiv
          two_le_Lambda).symm pairClass) =
      pairClass.1 := by
  have equality := congrArg Subtype.val
    ((definition510Equation526PhysicalPaperRootForwardRangeEquiv
      two_le_Lambda).apply_symm_apply pairClass)
  exact equality

/-- The inverse range equivalence sends the explicit image of a paper-root
created class back to that class. -/
@[simp]
theorem definition510Equation526PhysicalPaperRootForwardRangeEquiv_symm_image
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdClass : Definition510Equation525PhysicalPaperRootCreatedClass
      N ell s parameters s_le_N) :
    (definition510Equation526PhysicalPaperRootForwardRangeEquiv
        two_le_Lambda).symm
      (definition510Equation526PhysicalPaperRootForwardRangeEquiv
        two_le_Lambda createdClass) =
      createdClass :=
  (definition510Equation526PhysicalPaperRootForwardRangeEquiv
    two_le_Lambda).symm_apply_apply createdClass

/-! ## Paper-root extensional equation-(5.25) sources -/

/-- An extensional equation-(5.25) source class has paper roots when its
created target has the intrinsic root-label set `[s]`.  Defining the support
as this inverse image makes quotient invariance immediate. -/
def Definition510Equation525PhysicalExtensionalSourceClassHasPaperRoots
    (sourceClass : Definition510Equation525PhysicalExtensionalSourceClass
      N ell s parameters s_le_N) : Prop :=
  Definition510Equation525PhysicalCreatedClassHasPaperRoots
    (definition510Equation525PhysicalForgetExtensionalSourceClass sourceClass)

/-- On a raw representative, the extensional source support agrees exactly
with the previously established paper-root source predicate. -/
@[simp]
theorem
    definition510Equation525PhysicalExtensionalSourceClassHasPaperRoots_mk
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalExtensionalSourceClassHasPaperRoots
        (definition510Equation525PhysicalExtensionalSourceClass source) ↔
      Definition510Equation525PhysicalSourceHasPaperRoots source := by
  unfold Definition510Equation525PhysicalExtensionalSourceClassHasPaperRoots
  rw [definition510Equation525PhysicalForgetExtensionalSourceClass_mk]
  change Definition57RootLabelsAreInitialSegment s source.2.2.1 ↔
    Definition510Equation525PhysicalSourceHasPaperRoots source
  exact
    (definition510Equation525PhysicalSource_hasPaperRoots_iff_target
      source).symm

/-- The exact paper-root subcarrier of the paper-facing extensional
equation-(5.25) source quotient. -/
abbrev Definition510Equation525PhysicalPaperRootExtensionalSourceClass
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) :=
  {sourceClass : Definition510Equation525PhysicalExtensionalSourceClass
      N ell s parameters s_le_N //
    Definition510Equation525PhysicalExtensionalSourceClassHasPaperRoots
      sourceClass}

/-- Every extensional equation-(5.25) boundary restricts to the paper-root
source and created subcarriers. -/
def definition510Equation525PhysicalPaperRootExtensionalEquiv
    (boundary : Definition510Equation525PhysicalExtensionalBijectionBoundary
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalPaperRootExtensionalSourceClass
        N ell s parameters s_le_N ≃
      Definition510Equation525PhysicalPaperRootCreatedClass
        N ell s parameters s_le_N where
  toFun sourceClass :=
    ⟨boundary.equiv sourceClass.1, by
      change Definition510Equation525PhysicalCreatedClassHasPaperRoots
        (definition510Equation525PhysicalForgetExtensionalSourceClass
          sourceClass.1)
      exact sourceClass.2⟩
  invFun createdClass :=
    ⟨boundary.equiv.symm createdClass.1, by
      change Definition510Equation525PhysicalCreatedClassHasPaperRoots
        (definition510Equation525PhysicalForgetExtensionalSourceClass
          (boundary.equiv.symm createdClass.1))
      rw [boundary.recoveredCreatedClass_eq]
      exact createdClass.2⟩
  left_inv sourceClass := by
    apply Subtype.ext
    exact boundary.equiv.symm_apply_apply sourceClass.1
  right_inv createdClass := by
    apply Subtype.ext
    exact boundary.equiv.apply_symm_apply createdClass.1

/-- The underlying created class of the restricted equation-(5.25)
equivalence is the ordinary extensional forgetful image. -/
@[simp]
theorem definition510Equation525PhysicalPaperRootExtensionalEquiv_apply_val
    (boundary : Definition510Equation525PhysicalExtensionalBijectionBoundary
      N ell s parameters s_le_N)
    (sourceClass :
      Definition510Equation525PhysicalPaperRootExtensionalSourceClass
        N ell s parameters s_le_N) :
    (definition510Equation525PhysicalPaperRootExtensionalEquiv
      boundary sourceClass).1 =
      definition510Equation525PhysicalForgetExtensionalSourceClass
        sourceClass.1 :=
  rfl

/-- Forgetting the inverse restricted equation-(5.25) source recovers the
underlying paper-root created class. -/
@[simp]
theorem
    definition510Equation525PhysicalPaperRootExtensionalEquiv_symm_apply_forget
    (boundary : Definition510Equation525PhysicalExtensionalBijectionBoundary
      N ell s parameters s_le_N)
    (createdClass : Definition510Equation525PhysicalPaperRootCreatedClass
      N ell s parameters s_le_N) :
    definition510Equation525PhysicalForgetExtensionalSourceClass
        ((definition510Equation525PhysicalPaperRootExtensionalEquiv
          boundary).symm createdClass).1 =
      createdClass.1 := by
  change definition510Equation525PhysicalForgetExtensionalSourceClass
      (boundary.equiv.symm createdClass.1) = createdClass.1
  exact boundary.recoveredCreatedClass_eq createdClass.1

/-! ## Exact paper-root source-to-range carrier -/

/-- The paper-root equation-(5.17) structural source carrier is equivalent
to the exact equation-(5.26) realized pair range: first forget the extensional
equation-(5.25) presentation, then apply the paper-root forward map. -/
def definition510Equation517PhysicalPaperRootSourceRealizedPairEquiv
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (boundary : Definition510Equation525PhysicalExtensionalBijectionBoundary
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalPaperRootExtensionalSourceClass
        N ell s parameters s_le_N ≃
      Definition510Equation526PhysicalPaperRootRealizedPairClass
        N ell s parameters s_le_N two_le_Lambda :=
  (definition510Equation525PhysicalPaperRootExtensionalEquiv boundary).trans
    (definition510Equation526PhysicalPaperRootForwardRangeEquiv
      two_le_Lambda)

/-- The underlying broad pair of the composite source equivalence is exactly
the paper-root forward image of the extensional forgetful target. -/
@[simp]
theorem
    definition510Equation517PhysicalPaperRootSourceRealizedPairEquiv_apply_val
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (boundary : Definition510Equation525PhysicalExtensionalBijectionBoundary
      N ell s parameters s_le_N)
    (sourceClass :
      Definition510Equation525PhysicalPaperRootExtensionalSourceClass
        N ell s parameters s_le_N) :
    (definition510Equation517PhysicalPaperRootSourceRealizedPairEquiv
      two_le_Lambda boundary sourceClass).1 =
      definition510Equation526PhysicalPaperRootForwardMap two_le_Lambda
        ⟨definition510Equation525PhysicalForgetExtensionalSourceClass
            sourceClass.1,
          sourceClass.2⟩ :=
  rfl

/-- Forgetting the inverse composite source representative recovers the
paper-root created class corresponding to the realized pair. -/
@[simp]
theorem
    definition510Equation517PhysicalPaperRootSourceRealizedPairEquiv_symm_apply_forget
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (boundary : Definition510Equation525PhysicalExtensionalBijectionBoundary
      N ell s parameters s_le_N)
    (pairClass : Definition510Equation526PhysicalPaperRootRealizedPairClass
      N ell s parameters s_le_N two_le_Lambda) :
    definition510Equation525PhysicalForgetExtensionalSourceClass
        ((definition510Equation517PhysicalPaperRootSourceRealizedPairEquiv
          two_le_Lambda boundary).symm pairClass).1 =
      ((definition510Equation526PhysicalPaperRootForwardRangeEquiv
        two_le_Lambda).symm pairClass).1 := by
  change definition510Equation525PhysicalForgetExtensionalSourceClass
      (boundary.equiv.symm
        ((definition510Equation526PhysicalPaperRootForwardRangeEquiv
          two_le_Lambda).symm pairClass).1) = _
  exact boundary.recoveredCreatedClass_eq _

end

end Boltzmann.HardSphere
