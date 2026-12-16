module

public import Boltzmann.HardSphere.Definition514IndependentClassChoiceRealization
public import Boltzmann.HardSphere.Definition514OuterClassChoiceDecoder
public import Boltzmann.HardSphere.Definition514ActualPermutationRobustReconstruction

/-!
# A constructed section of the outer marked-class decoder

The component correspondence preceding (5.58) and used in (5.61), printed
pp. 52--53 of the locked paper, must range over independent retained and
single classes, not a forward-image carrier. Every such existing class
choice now supplies an actual normalized allocation, representative
realization and exact finite assembly. The constructed component recovery
proves that decoding its marked quotient returns the original choice.

This is a right inverse and surjectivity theorem. It does not assert
injectivity, independence of the chosen assembly as an inverse quotient
map, the label-average identity, pointwise Penrose factorization, or the
full Proposition 5.16. Display order equality is not required.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Definition514MarkedExactFAtRootIso

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

private theorem actualAssembly_forwardClassChoice_eq
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    definition514Equation561ForwardClassChoice
        (definition514Equation561ActualPermutationRobustReconstruction realization).ambient =
      rhs.classChoice := by
  let recovered := definition514Equation561ActualPermutationRobustReconstruction realization
  apply Definition514Equation561IndependentClassChoice.ext_of_literal_singleClasses
    recovered.retainedRootLabels_recovered recovered.retainedClass_recovered
  intro label firstMem secondMem
  let root := (definition514Equation561ForwardDiscardedRootEquiv
    recovered.ambient).symm ⟨label, firstMem⟩
  have forward : definition514Equation561ForwardDiscardedRootEquiv
      recovered.ambient root = ⟨label, firstMem⟩ :=
    (definition514Equation561ForwardDiscardedRootEquiv
      recovered.ambient).apply_symm_apply ⟨label, firstMem⟩
  have decoded : recovered.discardedRootEquiv root = ⟨label, secondMem⟩ := by
    apply Subtype.ext
    exact (recovered.discardedRootEquiv_label root).trans
      ((definition514Equation561ForwardDiscardedRootEquiv_apply_val
        recovered.ambient root).symm.trans (congrArg Subtype.val forward))
  calc
    (definition514Equation561ForwardClassChoice recovered.ambient).singleClasses
        ⟨label, firstMem⟩ =
        definition514CanonicalSingleDefinition511TClass recovered.ambient root :=
      (congrArg (definition514Equation561ForwardClassChoice
        recovered.ambient).singleClasses forward).symm.trans
          (definition514Equation561ForwardClassChoice_singleClass recovered.ambient root)
    _ = rhs.classChoice.singleClasses (recovered.discardedRootEquiv root) :=
      recovered.singleClass_recovered root
    _ = rhs.classChoice.singleClasses ⟨label, secondMem⟩ :=
      congrArg rhs.classChoice.singleClasses decoded

/-- A genuine ambient marked class constructed from any independent class
choice, using its actual normalized allocation and finite exact assembly. -/
def definition514Equation561MarkedClassChoiceSection
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q) :
    Definition514MarkedExactFAtRootClass parameters ell Q :=
  definition514MarkedExactFAtRootClass parameters ell Q
    (definition514Equation561ActualPermutationRobustReconstruction
      (definition514Equation561IndependentRHSRealizationOf
        (definition514Equation561IndependentRHSOfClassChoice choice))).ambient

/-- Decoding the constructed ambient marked class returns the complete
original dependent class choice, with singles indexed by their literal roots. -/
theorem definition514Equation561MarkedClassChoiceSection_rightInverse :
    Function.RightInverse
      (definition514Equation561MarkedClassChoiceSection
        (parameters := parameters) (ell := ell) (Q := Q))
      (definition514Equation561MarkedClassChoiceDecoder parameters ell Q) := by
  intro choice
  change definition514Equation561ForwardClassChoice
      (definition514Equation561ActualPermutationRobustReconstruction
        (definition514Equation561IndependentRHSRealizationOf
          (definition514Equation561IndependentRHSOfClassChoice choice))).ambient = choice
  exact (actualAssembly_forwardClassChoice_eq
    (definition514Equation561IndependentRHSRealizationOf
      (definition514Equation561IndependentRHSOfClassChoice choice))).trans
        (definition514Equation561IndependentRHSOfClassChoice_classChoice choice)

/-- Every independent retained/single class family is attained by the actual
outer marked quotient decoder. No ambient coherence premise is supplied. -/
theorem definition514Equation561MarkedClassChoiceDecoder_surjective :
    Function.Surjective
      (definition514Equation561MarkedClassChoiceDecoder parameters ell Q) :=
  definition514Equation561MarkedClassChoiceSection_rightInverse.surjective

end

end Boltzmann.HardSphere
