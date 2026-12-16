module

public import Boltzmann.HardSphere.Definition514LaterLayerOuterClassEquiv
public import Boltzmann.HardSphere.Definition514AssembledInitialLinkCoverage
public import Boltzmann.HardSphere.Definition514NormalizedIndependentRHSRealization

/-!
# Independence of the actual assembled marked class from its realization

The independent component choices used in Proposition 5.16, printed
pp. 49--54 and especially (5.61)--(5.69), admit actual finite assemblies.
Every realization of the same existing RHS recovers the same complete
dependent class choice. Its original initial links are all internal to
actual canonical slots, by the already proved assembly coverage theorem.

Therefore two such actual assemblies are genuinely marked-isomorphic and
have the same original marked quotient class, including at layer one.
Both coverage obligations are discharged for the actual assemblies; no
coverage premise or later-layer restriction is introduced.

In particular, normalizing all chosen component representatives on the
same canonical RHS gives exactly the marked class of the existing section.
This is a representative-replacement theorem for actual assemblies, not
injectivity on arbitrary first-layer marked molecules or invariance of old
raw Penrose orbit averages. No weighted or operator identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Definition514MarkedExactFAtRootIso

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-- Every existing independent RHS realization recovers the full original
class choice, including its single-class family at the literal root labels. -/
theorem definition514Equation561ActualAssembly_forwardClassChoice_eq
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

/-- The original marked class of the actual assembly is independent of
which realization of the same RHS is used. Both complete initial-link
coverage laws are proved for the displayed assemblies, even at layer one. -/
theorem definition514Equation561ActualAssembly_markedClass_eq
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (first second : Definition514Equation561IndependentRHSRealization rhs) :
    definition514MarkedExactFAtRootClass parameters ell Q
        (definition514Equation561ActualPermutationRobustReconstruction first).ambient =
      definition514MarkedExactFAtRootClass parameters ell Q
        (definition514Equation561ActualPermutationRobustReconstruction second).ambient := by
  apply Quotient.sound
  exact ⟨definition514MarkedIsoOfEqualClassChoiceOfInternalLinkCoverage
    (definition514Equation561ActualPermutationRobustReconstruction first).ambient
    (definition514Equation561ActualPermutationRobustReconstruction second).ambient
    ((definition514Equation561ActualAssembly_forwardClassChoice_eq first).trans
      (definition514Equation561ActualAssembly_forwardClassChoice_eq second).symm)
    (definition514Equation561ActualPermutationRobustReconstruction_links_internal first)
    (definition514Equation561ActualPermutationRobustReconstruction_links_internal second)⟩

/-- Replacing the canonical realization by its fully normalized alternative
preserves precisely the existing section of the independent class choice. -/
theorem definition514Equation561NormalizedAssembly_markedClass_eq_section
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q) :
    definition514MarkedExactFAtRootClass parameters ell Q
        (definition514Equation561ActualPermutationRobustReconstruction
          (definition514Equation561NormalizedIndependentRHSRealization
            (definition514Equation561IndependentRHSRealizationOf
              (definition514Equation561IndependentRHSOfClassChoice choice)))).ambient =
      definition514Equation561MarkedClassChoiceSection choice := by
  exact definition514Equation561ActualAssembly_markedClass_eq
    (definition514Equation561NormalizedIndependentRHSRealization
      (definition514Equation561IndependentRHSRealizationOf
        (definition514Equation561IndependentRHSOfClassChoice choice)))
    (definition514Equation561IndependentRHSRealizationOf
      (definition514Equation561IndependentRHSOfClassChoice choice))

end

end Boltzmann.HardSphere
