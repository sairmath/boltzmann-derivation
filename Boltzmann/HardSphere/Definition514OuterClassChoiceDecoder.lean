module

public import Boltzmann.HardSphere.Definition514MarkedComponentInverseAssembly

/-!
# The actual outer marked-quotient class-choice decoder

The independent component classes in Proposition 5.16, (5.61)--(5.64),
printed pp. 52--53 of the locked paper, retain the previous-label marking
and index discarded components by their literal root labels.  The existing
forward construction lands in that independent carrier, not in an
ambient-coherent image subtype.

Here the entire dependent class-choice structure is proved invariant under
an actual marked isomorphism.  The retained root set and retained marked
class use their existing invariance theorems; the discarded class family
uses the fixed literal-label reader.  Equal natural labels, with their
transported complement-membership proofs, identify the dependent indices.
The eligibility and root-set certificates remain the original proof fields.

This gives a genuine quotient lift from the original outer marked class.
It does not assert an inverse, injectivity, an allocation equivalence or
the weighted identity (5.61).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Definition514MarkedExactFAtRootIso

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-- Extensionality for the existing dependent independent-choice carrier.
The two discarded indices have the same literal natural label; only their
membership proofs in the equal root complements can differ. -/
theorem Definition514Equation561IndependentClassChoice.ext_of_literal_singleClasses
    {first second : Definition514Equation561IndependentClassChoice parameters ell Q}
    (roots : first.retainedRootLabels = second.retainedRootLabels)
    (retained : first.retainedClass = second.retainedClass)
    (singles : ∀ (label : ℕ)
      (firstMem : label ∈ Q \ first.retainedRootLabels)
      (secondMem : label ∈ Q \ second.retainedRootLabels),
      first.singleClasses ⟨label, firstMem⟩ =
        second.singleClasses ⟨label, secondMem⟩) :
    first = second := by
  rcases first with
    ⟨firstRoots, _firstSubset, firstClass, _firstClassRoots, _firstEligible, firstSingles⟩
  rcases second with
    ⟨secondRoots, _secondSubset, secondClass, _secondClassRoots, _secondEligible, secondSingles⟩
  dsimp only at roots retained singles
  cases roots
  cases retained
  have equal : firstSingles = secondSingles := by
    funext label
    exact singles label.1 label.2 label.2
  subst secondSingles
  rfl

/-- The actual complete forward class choice is unchanged by simultaneous
marked relabeling, including its dependent literal-root class family. -/
theorem definition514Equation561ForwardClassChoice_eq_of_markedIso
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    definition514Equation561ForwardClassChoice source =
      definition514Equation561ForwardClassChoice target := by
  apply Definition514Equation561IndependentClassChoice.ext_of_literal_singleClasses
  · exact iso.canonicalRetainedRootLabels_eq
  · exact iso.canonicalRetainedAnyRootMarkedExactFClass_eq
  · intro label sourceMem targetMem
    have sourceSingle : label ∈ definition514CanonicalSingleRootLabelSet source := by
      rw [canonicalSingleRootLabelSet_eq_sdiff]
      exact sourceMem
    have targetSingle : label ∈ definition514CanonicalSingleRootLabelSet target := by
      rw [canonicalSingleRootLabelSet_eq_sdiff]
      exact targetMem
    have classes :
        canonicalSingleClassByRootLabel source ⟨label, sourceSingle⟩ =
          canonicalSingleClassByRootLabel target ⟨label, targetSingle⟩ := by
      simpa only [canonicalSingleClassAtRootLabel, dite_eq_left sourceSingle,
        dite_eq_left targetSingle, Option.some.injEq] using
        (iso.canonicalSingleClassAtRootLabel_natural label).symm
    exact classes

/-- The actual independent class choice decoded from an outer marked
quotient class, with no chosen representative or coherence premise. -/
def definition514Equation561MarkedClassChoiceDecoder
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ) :
    Definition514MarkedExactFAtRootClass parameters ell Q →
      Definition514Equation561IndependentClassChoice parameters ell Q :=
  Quotient.lift definition514Equation561ForwardClassChoice (by
    intro source target equivalent
    obtain ⟨iso⟩ := equivalent
    exact definition514Equation561ForwardClassChoice_eq_of_markedIso iso)

/-- Reading the quotient decoder at an actual marked representative gives
the original complete forward class choice literally. -/
@[simp]
theorem definition514Equation561MarkedClassChoiceDecoder_mk
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    definition514Equation561MarkedClassChoiceDecoder parameters ell Q
        (definition514MarkedExactFAtRootClass parameters ell Q marked) =
      definition514Equation561ForwardClassChoice marked :=
  rfl

end

end Boltzmann.HardSphere
