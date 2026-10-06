module

public import Boltzmann.HardSphere.Definition514MarkedClassFinite
public import Boltzmann.HardSphere.Definition514IndependentClassChoiceSigmaEquiv
public import Boltzmann.HardSphere.Definition514AnyRootMarkedClassFiberEquiv
public import Boltzmann.HardSphere.Definition514SummableFlowFactorization

/-!
# Finiteness and separation of the original independent class choices

Proposition 5.16, printed pp. 52--54, (5.61)--(5.69), has a finite root
subset, a qualified marked retained class at those literal roots, and one
original single-root class for each discarded root. The existing exact
Sigma/Pi equivalence and the original marked fixed-root quotient's finiteness
prove that this entire original independent-choice carrier is finite.

Thus real weights on that carrier are genuinely summable. For weights that
are explicitly a retained factor times the independent single factors,
the sum separates without an additional convergence premise. Retained
eligibility is the original existential predicate, not a substituted
condition. No physical Penrose compatibility, raw-weight invariance or
first-layer decoder injectivity follows from this finite class algebra.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Definition514MarkedExactFAtRootIso
open scoped BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

private theorem rootSubsets_finite (roots : Finset ℕ) :
    Finite {H : Finset ℕ // H ⊆ roots} := by
  let embed : {H : Finset ℕ // H ⊆ roots} →
      {H : Finset ℕ // H ∈ roots.powerset} :=
    fun H => ⟨H.1, Finset.mem_powerset.mpr H.2⟩
  exact Finite.of_injective embed (by
    intro first second equal
    exact Subtype.ext (congrArg
      (fun value : {H : Finset ℕ // H ∈ roots.powerset} => value.1) equal))

/-- The exact eligible root-H fiber is finite because its genuine fixed-H
marked quotient is finite; qualification is not weakened or dropped. -/
theorem definition514Equation561EligibleRetainedClass_finite (H : Finset ℕ) :
    Finite {retained : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell retained = H ∧
        Definition514Equation561RetainedClassEligible parameters ell retained} := by
  letI : Finite (Definition514MarkedExactFAtRootClass parameters ell H) :=
    definition514MarkedExactFAtRootClass_finite
  letI : Finite {retained : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell retained = H} :=
    Finite.of_equiv _ (definition514AnyRootMarkedExactFClassFiberEquiv
      parameters ell H).symm
  let embed : {retained : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell retained = H ∧
        Definition514Equation561RetainedClassEligible parameters ell retained} →
      {retained : Definition514AnyRootMarkedExactFClass parameters ell //
        definition514AnyRootMarkedExactFClassRootLabels parameters ell retained = H} :=
    fun retained => ⟨retained.1, retained.2.1⟩
  exact Finite.of_injective embed (by
    intro first second equal
    exact Subtype.ext (congrArg
      (fun value : {retained : Definition514AnyRootMarkedExactFClass parameters ell //
        definition514AnyRootMarkedExactFClassRootLabels parameters ell retained = H} =>
          value.1) equal))

/-- The existing independent-choice carrier is finite, including empty
retained root sets and empty families of discarded roots. -/
theorem definition514Equation561IndependentClassChoice_finite :
    Finite (Definition514Equation561IndependentClassChoice parameters ell Q) := by
  letI : Finite {H : Finset ℕ // H ⊆ Q} := rootSubsets_finite Q
  letI (H : {H : Finset ℕ // H ⊆ Q}) :
      Finite {retained : Definition514AnyRootMarkedExactFClass parameters ell //
        definition514AnyRootMarkedExactFClassRootLabels parameters ell retained = H.1 ∧
          Definition514Equation561RetainedClassEligible parameters ell retained} :=
    definition514Equation561EligibleRetainedClass_finite H.1
  letI : Finite (Definition511T parameters ell) := definition511F_finite
  exact Finite.of_equiv _
    (definition514Equation561IndependentClassChoiceSigmaEquiv parameters ell Q).symm

/-- Every real weight on the original independent class-choice carrier is
summable by proved finiteness, not merely assigned a totalized tsum. -/
theorem definition514Equation561IndependentClassChoice_summable
    (weight : Definition514Equation561IndependentClassChoice parameters ell Q → ℝ) :
    Summable weight := by
  letI : Finite (Definition514Equation561IndependentClassChoice parameters ell Q) :=
    definition514Equation561IndependentClassChoice_finite
  exact Summable.of_finite

/-- An explicitly factorized weight on the original independent choices
separates into retained and single class sums. All convergence is derived
from the genuine finite carriers; this does not prove physical factorization. -/
theorem definition514Equation561IndependentClassChoice_tsum_factorization
    (retainedWeight : ∀ H : Finset ℕ,
      {retained : Definition514AnyRootMarkedExactFClass parameters ell //
        definition514AnyRootMarkedExactFClassRootLabels parameters ell retained = H ∧
          Definition514Equation561RetainedClassEligible parameters ell retained} → ℝ)
    (singleWeight : {root : ℕ // root ∈ Q} → Definition511T parameters ell → ℝ) :
    (∑' choice : Definition514Equation561IndependentClassChoice parameters ell Q,
      retainedWeight choice.retainedRootLabels
        ⟨choice.retainedClass, choice.retainedClass_rootLabels,
          choice.retainedClass_eligible⟩ *
      ∏ root : Definition514Equation561DiscardedRoot choice,
        singleWeight ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩
          (choice.singleClasses root)) =
      ∑' H : {H : Finset ℕ // H ⊆ Q},
        (∑' retained, retainedWeight H.1 retained) *
          ∏ root : {root : ℕ // root ∈ Q \ H.1},
            ∑' single : Definition511T parameters ell,
              singleWeight ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩ single := by
  letI : Finite {H : Finset ℕ // H ⊆ Q} := rootSubsets_finite Q
  letI (H : Finset ℕ) :
      Finite {retained : Definition514AnyRootMarkedExactFClass parameters ell //
        definition514AnyRootMarkedExactFClassRootLabels parameters ell retained = H ∧
          Definition514Equation561RetainedClassEligible parameters ell retained} :=
    definition514Equation561EligibleRetainedClass_finite H
  letI : Finite (Definition511T parameters ell) := definition511F_finite
  let Index := Σ H : {H : Finset ℕ // H ⊆ Q},
    Σ _retained : {retained : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell retained = H.1 ∧
        Definition514Equation561RetainedClassEligible parameters ell retained},
      ({root : ℕ // root ∈ Q \ H.1} → Definition511T parameters ell)
  let term : Index → ℝ := fun entry =>
    retainedWeight entry.1.1 entry.2.1 *
      ∏ root : {root : ℕ // root ∈ Q \ entry.1.1},
        singleWeight ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩ (entry.2.2 root)
  have jointSummable : Summable term := Summable.of_finite
  rw [definition514Equation561IndependentClassChoice_tsum_eq_sigma]
  change (∑' entry : Index, term entry) = _
  rw [jointSummable.tsum_sigma]
  apply tsum_congr
  intro H
  rw [(jointSummable.sigma_factor H).tsum_sigma]
  change (∑' retained, ∑' singles : {root : ℕ // root ∈ Q \ H.1} →
      Definition511T parameters ell,
    retainedWeight H.1 retained *
      ∏ root, singleWeight ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩ (singles root)) = _
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right]
  congr 1
  exact definition514PiSummableProductTsum
    (fun (root : {root : ℕ // root ∈ Q \ H.1})
      (single : Definition511T parameters ell) =>
        singleWeight ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩ single)
    (fun _ => Summable.of_finite)

end

end Boltzmann.HardSphere
