module

public import Boltzmann.HardSphere.Section5Equation561OrderedFiberAction
public import Boltzmann.HardSphere.Definition514CoveredOuterClassEquiv
public import Boltzmann.HardSphere.Definition514IndependentClassChoiceFinite

/-!
# The literal nonconstant combinatorial sums behind (5.61)

Locked source: arXiv:2408.07818v3, Proposition 5.16, equations (5.61)--(5.69),
printed pp. 53--54. All inner permutations, allocations, original nonroot
factorials, retained-root subsets and actual quotient class carriers remain
visible.

These identities are unconditional combinatorial statements. Their left
weights are explicitly products of the decoded component weights; they are
NOT silently identified with the physical equation-(5.42) ambient weight.
That remaining identification must use the actual Penrose component
factorization and the proved particular order-preserving transports. No
orbit is assumed constant, and no equation-(5.61) compatibility hypothesis
is inserted.

At physical layer one the original unrestricted decoder is noninjective.
The all-layer class theorem therefore uses the existing link-covered
carrier. The later-layer theorem uses the entire original marked carrier.
The source-facing physical reassembly results separately prove coverage of
actual physical creation targets and restrictions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical Definition514MarkedExactFAtRootIso
open scoped BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
variable {rhs : Definition514Equation561IndependentRHS parameters ell Q}

/-- Exact ambient-permutation reindexing through the actual finite
assembly and actual allocation encoder, for arbitrary nonconstant weights. -/
theorem section5Equation561ActualNonconstantOrbitSum
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (term : Definition514Equation561AllocationCarrier rhs →
      ∀ part : Definition514Equation561Component rhs.classChoice,
        Definition514Equation561RealizedComponentPermutation realization part → ℝ) :
    let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
    let encode := definition514Equation561ConstructedAmbientAllocatedPermutationEquiv reconstructed
    (∑ permutation : NonrootLinePermutation reconstructed.ambient.molecule.1,
      ∏ part, term (encode permutation).1 part ((encode permutation).2 part)) =
      ∑ allocation : Definition514Equation561AllocationCarrier rhs,
        ∏ part, ∑ permutation, term allocation part permutation := by
  exact definition514Equation561AmbientOrbitSum_eq_sum_allocation_prod_sums
    (definition514Equation561ConstructedAmbientAllocatedPermutationCertificate
      (definition514Equation561ActualPermutationRobustReconstruction realization))
    _ term (fun _ => rfl)

/-- The exact multinomial allocation multiplicity cancels the original
ambient nonroot factorial, leaving the original factorial in EACH
nonconstant component orbit. No scalar or constant-orbit shortcut is used. -/
theorem section5Equation561ActualNonconstantOrbitAverage
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (term : ∀ part : Definition514Equation561Component rhs.classChoice,
      Definition514Equation561RealizedComponentPermutation realization part → ℝ) :
    let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
    let encode := definition514Equation561ConstructedAmbientAllocatedPermutationEquiv reconstructed
    (∑ permutation : NonrootLinePermutation reconstructed.ambient.molecule.1,
      ∏ part, term part ((encode permutation).2 part)) /
        (reconstructed.ambient.molecule.1.data.layers.nonrootLineNumber.factorial : ℝ) =
      ∏ part,
        (∑ permutation, term part permutation) /
          ((definition514Equation561RealizedMarkedComponent realization part
            ).molecule.1.data.layers.nonrootLineNumber.factorial : ℝ) := by
  let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
  let encode := definition514Equation561ConstructedAmbientAllocatedPermutationEquiv reconstructed
  have count :
      reconstructed.ambient.molecule.1.data.layers.nonrootLineNumber =
        rhs.ambientNonrootLabels.card :=
    (LineLabeling.card_nonrootLabelSet reconstructed.ambient.molecule.1.labels
      reconstructed.ambient.molecule.1.data.layers).symm.trans
      (congrArg Finset.card reconstructed.ambientNonrootLabels_eq)
  have reindex := definition514Equation561AmbientOrbitSum_eq_allocationComponentOrbitSum
    (definition514Equation561ConstructedAmbientAllocatedPermutationCertificate reconstructed)
    (fun permutation => ∏ part, term part ((encode permutation).2 part))
    (fun _ => term) (fun _ => rfl)
  change (∑ permutation : NonrootLinePermutation reconstructed.ambient.molecule.1,
      ∏ part, term part ((encode permutation).2 part)) /
        (reconstructed.ambient.molecule.1.data.layers.nonrootLineNumber.factorial : ℝ) = _
  rw [reindex, count]
  calc
    definition514Equation561AllocationComponentOrbitSum realization (fun _ => term) /
        (rhs.ambientNonrootLabels.card.factorial : ℝ) =
      definition514Equation561ComponentOrbitProductAverage realization term :=
      definition514Equation561AllocationComponentOrbitAverage_independent_eq realization term
    _ = ∏ part, (∑ permutation, term part permutation) /
        ((realization.componentBlocks part).card.factorial : ℝ) :=
      definition514Equation561ComponentOrbitProductAverage_eq_prod_average realization term
    _ = _ := by
      apply Finset.prod_congr rfl
      intro part _
      rw [definition514Equation561RealizedComponent_nonrootLineNumber_eq_blockCard]

/-- Literal separation of the original covered marked-class sum into the
retained-root-subset sum and independent class sums. Finiteness supplies
summability; the weights may vary with every component class. -/
theorem section5Equation561CoveredDecodedClassSum
    (retainedWeight : ∀ H : Finset ℕ,
      {retained : Definition514AnyRootMarkedExactFClass parameters ell //
        definition514AnyRootMarkedExactFClassRootLabels parameters ell retained = H ∧
          Definition514Equation561RetainedClassEligible parameters ell retained} → ℝ)
    (singleWeight : {root : ℕ // root ∈ Q} → Definition511T parameters ell → ℝ) :
    let weight := fun choice : Definition514Equation561IndependentClassChoice parameters ell Q =>
      retainedWeight choice.retainedRootLabels
        ⟨choice.retainedClass, choice.retainedClass_rootLabels, choice.retainedClass_eligible⟩ *
      ∏ root : Definition514Equation561DiscardedRoot choice,
        singleWeight ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩ (choice.singleClasses root)
    Summable (fun markedClass : Definition514CoveredMarkedExactFAtRootClass parameters ell Q =>
      weight (definition514Equation561MarkedClassChoiceDecoder parameters ell Q markedClass.1)) ∧
    (∑' markedClass : Definition514CoveredMarkedExactFAtRootClass parameters ell Q,
      weight (definition514Equation561MarkedClassChoiceDecoder parameters ell Q markedClass.1)) =
      ∑' H : {H : Finset ℕ // H ⊆ Q},
        (∑' retained, retainedWeight H.1 retained) *
          ∏ root : {root : ℕ // root ∈ Q \ H.1},
            ∑' single : Definition511T parameters ell,
              singleWeight ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩ single := by
  let weight := fun choice : Definition514Equation561IndependentClassChoice parameters ell Q =>
    retainedWeight choice.retainedRootLabels
      ⟨choice.retainedClass, choice.retainedClass_rootLabels, choice.retainedClass_eligible⟩ *
    ∏ root : Definition514Equation561DiscardedRoot choice,
      singleWeight ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩ (choice.singleClasses root)
  constructor
  · letI : Finite (Definition514MarkedExactFAtRootClass parameters ell Q) :=
      definition514MarkedExactFAtRootClass_finite
    exact Summable.of_finite
  · exact ((definition514Equation561CoveredMarkedClassChoiceEquiv parameters ell Q).tsum_eq
      weight).trans (definition514Equation561IndependentClassChoice_tsum_factorization
        retainedWeight singleWeight)

/-- The same literal sum identity on the ENTIRE original marked-class
carrier away from layer one, with no covered/image replacement carrier. -/
theorem section5Equation561OriginalDecodedClassSumOfLaterLayer
    (later : ell ≠ 1)
    (retainedWeight : ∀ H : Finset ℕ,
      {retained : Definition514AnyRootMarkedExactFClass parameters ell //
        definition514AnyRootMarkedExactFClassRootLabels parameters ell retained = H ∧
          Definition514Equation561RetainedClassEligible parameters ell retained} → ℝ)
    (singleWeight : {root : ℕ // root ∈ Q} → Definition511T parameters ell → ℝ) :
    let weight := fun choice : Definition514Equation561IndependentClassChoice parameters ell Q =>
      retainedWeight choice.retainedRootLabels
        ⟨choice.retainedClass, choice.retainedClass_rootLabels, choice.retainedClass_eligible⟩ *
      ∏ root : Definition514Equation561DiscardedRoot choice,
        singleWeight ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩ (choice.singleClasses root)
    Summable (fun markedClass : Definition514MarkedExactFAtRootClass parameters ell Q =>
      weight (definition514Equation561MarkedClassChoiceDecoder parameters ell Q markedClass)) ∧
    (∑' markedClass : Definition514MarkedExactFAtRootClass parameters ell Q,
      weight (definition514Equation561MarkedClassChoiceDecoder parameters ell Q markedClass)) =
      ∑' H : {H : Finset ℕ // H ⊆ Q},
        (∑' retained, retainedWeight H.1 retained) *
          ∏ root : {root : ℕ // root ∈ Q \ H.1},
            ∑' single : Definition511T parameters ell,
              singleWeight ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩ single := by
  let weight := fun choice : Definition514Equation561IndependentClassChoice parameters ell Q =>
    retainedWeight choice.retainedRootLabels
      ⟨choice.retainedClass, choice.retainedClass_rootLabels, choice.retainedClass_eligible⟩ *
    ∏ root : Definition514Equation561DiscardedRoot choice,
      singleWeight ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩ (choice.singleClasses root)
  constructor
  · letI : Finite (Definition514MarkedExactFAtRootClass parameters ell Q) :=
      definition514MarkedExactFAtRootClass_finite
    exact Summable.of_finite
  · exact ((definition514Equation561MarkedClassChoiceEquivOfLayerNeOne
      parameters ell Q later).tsum_eq weight).trans
      (definition514Equation561IndependentClassChoice_tsum_factorization retainedWeight singleWeight)

end

end Boltzmann.HardSphere
