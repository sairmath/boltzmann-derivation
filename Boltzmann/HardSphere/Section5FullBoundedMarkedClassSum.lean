module

public import Boltzmann.HardSphere.Section5FullBoundedMarkedSupport
public import Boltzmann.HardSphere.Definition514MarkedOrbitSumNaturalityLocal

/-!
# The full-bounded weights on the original marked class carrier

Arbitrary-root normalization gives equivalent marked molecules the same
literal label set. Full-bounded membership is consequently invariant on
normalized representatives. Inside that domain, the proved pair-local
equation (5.15) identifies the actual orbit averages; outside it, both are
zero. This constructs the weight on the original marked quotient without a
global equation-(5.15) premise on all one-layer molecules or an integrability
premise for quotient descent.

The final equality retains the original class sum and proves that its
absolute weights are supported on full classes. It introduces no claim that
the physical recurrence has already been identified with this family, no
iteration formula, and no equality with the multi-layer exact-F sum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped BigOperators
noncomputable section

variable {d N layer : ℕ} {caps : Definition57Parameters} {Q : Finset ℕ}

private theorem orbitAverage_zero_of_outside
    (penrose : Definition57SubdomainCarrierExactPenroseFamily d
      (definition57FullBoundedEmbedding N layer))
    (marked : Definition514MarkedExactFAtRoot caps layer Q)
    (outside : ¬ Definition57IsFullBounded N (definition514MarkedOneLayerMolecule marked))
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542OrbitAverage (definition57FullBoundedPenroseExtend penrose)
      marked epsilon fA cumulant z = 0 := by
  unfold definition514MarkedEquation542OrbitAverage definition514MarkedEquation542OrbitSum
  have zero : ∀ permutation : NonrootLinePermutation marked.molecule.1,
      definition514MarkedEquation542UncheckedPenroseWeight
        (definition57FullBoundedPenroseExtend penrose)
        (definition514MarkedRelabelByNonrootPermutation marked permutation) epsilon fA
        (cumulant.value
          (definition514MarkedRelabelByNonrootPermutation marked permutation).previousLabels) z = 0 := by
    intro permutation
    apply definition514_fullBounded_weight_zero_of_outside
    intro inside
    apply outside
    refine ⟨?_, inside.2⟩
    have bounded := inside.1
    change (marked.molecule.1.relabelByNonrootPermutation permutation).labels.labelSet ⊆
      Finset.Icc 1 N at bounded
    rw [labelSet_relabelByNonrootPermutation] at bounded
    exact bounded
  simp only [zero, Finset.sum_const_zero, zero_div]

private theorem normalized_fullBounded_iff
    {source target : Definition514MarkedExactFAtRoot caps layer Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (sourceNormalized : Definition514QNormalizedLabelSet source)
    (targetNormalized : Definition514QNormalizedLabelSet target) :
    Definition57IsFullBounded N (definition514MarkedOneLayerMolecule target) ↔
      Definition57IsFullBounded N (definition514MarkedOneLayerMolecule source) := by
  have labels : target.molecule.1.labels.labelSet = source.molecule.1.labels.labelSet := by
    rw [targetNormalized, sourceNormalized, iso.moleculeIso.dataIso.nonrootLineNumber_eq]
  change (target.molecule.1.labels.labelSet ⊆ Finset.Icc 1 N ∧ target.molecule.1.data.IsFull) ↔
    (source.molecule.1.labels.labelSet ⊆ Finset.Icc 1 N ∧ source.molecule.1.data.IsFull)
  rw [labels, iso.moleculeIso.dataIso.isFull_iff]

/-- Actual normalized weights descend through the original marked relation
using only equation (5.15) on its full-bounded domain. Unsupported normalized
representatives are handled by their proved zero weights. -/
theorem section5FullBounded_normalizedOrbitAverage_eq_of_iso
    {source target : Definition514MarkedExactFAtRoot caps layer Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (penrose : Definition57SubdomainCarrierExactPenroseFamily d
      (definition57FullBoundedEmbedding N layer))
    (h515 : Definition57FullBoundedEquation515CarrierExact d N layer penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542NormalizedOrbitAverage
      (definition57FullBoundedPenroseExtend penrose) target epsilon fA cumulant z =
    definition514MarkedEquation542NormalizedOrbitAverage
      (definition57FullBoundedPenroseExtend penrose) source epsilon fA cumulant z := by
  let source' := definition514QNormalizedMarkedExactFAtRoot source
  let target' := definition514QNormalizedMarkedExactFAtRoot target
  have sourceNormalized := definition514QNormalizedMarkedExactFAtRoot_isNormalized source
  have targetNormalized := definition514QNormalizedMarkedExactFAtRoot_isNormalized target
  have membership := normalized_fullBounded_iff (N := N) iso.qNormalizedIso
    sourceNormalized targetNormalized
  change definition514MarkedEquation542OrbitAverage _ target' _ _ _ _ =
    definition514MarkedEquation542OrbitAverage _ source' _ _ _ _
  by_cases inside : Definition57IsFullBounded N (definition514MarkedOneLayerMolecule source')
  · exact definition514MarkedEquation542OrbitAverage_eq_of_normalized_iso_ofFullBounded
      iso.qNormalizedIso sourceNormalized targetNormalized h515 inside (membership.mpr inside)
      epsilon fA cumulant z
  · rw [orbitAverage_zero_of_outside penrose source' inside,
      orbitAverage_zero_of_outside penrose target' (fun h => inside (membership.mp h))]

/-- The actual full-bounded orbit weight on every original marked class,
including classes outside its support. The original quotient is unchanged. -/
def section5FullBoundedMarkedClassWeight
    (caps : Definition57Parameters) (layer : ℕ) (Q : Finset ℕ)
    (penrose : Definition57SubdomainCarrierExactPenroseFamily d
      (definition57FullBoundedEmbedding N layer))
    (h515 : Definition57FullBoundedEquation515CarrierExact d N layer penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d) :
    Definition514MarkedExactFAtRootClass caps layer Q →
      Definition514RootLabelConfiguration d Q → ℝ :=
  Quotient.lift
    (fun marked => definition514MarkedEquation542NormalizedOrbitAverage
      (definition57FullBoundedPenroseExtend penrose) marked epsilon fA cumulant)
    (by
      rintro source target ⟨iso⟩
      funext z
      exact (section5FullBounded_normalizedOrbitAverage_eq_of_iso
        iso penrose h515 epsilon fA cumulant z).symm)

/-- Readback retains the same canonical normalization, literal marked set,
non-root integral and factorial orbit denominator. -/
@[simp] theorem section5FullBoundedMarkedClassWeight_mk
    (penrose : Definition57SubdomainCarrierExactPenroseFamily d
      (definition57FullBoundedEmbedding N layer))
    (h515 : Definition57FullBoundedEquation515CarrierExact d N layer penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (marked : Definition514MarkedExactFAtRoot caps layer Q) :
    section5FullBoundedMarkedClassWeight caps layer Q penrose h515 epsilon fA cumulant
      (definition514MarkedExactFAtRootClass caps layer Q marked) =
    definition514MarkedEquation542NormalizedOrbitAverage
      (definition57FullBoundedPenroseExtend penrose) marked epsilon fA cumulant := rfl

/-- Fullness is well-defined on the existing marked quotient by the actual
incidence isomorphism. It is a support predicate, not a replacement carrier. -/
def section5MarkedClassIsFull : Definition514MarkedExactFAtRootClass caps layer Q → Prop :=
  Quotient.lift (fun marked => marked.molecule.1.data.IsFull)
    (by
      rintro source target ⟨iso⟩
      exact propext iso.moleculeIso.dataIso.isFull_iff.symm)

/-- Non-full original classes have zero actual weight after quotient descent. -/
theorem section5FullBoundedMarkedClassWeight_zero_of_not_full
    (penrose : Definition57SubdomainCarrierExactPenroseFamily d
      (definition57FullBoundedEmbedding N layer))
    (h515 : Definition57FullBoundedEquation515CarrierExact d N layer penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (c : Definition514MarkedExactFAtRootClass caps layer Q)
    (notFull : ¬ section5MarkedClassIsFull c)
    (z : Definition514RootLabelConfiguration d Q) :
    section5FullBoundedMarkedClassWeight caps layer Q penrose h515 epsilon fA cumulant c z = 0 := by
  induction c using Quotient.inductionOn with
  | h marked =>
      exact definition514_fullBounded_orbitAverage_zero_of_not_full penrose
        (definition514QNormalizedMarkedExactFAtRoot marked) notFull epsilon fA cumulant z

/-- The extended nonnegative absolute sum on the original marked classes
equals its full-support subsum, even when infinite. There is no factorial
adjustment, assumed gluing injectivity, or real-series fallback value. -/
theorem section5FullBoundedMarkedClassWeight_absolute_tsum_full_support
    (penrose : Definition57SubdomainCarrierExactPenroseFamily d
      (definition57FullBoundedEmbedding N layer))
    (h515 : Definition57FullBoundedEquation515CarrierExact d N layer penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q) :
    (∑' c : {c : Definition514MarkedExactFAtRootClass caps layer Q // section5MarkedClassIsFull c},
      ENNReal.ofReal |section5FullBoundedMarkedClassWeight caps layer Q penrose h515 epsilon fA cumulant c.1 z|) =
    ∑' c : Definition514MarkedExactFAtRootClass caps layer Q,
      ENNReal.ofReal |section5FullBoundedMarkedClassWeight caps layer Q penrose h515 epsilon fA cumulant c z| := by
  apply tsum_subtype_eq_of_support_subset
    (f := fun c : Definition514MarkedExactFAtRootClass caps layer Q =>
      ENNReal.ofReal |section5FullBoundedMarkedClassWeight caps layer Q penrose h515 epsilon fA cumulant c z|)
    (s := {c | section5MarkedClassIsFull c})
  intro c nonzero
  by_contra outside
  apply nonzero
  change ENNReal.ofReal |section5FullBoundedMarkedClassWeight caps layer Q
    penrose h515 epsilon fA cumulant c z| = 0
  rw [section5FullBoundedMarkedClassWeight_zero_of_not_full
    penrose h515 epsilon fA cumulant c outside z, abs_zero, ENNReal.ofReal_zero]

end
end Boltzmann.HardSphere
