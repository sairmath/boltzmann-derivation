module

public import Boltzmann.Estimates.Section6ActualErrorAtomLowerBound
public import Boltzmann.HardSphere.Section5ActualFirstErrorWholeBound

/-!
# Count only the attained full sources of the actual first error

The original first-error target fiber also admits nonfull representatives.
Its existing whole-Q weight is zero outside the actual full-source image.
We retain that same weight and selected representative, embed each attained
class with empty initial gain into the accepted bounded-error count, and
group only its actual integral values by the original atom count and rho.

No physical input, initial forest, target integral, or exceptional threshold
is changed. In particular, this finite grouping supplies neither a whole-Q
rate nor a Proposition 6.2 conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6FirstErrorAttainedIntegralGrouping
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualFirstErrorWholeBound
open Section6InitialGainClassEncoding Section6InitialGainClassCounting
open Section6InitialGainCountingBounds Section6ActualErrorAtomLowerBound
open scoped ENNReal BigOperators
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {s : ℕ}
  (first : ell.1 = 1) (rootCap : s ≤ parameters.A ell.1)

private instance targetFintype : Fintype
    (ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s)) :=
  Fintype.ofFinite _

private def decoratedRepresentative
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) :
    InitialGainExactFErrorRootRepresentative (parameters.fParameters ell) (Finset.Icc 1 s) :=
  let M := firstErrorAttainedRepresentative first rootCap target
  let facts := firstErrorAttainedRepresentative_spec first rootCap target
  ⟨InitialGainMolecule.ofMolecule M.1,
    (InitialGainMolecule.ofMolecule_exactIsFErrorRepresentativeBounded
      (parameters.fParameters ell) M.1).mpr M.2,
    facts.2.1, facts.2.2⟩

/-- The SAME attained full representative contributes its original atom
count and corrected physical rho with EMPTY initial gain. No Q is replaced. -/
def firstErrorAttainedProfile
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) : ℕ × ℕ :=
  let M := decoratedRepresentative first rootCap target
  (M.1.molecule.data.incidence.atomCount, M.1.definition71Rho)

/-- The actual first-error profiles retain the original exceptional
threshold `Lambda <= m + 1`, including its one-atom offset. -/
theorem firstErrorAttainedProfile_clusterCap_le_atoms_add_one
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) :
    parameters.Lambda ell.1 ≤ (firstErrorAttainedProfile first rootCap target).1 + 1 :=
  boundedError_clusterCap_le_atomCount_add_one (parameters.fParameters ell)
    (decoratedRepresentative first rootCap target).1
    (decoratedRepresentative first rootCap target).2.1

private def profileClass (profile : ℕ × ℕ)
    (target : ↥(Finset.univ.filter
      (fun target => firstErrorAttainedProfile first rootCap target = profile))) :
    ErrorFixedSizeRhoFiber parameters ell (Finset.Icc 1 s) profile.1 profile.2 := by
  have same := (Finset.mem_filter.mp target.2).2
  refine ⟨Quotient.mk _ (decoratedRepresentative first rootCap target.1),
    decoratedRepresentative first rootCap target.1, rfl, ?_, ?_⟩
  · exact congrArg Prod.fst same
  · exact congrArg Prod.snd same

private theorem profileClass_injective (profile : ℕ × ℕ) :
    Function.Injective (profileClass first rootCap profile) := by
  intro left right equal
  have classes :
      (Quotient.mk _ (decoratedRepresentative first rootCap left.1) :
        InitialGainExactFErrorRootClass (parameters.fParameters ell) (Finset.Icc 1 s)) =
      Quotient.mk _ (decoratedRepresentative first rootCap right.1) :=
    congrArg (fun fiber : ErrorFixedSizeRhoFiber parameters ell (Finset.Icc 1 s)
      profile.1 profile.2 => fiber.1) equal
  have equivalent : Nonempty (InitialGainMoleculeIso
      (decoratedRepresentative first rootCap left.1).1
      (decoratedRepresentative first rootCap right.1).1) := Quotient.exact classes
  obtain ⟨iso⟩ := equivalent
  have originals :
      (Quotient.mk _ (firstErrorAttainedRepresentative first rootCap left.1) :
        Quotient (representativeSetoid
          (MoleculeData.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell)))) =
      Quotient.mk _ (firstErrorAttainedRepresentative first rootCap right.1) :=
    Quotient.sound ⟨iso.moleculeIso⟩
  have oldClasses : left.1.1.1 = right.1.1.1 :=
    (firstErrorAttainedRepresentative_spec first rootCap left.1).1.symm.trans
      (originals.trans (firstErrorAttainedRepresentative_spec first rootCap right.1).1)
  exact Subtype.ext (Subtype.ext (Subtype.ext oldClasses))

private theorem profile_card_le
    (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (nonempty : (Finset.Icc 1 s).Nonempty) (rootLogPower : ℕ)
    (labels : ((Finset.Icc 1 s).card : ℝ) ≤ |Real.log parameters.epsilon| ^ rootLogPower)
    (profile : ℕ × ℕ) :
    ((Finset.univ.filter
      (fun target => firstErrorAttainedProfile first rootCap target = profile)).card : ℝ≥0∞) ≤
      ENNReal.ofReal ((3125 * 2 ^ 33 : ℝ) ^ profile.1 *
        |Real.log parameters.epsilon| ^ (countingExponent parameters rootLogPower * profile.2)) := by
  obtain ⟨finite, quantitative⟩ := boundedError_counting parameters dimension small ell
    (Finset.Icc 1 s) nonempty rootLogPower labels profile.1 profile.2
  letI := finite
  have count := Nat.card_le_card_of_injective (profileClass first rootCap profile)
    (profileClass_injective first rootCap profile)
  rw [Nat.card_eq_finsetCard] at count
  have realCount :
      ((Finset.univ.filter
        (fun target => firstErrorAttainedProfile first rootCap target = profile)).card : ℝ) ≤
      (3125 * 2 ^ 33 : ℝ) ^ profile.1 *
        |Real.log parameters.epsilon| ^ (countingExponent parameters rootLogPower * profile.2) :=
    (Nat.cast_le.mpr count).trans quantitative
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal realCount

variable {d : ℕ} (hd : 2 ≤ d) (fA : ApproximateOneParticleDensity d)

private def attainedIntegral
    (target : ↥(firstErrorAttainedTargetImage first rootCap)) : ℝ≥0∞ :=
  ∫⁻ head : Configuration d s,
    firstErrorTargetWholeMajorant first hd parameters.epsilon_positive
      parameters.tau fA rootCap target.1 head

/-- Supremum of the SAME first-error whole integrals in an attained physical
profile. It can be infinite; no measurability or rate is presumed. -/
def firstErrorAttainedFiberIntegralSup (profile : ℕ × ℕ) : ℝ≥0∞ :=
  (Finset.univ.filter
    (fun target => firstErrorAttainedProfile first rootCap target = profile)).sup
      (attainedIntegral first rootCap hd fA)

/-- The original sum over all first-error targets is counted through its actual
attained full representatives, with empty gain and unchanged integral
values. The root-card logarithmic exponent is separate from the actual
root count `s`; the original counting constant and exponent are retained. -/
theorem firstError_integralSum_le_counted_attainedFiberSup
    (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (nonempty : (Finset.Icc 1 s).Nonempty) (rootLogPower : ℕ)
    (labels : ((Finset.Icc 1 s).card : ℝ) ≤ |Real.log parameters.epsilon| ^ rootLogPower) :
    (∑ target : ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s),
      ∫⁻ head : Configuration d s,
        firstErrorTargetWholeMajorant first hd parameters.epsilon_positive
          parameters.tau fA rootCap target head) ≤
      ∑ profile ∈ Finset.univ.image (firstErrorAttainedProfile first rootCap),
        ENNReal.ofReal ((3125 * 2 ^ 33 : ℝ) ^ profile.1 *
          |Real.log parameters.epsilon| ^ (countingExponent parameters rootLogPower * profile.2)) *
            firstErrorAttainedFiberIntegralSup first rootCap hd fA profile := by
  calc
    _ = ∑ target : ↥(firstErrorAttainedTargetImage first rootCap),
        attainedIntegral first rootCap hd fA target :=
      firstErrorTargetWholeIntegral_sum_eq_attained_sum first rootCap hd parameters.epsilon_positive
        parameters.tau fA
    _ = ∑ profile ∈ Finset.univ.image (firstErrorAttainedProfile first rootCap),
        ∑ target ∈ Finset.univ.filter
          (fun target => firstErrorAttainedProfile first rootCap target = profile),
          attainedIntegral first rootCap hd fA target := by
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ)
        (t := Finset.univ.image (firstErrorAttainedProfile first rootCap))
        (g := firstErrorAttainedProfile first rootCap)
        (fun target member => Finset.mem_image.mpr ⟨target, member, rfl⟩)
        (attainedIntegral first rootCap hd fA)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro profile _member
      calc
        _ ≤ ∑ _target ∈ Finset.univ.filter
            (fun target => firstErrorAttainedProfile first rootCap target = profile),
            firstErrorAttainedFiberIntegralSup first rootCap hd fA profile := by
          apply Finset.sum_le_sum
          intro target belongs
          exact Finset.le_sup belongs
        _ = ((Finset.univ.filter
            (fun target => firstErrorAttainedProfile first rootCap target = profile)).card : ℝ≥0∞) *
            firstErrorAttainedFiberIntegralSup first rootCap hd fA profile := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_left
          (profile_card_le first rootCap dimension small nonempty rootLogPower labels profile) _

end
end Boltzmann.Estimates.Section6FirstErrorAttainedIntegralGrouping
