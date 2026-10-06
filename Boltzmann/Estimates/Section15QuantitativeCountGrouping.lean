module

public import Boltzmann.Estimates.Section15QuantitativeCountFiber

/-!
# Section 15 count, step S5: grouping a class sum by `(|M|, ρ', κ)`

Locked source: arXiv:2408.07818v3, printed page 178, proof of Proposition
6.3 assuming Proposition 15.1: "With the number of choices for `M` under
control, now fix one `M`". The sum over truncation classes is split by the
page-178 profile `(|M|, ρ', κ)`. Each profile contributes at most its class
count times the largest summand in that profile.

`truncation_classSum_le_counted_fiberSup` applies to any finite index set
which injects into the gain-preserving truncation classes; it is not tied to
one particular sum. Each profile's multiplicity is the explicit bound
`truncationKappa_counting`. The other factor is the finite supremum of the
same summands over that profile. No per-class integral rate, quotient
invariance of any integral, or value outside the indexed classes is used.

Nonclaims: this is not Proposition 6.3, not equation (3.20), not an
integral estimate, and FRONT's carrier is neither used nor asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeCount

open Classical Boltzmann.Molecule
open scoped ENNReal BigOperators

noncomputable section

/-- Split a finite sum by an arbitrary profile: each profile contributes
its multiplicity bound times the largest summand with that profile. -/
theorem sum_le_profileCount_mul_fiberSup {ι α : Type*} [Fintype ι] [DecidableEq α]
    (index : ι → α) (weight : ι → ℝ≥0∞) (bound : α → ℝ≥0∞)
    (count : ∀ profile ∈ Finset.univ.image index,
      ((Finset.univ.filter fun target => index target = profile).card : ℝ≥0∞) ≤
        bound profile) :
    (∑ target, weight target) ≤
      ∑ profile ∈ Finset.univ.image index,
        bound profile * (Finset.univ.filter fun target => index target = profile).sup weight := by
  calc
    (∑ target, weight target) =
        ∑ profile ∈ Finset.univ.image index,
          ∑ target ∈ Finset.univ.filter (fun target => index target = profile), weight target := by
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ) (t := Finset.univ.image index) (g := index)
        (fun target member => Finset.mem_image.mpr ⟨target, member, rfl⟩) weight
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro profile member
      calc
        _ ≤ ∑ _target ∈ Finset.univ.filter (fun target => index target = profile),
            (Finset.univ.filter (fun target => index target = profile)).sup weight :=
          Finset.sum_le_sum (fun _target belongs => Finset.le_sup belongs)
        _ = ((Finset.univ.filter (fun target => index target = profile)).card : ℝ≥0∞) *
            (Finset.univ.filter (fun target => index target = profile)).sup weight := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (count profile member) (by positivity)

/-- The page-178 profile `(|M|, ρ', κ)` of a class, read from a representative. -/
def truncationProfile {predicate : InitialGainMolecule → Prop} {H : Finset ℕ}
    (cls : TruncationRootClass predicate H) : ℕ × ℕ × ℕ :=
  let M := (Quotient.out cls).1
  (M.molecule.data.incidence.atomCount, truncationLowerRho M, truncationTopKappa M)

section Grouping

variable (parameters : Proposition325Parameters) (dimension : 1 ≤ parameters.scaleDimension)
variable (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (predicate : InitialGainMolecule → Prop)
variable (clauses : ∀ M, predicate M → TruncationCountClauses (parameters.fParameters ell) M)
variable (H : Finset ℕ) (h : ℕ)
variable (labels : (H.card : ℝ) ≤ |Real.log parameters.epsilon| ^ h)

private def profileClass {ι : Type*} [Fintype ι] (classOf : ι → TruncationRootClass predicate H)
    (profile : ℕ × ℕ × ℕ)
    (target : {target // target ∈ Finset.univ.filter
      fun target => truncationProfile (classOf target) = profile}) :
    TruncationKappaFiber predicate H profile.1 profile.2.1 profile.2.2 := by
  have same := (Finset.mem_filter.mp target.2).2
  refine ⟨classOf target.1, Quotient.out (classOf target.1), Quotient.out_eq _, ?_, ?_, ?_⟩
  · exact congrArg Prod.fst same
  · exact congrArg (fun profile : ℕ × ℕ × ℕ => profile.2.1) same
  · exact congrArg (fun profile : ℕ × ℕ × ℕ => profile.2.2) same

private theorem profileClass_injective {ι : Type*} [Fintype ι]
    (classOf : ι → TruncationRootClass predicate H) (injective : Function.Injective classOf)
    (profile : ℕ × ℕ × ℕ) :
    Function.Injective (profileClass predicate H classOf profile) := by
  intro first second same
  have classes := congrArg Subtype.val same
  exact Subtype.ext (injective classes)

include dimension small clauses labels in
/-- Page 178: a truncation class sum is at most the sum over the attained
profiles `(|M|, ρ', κ)` of the class count `truncationKappa_counting` times
the largest summand in that profile. -/
theorem truncation_classSum_le_counted_fiberSup {ι : Type*} [Fintype ι]
    (classOf : ι → TruncationRootClass predicate H) (injective : Function.Injective classOf)
    (weight : ι → ℝ≥0∞) :
    (∑ target, weight target) ≤
      ∑ profile ∈ Finset.univ.image (fun target => truncationProfile (classOf target)),
        ENNReal.ofReal ((3125 * 2 ^ 33 : ℝ) ^ profile.1 *
          |Real.log parameters.epsilon| ^
            (truncationCountingExponent parameters h * (profile.2.1 + 1 + profile.2.2))) *
          (Finset.univ.filter fun target => truncationProfile (classOf target) = profile).sup
            weight := by
  apply sum_le_profileCount_mul_fiberSup
  intro profile _
  obtain ⟨finite, quantitative⟩ := truncationKappa_counting parameters dimension small ell
    predicate clauses H profile.1 profile.2.1 profile.2.2 h labels
  have count := Nat.card_le_card_of_injective _
    (profileClass_injective predicate H classOf injective profile)
  rw [Nat.card_eq_finsetCard] at count
  have realCount : ((Finset.univ.filter fun target =>
      truncationProfile (classOf target) = profile).card : ℝ) ≤
      (3125 * 2 ^ 33 : ℝ) ^ profile.1 * |Real.log parameters.epsilon| ^
        (truncationCountingExponent parameters h * (profile.2.1 + 1 + profile.2.2)) :=
    (Nat.cast_le.mpr count).trans quantitative
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal realCount

end Grouping

end
end Boltzmann.Estimates.Section15QuantitativeCount
