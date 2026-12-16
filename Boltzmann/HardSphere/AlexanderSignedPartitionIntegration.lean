module

public import Boltzmann.HardSphere.AlexanderSignedFiberPartition
public import Boltzmann.HardSphere.AlexanderSignedSeriesIntegrability

/-!
# Signed all-preimage integration over genuine measurable branches

Local sources are disjoint, but their images may overlap: their distinct
preimages must all be summed. Finite actual fibers justify this signed
series pointwise. Actual null-image preservation removes the omitted null
source without silently changing the raw map or its fibers. Unit-Jacobian
change of variables and summable integrals of norms prove both L1
integrability and the signed integral identity.

This analytic kernel exposes its geometric inputs. The separate E-flow
application constructs them from the actual physical laws.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory MeasureTheory.Measure Set

/-- Every disjoint family of local fibers of a finite-fiber map gives a
summable signed branch series, for every function and target. -/
theorem summable_localPhaseFiberSumReal_of_disjoint {X Y I : Type*}
    (H : X → Y) (finite : ∀ y, {x | H x = y}.Finite)
    (s : I → Set X) (disjoint : Pairwise (fun i j => Disjoint (s i) (s j)))
    (f : X → ℝ) (y : Y) : Summable (fun i => localPhaseFiberSumReal H (s i) f y) := by
  have finiteUnion : {x : X | x ∈ ⋃ i, s i ∧ H x = y}.Finite :=
    (finite y).subset (fun _ member => member.2)
  letI : Finite {x : X // x ∈ ⋃ i, s i ∧ H x = y} := finiteUnion.to_subtype
  let equivalence := localPhaseFiberUnionEquiv H s disjoint y
  letI : Finite (Σ i : I, {x : X // x ∈ s i ∧ H x = y}) :=
    Finite.of_injective equivalence equivalence.injective
  have summable : Summable (fun p : (Σ i : I, {x : X // x ∈ s i ∧ H x = y}) => f p.2.1) :=
    Summable.of_finite
  exact summable.sigma

/-- A real all-preimage operator preserves signed integrals and L1 on
an actual conull measurable branch partition. The omitted source is
removed using null images of this SAME map, not raw-map AE equality. -/
theorem integrable_integral_phaseFiberSumReal_of_countable_partition
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]
    (H : E → E) (finite : ∀ y, {x | H x = y}.Finite)
    (nullImages : ∀ {bad : Set E}, μ bad = 0 → μ (H '' bad) = 0)
    (s : ℕ → Set E) (source : ∀ n, MeasurableSet (s n))
    (disjoint : Pairwise (fun i j => Disjoint (s i) (s j)))
    (cover : ∀ᵐ x ∂μ, x ∈ ⋃ n, s n)
    (L : ℕ → E → E →L[ℝ] E)
    (derivative : ∀ n x, x ∈ s n → HasFDerivWithinAt H (L n x) (s n) x)
    (injective : ∀ n, InjOn H (s n))
    (unitJacobian : ∀ n x, x ∈ s n → |(L n x).det| = 1)
    (f : E → ℝ) (integrable : Integrable f μ) :
    Integrable (phaseFiberSumReal H f) μ ∧
      (∫ y, phaseFiberSumReal H f y ∂μ) = ∫ x, f x ∂μ := by
  let F := fun n => localPhaseFiberSumReal H (s n) f
  have localFacts (n : ℕ) : Integrable (F n) μ ∧ (∫ y, F n y ∂μ) = ∫ x in s n, f x ∂μ :=
    integrable_integral_localPhaseFiberSumReal_of_unitJacobian μ (source n)
      (derivative n) (injective n) (unitJacobian n) f integrable.integrableOn
  have normIntegral (n : ℕ) : (∫ y, ‖F n y‖ ∂μ) = ∫ x in s n, ‖f x‖ ∂μ := by
    calc
      (∫ y, ‖F n y‖ ∂μ) = ∫ y, localPhaseFiberSumReal H (s n) (fun x => ‖f x‖) y ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall
          (norm_localPhaseFiberSumReal_of_injOn (injective n) f))
      _ = _ := (integrable_integral_localPhaseFiberSumReal_of_unitJacobian μ (source n)
        (derivative n) (injective n) (unitJacobian n) (fun x => ‖f x‖)
        integrable.norm.integrableOn).2
  have normSummable : Summable (fun n => ∫ y, ‖F n y‖ ∂μ) := by
    rw [funext normIntegral]
    exact (hasSum_integral_iUnion source disjoint integrable.norm.integrableOn).summable
  have seriesIntegrable : Integrable (fun y => ∑' n, F n y) μ :=
    integrable_real_tsum_of_summable_integral_norm μ F (fun n => (localFacts n).1)
      (Filter.Eventually.of_forall (summable_localPhaseFiberSumReal_of_disjoint H finite s disjoint f))
      normSummable
  have omittedNull : μ (⋃ n, s n)ᶜ = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [cover] with x member
    exact not_not_intro member
  have same : phaseFiberSumReal H f =ᵐ[μ] (fun y => ∑' n, F n y) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (nullImages omittedNull)] with y outside
    calc
      phaseFiberSumReal H f y = localPhaseFiberSumReal H (⋃ n, s n) f y :=
        (localPhaseFiberSumReal_eq_full_of_notMem_image_compl H _ f outside).symm
      _ = _ := localPhaseFiberSumReal_iUnion H finite s disjoint f y
  refine ⟨seriesIntegrable.congr same.symm, ?_⟩
  calc
    (∫ y, phaseFiberSumReal H f y ∂μ) = ∫ y, ∑' n, F n y ∂μ := integral_congr_ae same
    _ = ∑' n, ∫ y, F n y ∂μ :=
      (integral_tsum_of_summable_integral_norm (fun n => (localFacts n).1) normSummable).symm
    _ = ∑' n, ∫ x in s n, f x ∂μ := tsum_congr (fun n => (localFacts n).2)
    _ = ∫ x in ⋃ n, s n, f x ∂μ := (integral_iUnion source disjoint integrable.integrableOn).symm
    _ = ∫ x, f x ∂μ := by rw [Measure.restrict_eq_self_of_ae_mem cover]

end Boltzmann.HardSphere
