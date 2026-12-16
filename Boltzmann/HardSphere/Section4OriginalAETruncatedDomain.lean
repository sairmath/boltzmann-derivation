module

public import Boltzmann.HardSphere.Section4ActualAEProposition47
public import Boltzmann.HardSphere.Section4OriginalDomainRepresentative

/-!
# Original-trajectory Definition 4.6 and particle-cap comparison

Source: arXiv:2408.07818v3, Definition 4.6 and (4.5), Proposition 4.7
and (4.7)--(4.8), pp.35--36. This domain demands a genuine full reduction
of the ORIGINAL E-trajectory, with its SAME physical labels and the SAME
original partition witness. It is not defined by coincidence of dynamics.

SOURCE SCOPE: this comparison uses the PARTICLE-CAP interpretation of
the T rule, consistent with Definition 4.6 and Proposition 4.5(5).
Definition 3.6(2), p.27, distinguishes atom count |M| from particle-line
count |M|_p, but printed (4.2), p.35, lacks the _p. These quantities are
not equivalent even on full C-molecules. Therefore this is NOT closure
of the literal atom-count reading of (4.2); no textual correction is
silently assumed. Both readings remain distinct in the preceding code.

The previously constructed incoming-history domain contains this domain.
The fixed-horizon original-reduction theorem shows that they are AE equal.
The original domain itself is used in the final physical fiber sums:
nesting its indicator inside the proved incoming-domain comparison removes
no additional source points and introduces no operator-equality premise.
Both original (4.7) and its supported-input (4.8) follow on the correct
output AE domain. Genuine convergence remains a separate theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section4ActualAE

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {Lambda Gamma : ℕ}
  (extended : ModifiedDynamicsAERealization epsilon (extendedGoverningProperty d N epsilon))
  (truncated : ModifiedDynamicsAERealization epsilon
    (section4CausalHistoryGoverning .particleLineCount Lambda Gamma))
  (horizon : ℝ≥0) (positive : 0 < horizon)
  (extendedFinite : ∀ initial (outside : initial ∉ extended.exceptional),
    (collisionTimesUpTo epsilon (extended.certificate initial outside).trajectory horizon).Finite)
  (truncatedFinite : ∀ initial (outside : initial ∉ truncated.exceptional),
    (collisionTimesUpTo epsilon (truncated.certificate initial outside).trajectory horizon).Finite)

/-- Definition 4.6 on a GENUINE original-trajectory C-reduction, with the
original actual particle labeling and literal unordered partition. -/
def originalTruncatedDomain : Set (Configuration d N) :=
  {initial | ∃ outside : initial ∉ extended.exceptional,
    let certificate := extended.certificate initial outside
    let regular := extendedRegular extended horizon extendedFinite initial outside
    let view := certificate.section4OneLayerIncomingView regular positive
    ∃ reduction : AssociatedTopologicalReduction view.data epsilon certificate.trajectory horizon,
      reduction.lineParticleEquiv = view.particleLabelEquiv ∧
        Nonempty (Definition46ClusterPartitionWitness Lambda Gamma (.positiveLayers view))}

/-- Forgetting the supplied original-path reduction leaves exactly the
same partition witness on the same constructed incoming view. -/
theorem originalTruncatedDomain_subset :
    originalTruncatedDomain (Lambda := Lambda) (Gamma := Gamma)
        extended horizon positive extendedFinite ⊆
      truncatedDomain (Lambda := Lambda) (Gamma := Gamma)
        extended horizon positive extendedFinite := by
  rintro initial ⟨outside, _reduction, _labels, partition⟩
  exact ⟨outside, partition⟩

/-- The incoming domain is an AE representative of the domain defined
using the ORIGINAL E-trajectory, with no additional existence hypothesis. -/
theorem originalTruncatedDomain_ae_eq
    (dimensionPositive : 0 < d) (diameterPositive : 0 < epsilon) :
    originalTruncatedDomain (Lambda := Lambda) (Gamma := Gamma)
        extended horizon positive extendedFinite =ᵐ[volume]
      truncatedDomain (Lambda := Lambda) (Gamma := Gamma)
        extended horizon positive extendedFinite := by
  filter_upwards [extended.section4_ae_originalOneLayerReduction
    dimensionPositive diameterPositive horizon positive extendedFinite]
    with initial actual
  obtain ⟨outside, reduction, labels⟩ := actual
  apply propext
  constructor
  · intro member
    exact originalTruncatedDomain_subset extended horizon positive extendedFinite member
  · rintro ⟨_outside', partition⟩
    exact ⟨outside, reduction, labels, partition⟩

include truncatedFinite in
/-- Proposition 4.7's pointwise conclusion for the ORIGINAL domain,
provided the second actual trajectory is also certified at this initial state. -/
theorem flowMap_eq_of_mem_originalDomain
    {initial : Configuration d N}
    (member : initial ∈ originalTruncatedDomain (Lambda := Lambda) (Gamma := Gamma)
      extended horizon positive extendedFinite)
    (outsideT : initial ∉ truncated.exceptional)
    (query : ℝ≥0) (within : query ≤ horizon) :
    truncated.flowMap query initial = extended.flowMap query initial := by
  rcases member with ⟨outsideE, _reduction, _labels, partition⟩
  exact flowMap_eq_of_mem_commonDomain extended truncated horizon positive
    extendedFinite truncatedFinite ⟨⟨outsideE, partition⟩, outsideE, outsideT⟩ query within

private theorem originalTruncatedDomain_indicator_nested
    {E : Type*} [Zero E] (density : Configuration d N → E) :
    (truncatedDomain (Lambda := Lambda) (Gamma := Gamma)
        extended horizon positive extendedFinite).indicator
      ((originalTruncatedDomain (Lambda := Lambda) (Gamma := Gamma)
        extended horizon positive extendedFinite).indicator density) =
      (originalTruncatedDomain (Lambda := Lambda) (Gamma := Gamma)
        extended horizon positive extendedFinite).indicator density := by
  classical
  funext initial
  by_cases member : initial ∈ originalTruncatedDomain (Lambda := Lambda) (Gamma := Gamma)
      extended horizon positive extendedFinite
  · exact Set.indicator_of_mem
      (originalTruncatedDomain_subset extended horizon positive extendedFinite member) _
  · simp only [Set.indicator_apply, ite_eq_right member, ite_self]

include truncatedFinite in
/-- Equation (4.7) for the ORIGINAL trajectory-defined D, on the literal
physical inverse-image carriers. One output AE set handles every density. -/
theorem ae_original_equation47_rawFiber_sum
    (dimensionPositive : 0 < d) (diameterPositive : 0 < epsilon)
    (query : ℝ≥0) (within : query ≤ horizon)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E] :
    ∀ᵐ output : Configuration d N ∂volume,
      ∀ density : Configuration d N → E,
        (∑' initial : truncated.Preimage query output,
          (originalTruncatedDomain (Lambda := Lambda) (Gamma := Gamma)
            extended horizon positive extendedFinite).indicator density initial.1) =
        ∑' initial : extended.Preimage query output,
          (originalTruncatedDomain (Lambda := Lambda) (Gamma := Gamma)
            extended horizon positive extendedFinite).indicator density initial.1 := by
  filter_upwards [ae_equation47_rawFiber_sum (E := E) extended truncated horizon positive
    extendedFinite truncatedFinite dimensionPositive diameterPositive query within]
    with output allDensities
  intro density
  have nested := originalTruncatedDomain_indicator_nested (Lambda := Lambda) (Gamma := Gamma)
    extended horizon positive extendedFinite density
  simpa only [nested] using allDensities
    ((originalTruncatedDomain (Lambda := Lambda) (Gamma := Gamma)
      extended horizon positive extendedFinite).indicator density)

include truncatedFinite in
/-- Actual convergence of the two original-D series is equivalent;
equality of possibly nonconvergent totalized sums is not substituted. -/
theorem ae_original_equation47_fiber_summable_iff
    (dimensionPositive : 0 < d) (diameterPositive : 0 < epsilon)
    (query : ℝ≥0) (within : query ≤ horizon)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E] :
    ∀ᵐ output : Configuration d N ∂volume,
      ∀ density : Configuration d N → E,
        (Summable (fun initial : truncated.Preimage query output =>
          (originalTruncatedDomain (Lambda := Lambda) (Gamma := Gamma)
            extended horizon positive extendedFinite).indicator density initial.1) ↔
        Summable (fun initial : extended.Preimage query output =>
          (originalTruncatedDomain (Lambda := Lambda) (Gamma := Gamma)
            extended horizon positive extendedFinite).indicator density initial.1)) := by
  filter_upwards [ae_equation47_fiber_summable_iff (E := E) extended truncated horizon positive
    extendedFinite truncatedFinite dimensionPositive diameterPositive query within]
    with output allDensities
  intro density
  have nested := originalTruncatedDomain_indicator_nested (Lambda := Lambda) (Gamma := Gamma)
    extended horizon positive extendedFinite density
  simpa only [nested] using allDensities
    ((originalTruncatedDomain (Lambda := Lambda) (Gamma := Gamma)
      extended horizon positive extendedFinite).indicator density)

include truncatedFinite in
/-- The actual nonnegative transport operators satisfy original (4.7)
without any additional summability premise. -/
theorem original_equation47_flowOperatorENNReal
    (dimensionPositive : 0 < d) (diameterPositive : 0 < epsilon)
    (query : ℝ≥0) (within : query ≤ horizon)
    (density : Configuration d N → ℝ≥0∞) :
    truncated.flowOperatorENNReal query
        ((originalTruncatedDomain (Lambda := Lambda) (Gamma := Gamma)
          extended horizon positive extendedFinite).indicator density) =ᵐ[volume]
      extended.flowOperatorENNReal query
        ((originalTruncatedDomain (Lambda := Lambda) (Gamma := Gamma)
          extended horizon positive extendedFinite).indicator density) := by
  filter_upwards [ae_original_equation47_rawFiber_sum (E := ℝ≥0∞) extended truncated horizon positive
    extendedFinite truncatedFinite dimensionPositive diameterPositive query within]
    with output allDensities
  exact allDensities density

include truncatedFinite in
/-- The signed/general original (4.7), with the existing operator
interface's actual fiber-summability witnesses stated explicitly. -/
theorem original_equation47_flowOperator
    (dimensionPositive : 0 < d) (diameterPositive : 0 < epsilon)
    (query : ℝ≥0) (within : query ≤ horizon)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (density : Configuration d N → E)
    (truncatedSummable : truncated.FiberSummable query
      ((originalTruncatedDomain (Lambda := Lambda) (Gamma := Gamma)
        extended horizon positive extendedFinite).indicator density))
    (extendedSummable : extended.FiberSummable query
      ((originalTruncatedDomain (Lambda := Lambda) (Gamma := Gamma)
        extended horizon positive extendedFinite).indicator density)) :
    truncated.flowOperator query
        ((originalTruncatedDomain (Lambda := Lambda) (Gamma := Gamma)
          extended horizon positive extendedFinite).indicator density) truncatedSummable =ᵐ[volume]
      extended.flowOperator query
        ((originalTruncatedDomain (Lambda := Lambda) (Gamma := Gamma)
          extended horizon positive extendedFinite).indicator density) extendedSummable := by
  filter_upwards [ae_original_equation47_rawFiber_sum (E := E) extended truncated horizon positive
    extendedFinite truncatedFinite dimensionPositive diameterPositive query within]
    with output allDensities
  exact allDensities density

include truncatedFinite in
/-- Equation (4.8): support in the ORIGINAL partition domain removes the
indicator, giving equality of the two actual transports almost everywhere. -/
theorem original_equation48_flowOperator_of_supported
    (dimensionPositive : 0 < d) (diameterPositive : 0 < epsilon)
    (query : ℝ≥0) (within : query ≤ horizon)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (density : Configuration d N → E)
    (supported : ∀ initial, initial ∉ originalTruncatedDomain (Lambda := Lambda) (Gamma := Gamma)
      extended horizon positive extendedFinite → density initial = 0)
    (truncatedSummable : truncated.FiberSummable query density)
    (extendedSummable : extended.FiberSummable query density) :
    truncated.flowOperator query density truncatedSummable =ᵐ[volume]
      extended.flowOperator query density extendedSummable := by
  have restriction : (originalTruncatedDomain (Lambda := Lambda) (Gamma := Gamma)
      extended horizon positive extendedFinite).indicator density = density := by
    funext initial
    by_cases member : initial ∈ originalTruncatedDomain (Lambda := Lambda) (Gamma := Gamma)
        extended horizon positive extendedFinite
    · exact Set.indicator_of_mem member density
    · exact (Set.indicator_of_notMem member density).trans (supported initial member).symm
  filter_upwards [ae_original_equation47_rawFiber_sum (E := E) extended truncated horizon positive
    extendedFinite truncatedFinite dimensionPositive diameterPositive query within]
    with output allDensities
  simpa only [restriction, ModifiedDynamicsAERealization.flowOperator] using allDensities density

end
end Boltzmann.HardSphere.Section4ActualAE

