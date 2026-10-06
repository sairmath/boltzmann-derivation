module

public import Boltzmann.HardSphere.Section4OriginalPartitionAgreement
public import Boltzmann.HardSphere.ModifiedDynamicsAEFlow
public import Boltzmann.Molecule.BareModifiedFiniteHistoryNullImage

/-!
# Particle-cap Proposition 4.7 comparison on the genuine common AE domain

Source: arXiv:2408.07818v3, Proposition 4.5(1),(5), Definition 4.6,
Proposition 4.7 and (4.5)--(4.8), printed pp.35--36; Appendix A,
pp.186--188. Proposition 4.5(1) defines both dynamics after excluding null
initial sets. Therefore its pointwise comparison consumes TWO actual
certificates on their common good domain, not an identity fallback at
arbitrary E-good but T-exceptional points.

SOURCE SCOPE: the rule below is the PARTICLE-CAP interpretation of
Definition 4.3, compatible with the particle bounds of Definition 4.6 and
Proposition 4.5(5). Definition 3.6(2), p.27, explicitly distinguishes |M|
(atom count) from |M|_p (particle-line count), while printed (4.2), p.35,
lacks _p. These counts are not equivalent on full C-molecules. Thus this
does NOT close the literal atom-count reading of printed (4.2). The
guarded T-existence input is explicitly for the constructed particle-cap
rule; no source correction or count equality is silently assumed.

The E-domain below uses the EXISTING original unordered partition witness
on the CONSTRUCTED actual E-reduction at horizon tau, with the SAME width
tau, Lambda, Gamma and physical labels. The common domain removes only the
two stated exceptional null sets. The original E-domain is retained in the
operator statement: actual finite-history null-image theorems discard the
images of those exceptional initial states at a FIXED output query. This
proves (4.7) for the literal raw fibers, and the supported-input version
(4.8), on one OUTPUT full-volume set. Input AE equality alone is not used to
justify equality of fiber sums.

External inputs are guarded AE realizations and their selected finite
collision histories, the Alexander part of Proposition 4.5/Appendix A.
No custom axiom, total bad-state certificate, oracle, Proposition47Claim,
operator comparison hypothesis, selected-map measurability or additional
Liouville decomposition is introduced. Raw signed sums are distinguished
from their summability, which is transported independently.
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

include extendedFinite in
/-- The actual selected E-history is regular only where it is certified. -/
theorem extendedRegular (initial : Configuration d N) (outside : initial ∉ extended.exceptional) :
    RegularTrajectoryOn epsilon (extended.certificate initial outside).trajectory horizon :=
  ⟨(extended.certificate initial outside).admissible, extendedFinite initial outside⟩

/-- The original equation-(4.5) partition domain, using an ACTUAL full
incoming E-reduction at width=horizon. It is not defined by E/T equality. -/
def truncatedDomain : Set (Configuration d N) :=
  {initial | ∃ outside : initial ∉ extended.exceptional,
    Nonempty (Definition46ClusterPartitionWitness Lambda Gamma
      (.positiveLayers ((extended.certificate initial outside).section4OneLayerIncomingView
        (extendedRegular extended horizon extendedFinite initial outside) positive)))}

/-- Both actual dynamics are certified on this common good domain. -/
def commonGood : Set (Configuration d N) :=
  extended.exceptionalᶜ ∩ truncated.exceptionalᶜ

/-- The common-domain representative of the original partition domain. -/
def commonTruncatedDomain : Set (Configuration d N) :=
  truncatedDomain (Lambda := Lambda) (Gamma := Gamma) extended horizon positive extendedFinite ∩
    commonGood extended truncated

/-- A SINGLE initial full-volume set precedes all history/query claims. -/
theorem ae_commonGood : ∀ᵐ initial : Configuration d N ∂volume,
    initial ∈ commonGood extended truncated := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp extended.exceptional_null,
    measure_eq_zero_iff_ae_notMem.mp truncated.exceptional_null] with initial goodE goodT
  exact ⟨goodE, goodT⟩

/-- Removing the T-exceptional initial states changes the original
partition domain only on a null set. No domain-measurability input is needed. -/
theorem commonTruncatedDomain_ae_eq :
    commonTruncatedDomain extended truncated horizon positive extendedFinite =ᵐ[volume]
      truncatedDomain (Lambda := Lambda) (Gamma := Gamma)
        extended horizon positive extendedFinite := by
  filter_upwards [ae_commonGood extended truncated] with initial good
  simp only [commonTruncatedDomain]
  exact propext (and_iff_left good)

include truncatedFinite in
/-- Proposition 4.7's pointwise physical conclusion on its common actual
domain. The two finite certificates, not AE existence specialized at an
arbitrary initial state, feed the already proved event-by-event comparison. -/
theorem flowMap_eq_of_mem_commonDomain
    {initial : Configuration d N}
    (member : initial ∈ commonTruncatedDomain extended truncated horizon positive extendedFinite)
    (query : ℝ≥0) (within : query ≤ horizon) :
    truncated.flowMap query initial = extended.flowMap query initial := by
  rcases member with ⟨⟨outsideE, ⟨partition⟩⟩, _goodE, outsideT⟩
  rw [truncated.flowMap_of_notMem query outsideT, extended.flowMap_of_notMem query outsideE]
  exact (ExtendedDynamicsCertificate.section4_causal_eq_of_clusterPartition
    (extended.certificate initial outsideE) Lambda Gamma
    (truncated.certificate initial outsideT) horizon positive
    (extendedRegular extended horizon extendedFinite initial outsideE)
    ⟨(truncated.certificate initial outsideT).admissible, truncatedFinite initial outsideT⟩
    partition query within).symm

include truncatedFinite in
/-- ONE initial AE set works for ALL incoming times through the original
horizon. The implication retains membership in the original partition D. -/
theorem ae_allQueries_flowMap_eq :
    ∀ᵐ initial : Configuration d N ∂volume,
      initial ∈ truncatedDomain (Lambda := Lambda) (Gamma := Gamma)
          extended horizon positive extendedFinite →
        ∀ query : ℝ≥0, query ≤ horizon →
          truncated.flowMap query initial = extended.flowMap query initial := by
  filter_upwards [ae_commonGood extended truncated] with initial good
  intro member query within
  exact flowMap_eq_of_mem_commonDomain extended truncated horizon positive
    extendedFinite truncatedFinite ⟨member, good⟩ query within

include truncatedFinite in
/-- At a fixed output query, all original-D fiber membership decisions
coincide outside the TWO actual forward images of the exceptional initial
sets. Those images are null by the proved finite-history word theorem. -/
theorem ae_allInitials_restrictedFiber_iff
    (dimensionPositive : 0 < d) (diameterPositive : 0 < epsilon)
    (query : ℝ≥0) (within : query ≤ horizon) :
    ∀ᵐ output : Configuration d N ∂volume,
      ∀ initial : Configuration d N,
        initial ∈ truncatedDomain (Lambda := Lambda) (Gamma := Gamma)
            extended horizon positive extendedFinite →
          (truncated.flowMap query initial = output ↔ extended.flowMap query initial = output) := by
  let bad := extended.exceptional ∪ truncated.exceptional
  have badNull : volume bad = 0 :=
    measure_union_null extended.exceptional_null truncated.exceptional_null
  have finiteE (initial : Configuration d N) (outside : initial ∉ extended.exceptional) :
      (collisionTimesUpTo epsilon (extended.certificate initial outside).trajectory query).Finite :=
    ((extendedRegular extended horizon extendedFinite initial outside).mono within).collisionTimesFinite
  have finiteT (initial : Configuration d N) (outside : initial ∉ truncated.exceptional) :
      (collisionTimesUpTo epsilon (truncated.certificate initial outside).trajectory query).Finite :=
    ((⟨(truncated.certificate initial outside).admissible, truncatedFinite initial outside⟩ :
      RegularTrajectoryOn epsilon (truncated.certificate initial outside).trajectory horizon).mono within).collisionTimesFinite
  let raw := physicalCollisionWordRawIncidence
    ([] : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
  have imageE : volume (extended.flowMap query '' bad) = 0 :=
    extended.volume_flowMap_image_eq_zero_of_finiteCollisions
      (M := raw) dimensionPositive diameterPositive query finiteE bad badNull
  have imageT : volume (truncated.flowMap query '' bad) = 0 :=
    truncated.volume_flowMap_image_eq_zero_of_finiteCollisions
      (M := raw) dimensionPositive diameterPositive query finiteT bad badNull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageE,
    measure_eq_zero_iff_ae_notMem.mp imageT] with output outsideImageE outsideImageT
  intro initial member
  by_cases initialBad : initial ∈ bad
  · have notE : extended.flowMap query initial ≠ output :=
      fun equal => outsideImageE ⟨initial, initialBad, equal⟩
    have notT : truncated.flowMap query initial ≠ output :=
      fun equal => outsideImageT ⟨initial, initialBad, equal⟩
    exact iff_of_false notT notE
  · have good : initial ∈ commonGood extended truncated := by
      exact ⟨fun exceptional => initialBad (Or.inl exceptional),
        fun exceptional => initialBad (Or.inr exceptional)⟩
    rw [flowMap_eq_of_mem_commonDomain extended truncated horizon positive
      extendedFinite truncatedFinite ⟨member, good⟩ query within]

private theorem fiberIndicator_eq_of_restrictedFiber_iff
    {α β E : Type*} [Zero E]
    (domain : Set α) (first second : α → β) (output : β)
    (same : ∀ initial ∈ domain, first initial = output ↔ second initial = output)
    (density : α → E) :
    ({initial | first initial = output} : Set α).indicator (domain.indicator density) =
      ({initial | second initial = output} : Set α).indicator (domain.indicator density) := by
  classical
  funext initial
  by_cases member : initial ∈ domain
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, same initial member, ite_eq_left member]
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_right member, ite_self]

include truncatedFinite in
/-- Literal equation-(4.7) raw fiber sums for the ORIGINAL partition D.
One output AE set works for every density, even before summability is
known. Both output-null image removals are proved, not assumed. -/
theorem ae_equation47_rawFiber_sum
    (dimensionPositive : 0 < d) (diameterPositive : 0 < epsilon)
    (query : ℝ≥0) (within : query ≤ horizon)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E] :
    ∀ᵐ output : Configuration d N ∂volume,
      ∀ density : Configuration d N → E,
        (∑' initial : truncated.Preimage query output,
          (truncatedDomain (Lambda := Lambda) (Gamma := Gamma)
            extended horizon positive extendedFinite).indicator density initial.1) =
        ∑' initial : extended.Preimage query output,
          (truncatedDomain (Lambda := Lambda) (Gamma := Gamma)
            extended horizon positive extendedFinite).indicator density initial.1 := by
  filter_upwards [ae_allInitials_restrictedFiber_iff extended truncated horizon positive
    extendedFinite truncatedFinite dimensionPositive diameterPositive query within]
    with output same
  intro density
  rw [tsum_subtype, tsum_subtype]
  exact congrArg tsum (fiberIndicator_eq_of_restrictedFiber_iff
    (truncatedDomain (Lambda := Lambda) (Gamma := Gamma)
      extended horizon positive extendedFinite)
    (truncated.flowMap query) (extended.flowMap query) output same density)

include truncatedFinite in
/-- The actual convergence conditions of the two original-D series are
equivalent. This is not inferred from equality of totalized tsum values. -/
theorem ae_equation47_fiber_summable_iff
    (dimensionPositive : 0 < d) (diameterPositive : 0 < epsilon)
    (query : ℝ≥0) (within : query ≤ horizon)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E] :
    ∀ᵐ output : Configuration d N ∂volume,
      ∀ density : Configuration d N → E,
        (Summable (fun initial : truncated.Preimage query output =>
          (truncatedDomain (Lambda := Lambda) (Gamma := Gamma)
            extended horizon positive extendedFinite).indicator density initial.1) ↔
        Summable (fun initial : extended.Preimage query output =>
          (truncatedDomain (Lambda := Lambda) (Gamma := Gamma)
            extended horizon positive extendedFinite).indicator density initial.1)) := by
  filter_upwards [ae_allInitials_restrictedFiber_iff extended truncated horizon positive
    extendedFinite truncatedFinite dimensionPositive diameterPositive query within]
    with output same
  intro density
  have indicators := fiberIndicator_eq_of_restrictedFiber_iff
    (truncatedDomain (Lambda := Lambda) (Gamma := Gamma)
      extended horizon positive extendedFinite)
    (truncated.flowMap query) (extended.flowMap query) output same density
  exact (summable_subtype_iff_indicator
    (s := {initial | truncated.flowMap query initial = output})
    (f := (truncatedDomain (Lambda := Lambda) (Gamma := Gamma)
      extended horizon positive extendedFinite).indicator density)).trans
      ((iff_of_eq (congrArg Summable indicators)).trans
        (summable_subtype_iff_indicator
          (s := {initial | extended.flowMap query initial = output})
          (f := (truncatedDomain (Lambda := Lambda) (Gamma := Gamma)
            extended horizon positive extendedFinite).indicator density)).symm)

include truncatedFinite in
/-- The actual nonnegative transport operators satisfy (4.7) AE; no
summability hypothesis is required for the original ENNReal fiber series. -/
theorem equation47_flowOperatorENNReal
    (dimensionPositive : 0 < d) (diameterPositive : 0 < epsilon)
    (query : ℝ≥0) (within : query ≤ horizon)
    (density : Configuration d N → ℝ≥0∞) :
    truncated.flowOperatorENNReal query
        ((truncatedDomain (Lambda := Lambda) (Gamma := Gamma)
          extended horizon positive extendedFinite).indicator density) =ᵐ[volume]
      extended.flowOperatorENNReal query
        ((truncatedDomain (Lambda := Lambda) (Gamma := Gamma)
          extended horizon positive extendedFinite).indicator density) := by
  filter_upwards [ae_equation47_rawFiber_sum (E := ℝ≥0∞) extended truncated horizon positive
    extendedFinite truncatedFinite dimensionPositive diameterPositive query within]
    with output allDensities
  exact allDensities density

include truncatedFinite in
/-- The actual signed/general operators satisfy (4.7) AE whenever their
displayed original fiber sums are summable. No operator equality is an input. -/
theorem equation47_flowOperator
    (dimensionPositive : 0 < d) (diameterPositive : 0 < epsilon)
    (query : ℝ≥0) (within : query ≤ horizon)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (density : Configuration d N → E)
    (truncatedSummable : truncated.FiberSummable query
      ((truncatedDomain (Lambda := Lambda) (Gamma := Gamma)
        extended horizon positive extendedFinite).indicator density))
    (extendedSummable : extended.FiberSummable query
      ((truncatedDomain (Lambda := Lambda) (Gamma := Gamma)
        extended horizon positive extendedFinite).indicator density)) :
    truncated.flowOperator query
        ((truncatedDomain (Lambda := Lambda) (Gamma := Gamma)
          extended horizon positive extendedFinite).indicator density) truncatedSummable =ᵐ[volume]
      extended.flowOperator query
        ((truncatedDomain (Lambda := Lambda) (Gamma := Gamma)
          extended horizon positive extendedFinite).indicator density) extendedSummable := by
  filter_upwards [ae_equation47_rawFiber_sum (E := E) extended truncated horizon positive
    extendedFinite truncatedFinite dimensionPositive diameterPositive query within]
    with output allDensities
  exact allDensities density

end
end Boltzmann.HardSphere.Section4ActualAE

