module

public import Boltzmann.HardSphere.Section15PhysicalBadWordSource
public import Boltzmann.HardSphere.Section15CausalFiberRestriction

/-!
# Actual E/T error restricted to the measurable physical bad-word domain

Source: Definitions 4.3, 4.6, Proposition 4.7, (3.4), and Appendix A.
The bad domain is the literal countable union of original open-gap E word
sources with a violated original component cap. It is not an externally
supplied error predicate. Outside that domain, canonical E coverage
DERIVES actual cap bounds. The uniform cap-good E/T theorem then proves
raw-map coincidence on one initial AE set before all queries and labels.

Both raw preimage subtypes and the same original input density are retained.
The fiber restriction theorem yields actual signed error equality and its
twice-bad-input-mass estimate, with no supplied agreement, measurability,
integral or final error-bound premise. Supplied AE certificate selections
and finite histories remain explicit inputs. The particle-line cap reading
is explicit. No molecular root-fiber (3.20) majorant is concluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsAERealization
open Boltzmann.Molecule MeasureTheory Set Section15
open scoped NNReal
noncomputable section

variable {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
  (Lambda Gamma : ℕ)
  (causal : ModifiedDynamicsAERealization (d := d) (N := M.lineCount) epsilon
    (section15CausalHistoryGoverning .particleLineCount Lambda Gamma))
  (causalFinite : ∀ initial (outside : initial ∉ causal.exceptional) (query : ℝ≥0),
    (collisionTimesUpTo epsilon (causal.certificate initial outside).trajectory query).Finite)
  (extended : ModifiedDynamicsAERealization epsilon (extendedGoverningProperty d M.lineCount epsilon))
  (extendedFinite : ∀ initial (outside : initial ∉ extended.exceptional) (query : ℝ≥0),
    (collisionTimesUpTo epsilon (extended.certificate initial outside).trajectory query).Finite)

include hd he Lambda Gamma causal causalFinite extended extendedFinite

/-- Actual raw E/T agreement outside the literal bad-word source is
DERIVED on one initial AE set before every original query and labeling. -/
theorem section15_ae_extended_eq_causal_off_physicalBadWordSource :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ (query : ℝ≥0) (labels : NormalizedLineLabeling M),
        initial ∉ section15PhysicalBadWordSource he labels Lambda Gamma (query : ℝ) →
          extended.flowMap query initial = causal.flowMap query initial := by
  filter_upwards [section15_ae_causal_eq_extended_of_caps (M := M) hd he,
    measure_eq_zero_iff_ae_notMem.mp extended.exceptional_null,
    measure_eq_zero_iff_ae_notMem.mp causal.exceptional_null]
    with initial capAgreement outsideE outsideT
  intro query labels notBad
  let regularE : RegularTrajectoryOn epsilon (extended.certificate initial outsideE).trajectory query :=
    ⟨(extended.certificate initial outsideE).admissible, extendedFinite initial outsideE query⟩
  let regularT : RegularTrajectoryOn epsilon (causal.certificate initial outsideT).trajectory query :=
    ⟨(causal.certificate initial outsideT).admissible, causalFinite initial outsideT query⟩
  have bounded := ExtendedDynamicsCertificate.section15_actual_caps_of_not_mem_physicalBadWordSource
    he (extended.certificate initial outsideE) labels Lambda Gamma regularE notBad
  have same := capAgreement Lambda Gamma (extended.certificate initial outsideE)
    (causal.certificate initial outsideT) query regularE regularT labels bounded
  exact (extended.flowMapWithFallback_apply_of_not_mem (fun _ state => state)
    query initial outsideE).trans (same.trans
      (causal.flowMapWithFallback_apply_of_not_mem (fun _ state => state) query initial outsideT).symm)

/-- The true full signed error equals the difference of the same two
literal physical fiber sums with the original bad-domain indicator. -/
theorem section15_ae_extended_sub_causal_eq_physicalBadWord_restricted
    (query : ℝ≥0) (labels : NormalizedLineLabeling M)
    (density : Configuration d M.lineCount → ℝ) (integrable : Integrable density) :
    ∀ᵐ output ∂volume,
      (∑' initial : {initial // extended.flowMap query initial = output}, density initial.1) -
        (∑' initial : {initial // causal.flowMap query initial = output}, density initial.1) =
      (∑' initial : {initial // extended.flowMap query initial = output},
        (section15PhysicalBadWordSource he labels Lambda Gamma (query : ℝ)).indicator density initial.1) -
      ∑' initial : {initial // causal.flowMap query initial = output},
        (section15PhysicalBadWordSource he labels Lambda Gamma (query : ℝ)).indicator density initial.1 := by
  apply causal.section15_ae_extended_sub_causal_eq_restricted hd he .particleLineCount Lambda Gamma
    causalFinite extended extendedFinite query _
    (measurableSet_section15PhysicalBadWordSource he labels Lambda Gamma (query : ℝ)) _ density integrable
  exact (causal.section15_ae_extended_eq_causal_off_physicalBadWordSource
    hd he Lambda Gamma causalFinite extended extendedFinite).mono fun _ same => same query labels

/-- A genuine physical bad-domain error estimate, with the off-domain
agreement and domain measurability proved internally. This is separate
from the unresolved exact-root molecular majorant. -/
theorem section15_integral_abs_extended_sub_causal_le_physicalBadWord
    (query : ℝ≥0) (labels : NormalizedLineLabeling M)
    (density : Configuration d M.lineCount → ℝ) (integrable : Integrable density) :
    (∫ output, |(∑' initial : {initial // extended.flowMap query initial = output}, density initial.1) -
      ∑' initial : {initial // causal.flowMap query initial = output}, density initial.1|) ≤
      2 * ∫ initial in section15PhysicalBadWordSource he labels Lambda Gamma (query : ℝ),
        |density initial| := by
  apply causal.section15_integral_abs_extended_sub_causal_le_restricted hd he .particleLineCount Lambda Gamma
    causalFinite extended extendedFinite query _
    (measurableSet_section15PhysicalBadWordSource he labels Lambda Gamma (query : ℝ)) _ density integrable
  exact (causal.section15_ae_extended_eq_causal_off_physicalBadWordSource
    hd he Lambda Gamma causalFinite extended extendedFinite).mono fun _ same => same query labels

end
end Boltzmann.HardSphere.ModifiedDynamicsAERealization
