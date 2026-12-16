module

public import Boltzmann.HardSphere.Section15PhysicalBadWordError
public import Boltzmann.HardSphere.Section15PhysicalSectorAgreement
public import Boltzmann.HardSphere.TruncatedCorrelation

/-!
# Actual AE-selected transport of the original integrable sector density

Source: (3.4), (4.4), Definition 4.8 and (4.13)--(4.14). Both transports
use the existing Definition48IntegrableSectorDensity on Configuration d N.
Their values are the literal physical raw-preimage sums of the supplied
AE-selected E and causal maps. Integrability and integral laws are proved
from finite physical histories, not supplied as fields. The auxiliary
empty-word line carrier has definitionally N lines and changes no input,
particle sector, phase-space measure or normalization.

Linearity is ONLY AE in the original output variable; no pointwise equality
of density bundles is inferred from AE summability. No total-realization
Definition48SectorDynamics or grand-canonical error is constructed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule MeasureTheory
open scoped NNReal
noncomputable section

variable {d N : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)

include hd he

/-- Bare finite E histories derive AE measurability of the actual raw map
in the original particle sector, without a Definition-4.3 oracle. -/
theorem section15_aemeasurable_extended_sector_flow
    (extended : ModifiedDynamicsAERealization epsilon (extendedGoverningProperty d N epsilon))
    (finiteHistory : ∀ initial (outside : initial ∉ extended.exceptional) (query : ℝ≥0),
      (collisionTimesUpTo epsilon (extended.certificate initial outside).trajectory query).Finite)
    (query : ℝ≥0) : AEMeasurable (extended.flowMap query) volume := by
  obtain ⟨extension, measurableExtension, represents⟩ :=
    exists_measurable_bareExtended_query_extension (M := section15PhysicalSectorCarrier N) hd he
  apply (measurableExtension.comp (measurable_const.prodMk measurable_id)).aemeasurable.congr
  filter_upwards [represents, measure_eq_zero_iff_ae_notMem.mp extended.exceptional_null]
    with initial represent outside
  exact (represent (extended.certificate initial outside) query
    ⟨(extended.certificate initial outside).admissible, finiteHistory initial outside query⟩).trans
    (extended.flowMapWithFallback_apply_of_not_mem (fun _ state => state) query initial outside).symm

section Extended
variable
  (extended : ModifiedDynamicsAERealization epsilon (extendedGoverningProperty d N epsilon))
  (finiteHistory : ∀ initial (outside : initial ∉ extended.exceptional) (query : ℝ≥0),
    (collisionTimesUpTo epsilon (extended.certificate initial outside).trajectory query).Finite)

/-- The unchanged E raw-fiber sum bundled with its DERIVED integrability. -/
def section15ExtendedSectorTransport (query : ℝ≥0)
    (density : Definition48IntegrableSectorDensity d N) : Definition48IntegrableSectorDensity d N where
  toFun output := ∑' initial : {initial // extended.flowMap query initial = output}, density initial.1
  integrable := (extended.rawFiber_transfer_integrable_and_integral_of_aemeasurable_of_finiteCollisions
    (M := section15PhysicalSectorCarrier N) hd he query
    (fun initial outside => finiteHistory initial outside query)
    (section15_aemeasurable_extended_sector_flow hd he extended finiteHistory query)
    density density.integrable).2.1

theorem section15ExtendedSectorTransport_apply (query : ℝ≥0)
    (density : Definition48IntegrableSectorDensity d N) (output : Configuration d N) :
    section15ExtendedSectorTransport hd he extended finiteHistory query density output =
      ∑' initial : {initial // extended.flowMap query initial = output}, density initial.1 := rfl

/-- Exact signed integral preservation on the original sector measure. -/
theorem section15ExtendedSectorTransport_integral (query : ℝ≥0)
    (density : Definition48IntegrableSectorDensity d N) :
    (∫ output, section15ExtendedSectorTransport hd he extended finiteHistory query density output) =
      ∫ initial, density initial :=
  (extended.rawFiber_transfer_integrable_and_integral_of_aemeasurable_of_finiteCollisions
    (M := section15PhysicalSectorCarrier N) hd he query
    (fun initial outside => finiteHistory initial outside query)
    (section15_aemeasurable_extended_sector_flow hd he extended finiteHistory query)
    density density.integrable).2.2.1

/-- Signed E transport is L1-contractive; no isometry is asserted. -/
theorem section15ExtendedSectorTransport_integral_abs_le (query : ℝ≥0)
    (density : Definition48IntegrableSectorDensity d N) :
    (∫ output, |section15ExtendedSectorTransport hd he extended finiteHistory query density output|) ≤
      ∫ initial, |density initial| :=
  extended.integral_abs_rawFiber_transfer_le_of_aemeasurable_of_finiteCollisions
    (M := section15PhysicalSectorCarrier N) hd he query
    (fun initial outside => finiteHistory initial outside query)
    (section15_aemeasurable_extended_sector_flow hd he extended finiteHistory query)
    density density.integrable

end Extended

section Causal
variable (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
  (causal : ModifiedDynamicsAERealization (d := d) (N := N) epsilon
    (section15CausalHistoryGoverning reading Lambda Gamma))
  (finiteHistory : ∀ initial (outside : initial ∉ causal.exceptional) (query : ℝ≥0),
    (collisionTimesUpTo epsilon (causal.certificate initial outside).trajectory query).Finite)

/-- The unchanged causal raw-fiber sum, with integrability proved internally. -/
def section15CausalSectorTransport (query : ℝ≥0)
    (density : Definition48IntegrableSectorDensity d N) : Definition48IntegrableSectorDensity d N where
  toFun output := ∑' initial : {initial // causal.flowMap query initial = output}, density initial.1
  integrable := (causal.section15_causal_rawFiber_transfer_integrable_and_integral
    (M := section15PhysicalSectorCarrier N) hd he reading Lambda Gamma finiteHistory
    query density density.integrable).2.1

theorem section15CausalSectorTransport_apply (query : ℝ≥0)
    (density : Definition48IntegrableSectorDensity d N) (output : Configuration d N) :
    section15CausalSectorTransport hd he reading Lambda Gamma causal finiteHistory query density output =
      ∑' initial : {initial // causal.flowMap query initial = output}, density initial.1 := rfl

/-- Actual signed causal transport preserves the original sector integral. -/
theorem section15CausalSectorTransport_integral (query : ℝ≥0)
    (density : Definition48IntegrableSectorDensity d N) :
    (∫ output, section15CausalSectorTransport hd he reading Lambda Gamma causal finiteHistory
      query density output) = ∫ initial, density initial :=
  (causal.section15_causal_rawFiber_transfer_integrable_and_integral
    (M := section15PhysicalSectorCarrier N) hd he reading Lambda Gamma finiteHistory
    query density density.integrable).2.2.1

/-- L1 contraction for the actual causal transport of the SAME density. -/
theorem section15CausalSectorTransport_integral_abs_le (query : ℝ≥0)
    (density : Definition48IntegrableSectorDensity d N) :
    (∫ output, |section15CausalSectorTransport hd he reading Lambda Gamma causal finiteHistory
      query density output|) ≤ ∫ initial, |density initial| :=
  causal.section15_integral_abs_causal_rawFiber_transfer_le
    (M := section15PhysicalSectorCarrier N) hd he reading Lambda Gamma finiteHistory
    query density density.integrable

/-- Addition holds AE, not as a pointwise equality of density bundles. -/
theorem section15CausalSectorTransport_ae_add (query : ℝ≥0)
    (first second : Definition48IntegrableSectorDensity d N) :
    (fun output => section15CausalSectorTransport hd he reading Lambda Gamma causal finiteHistory
      query (definition48DensityAdd first second) output) =ᵐ[volume]
    fun output => section15CausalSectorTransport hd he reading Lambda Gamma causal finiteHistory
      query first output + section15CausalSectorTransport hd he reading Lambda Gamma causal finiteHistory
      query second output :=
  causal.section15_ae_causal_rawFiber_transfer_add
    (M := section15PhysicalSectorCarrier N) hd he reading Lambda Gamma finiteHistory
    query first second first.integrable second.integrable

/-- Subtraction likewise uses the proved AE absolute convergence. -/
theorem section15CausalSectorTransport_ae_sub (query : ℝ≥0)
    (first second : Definition48IntegrableSectorDensity d N) :
    (fun output => section15CausalSectorTransport hd he reading Lambda Gamma causal finiteHistory
      query (definition48DensitySub first second) output) =ᵐ[volume]
    fun output => section15CausalSectorTransport hd he reading Lambda Gamma causal finiteHistory
      query first output - section15CausalSectorTransport hd he reading Lambda Gamma causal finiteHistory
      query second output :=
  causal.section15_ae_causal_rawFiber_transfer_sub
    (M := section15PhysicalSectorCarrier N) hd he reading Lambda Gamma finiteHistory
    query first second first.integrable second.integrable

end Causal
end
end Boltzmann.HardSphere
