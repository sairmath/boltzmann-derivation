module

public import Boltzmann.HardSphere.Section15SectorTransport

/-!
# Genuine E sector transport respects AE densities and is AE linear

Source: (3.4), (4.4) and (4.13). These are identities of the SAME original
raw physical fibers. Input-AE congruence removes the actual forward image
of the density disagreement set. Addition and subtraction use the proved
AE absolute convergence of the literal E fibers. No old Definition-4.3
context, total realization, integral-law premise or pointwise upgrade of
an AE identity is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule MeasureTheory
open scoped NNReal
noncomputable section

variable {d N : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
  (extended : ModifiedDynamicsAERealization epsilon (extendedGoverningProperty d N epsilon))
  (finiteHistory : ∀ initial (outside : initial ∉ extended.exceptional) (query : ℝ≥0),
    (collisionTimesUpTo epsilon (extended.certificate initial outside).trajectory query).Finite)

/-- Original input AE equality transports through the actual forward-null
image law; it is not interpreted as a pointwise density-bundle equality. -/
theorem section15ExtendedSectorTransport_ae_congr (query : ℝ≥0)
    (first second : Definition48IntegrableSectorDensity d N)
    (equal : (fun initial => first initial) =ᵐ[volume] fun initial => second initial) :
    (fun output => section15ExtendedSectorTransport hd he extended finiteHistory query first output) =ᵐ[volume]
      fun output => section15ExtendedSectorTransport hd he extended finiteHistory query second output := by
  have null : volume {initial | first initial ≠ second initial} = 0 := ae_iff.mp equal
  have imageNull := extended.volume_flowMap_image_eq_zero_of_finiteCollisions
    (M := section15PhysicalSectorCarrier N) hd he query
    (fun initial outside => finiteHistory initial outside query) _ null
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
  change (∑' initial : {initial // extended.flowMap query initial = output}, first initial.1) =
    ∑' initial : {initial // extended.flowMap query initial = output}, second initial.1
  apply tsum_congr
  intro initial
  by_contra different
  exact outside ⟨initial.1, different, initial.property⟩

/-- AE additivity follows from separate absolute convergence of the two
actual E-fiber series for the original integrable inputs. -/
theorem section15ExtendedSectorTransport_ae_add (query : ℝ≥0)
    (first second : Definition48IntegrableSectorDensity d N) :
    (fun output => section15ExtendedSectorTransport hd he extended finiteHistory
      query (definition48DensityAdd first second) output) =ᵐ[volume]
      fun output => section15ExtendedSectorTransport hd he extended finiteHistory query first output +
        section15ExtendedSectorTransport hd he extended finiteHistory query second output := by
  have summable (density : Definition48IntegrableSectorDensity d N) :
      ∀ᵐ output : Configuration d N ∂volume, Summable
        (fun initial : {initial // extended.flowMap query initial = output} => |density initial.1|) :=
    (extended.rawFiber_transfer_integrable_and_integral_of_aemeasurable_of_finiteCollisions
      (M := section15PhysicalSectorCarrier N) hd he query
      (fun initial outside => finiteHistory initial outside query)
      (section15_aemeasurable_extended_sector_flow hd he extended finiteHistory query)
      density density.integrable).1
  filter_upwards [summable first, summable second] with output firstSum secondSum
  have firstNorm : Summable (fun initial : {initial // extended.flowMap query initial = output} =>
      ‖first initial.1‖) := by simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs] using firstSum
  have secondNorm : Summable (fun initial : {initial // extended.flowMap query initial = output} =>
      ‖second initial.1‖) := by simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs] using secondSum
  exact firstNorm.of_norm.tsum_add secondNorm.of_norm

/-- AE subtraction is proved on the SAME raw fibers, not assumed as
pointwise linearity of the density-bundle operator. -/
theorem section15ExtendedSectorTransport_ae_sub (query : ℝ≥0)
    (first second : Definition48IntegrableSectorDensity d N) :
    (fun output => section15ExtendedSectorTransport hd he extended finiteHistory
      query (definition48DensitySub first second) output) =ᵐ[volume]
      fun output => section15ExtendedSectorTransport hd he extended finiteHistory query first output -
        section15ExtendedSectorTransport hd he extended finiteHistory query second output := by
  have summable (density : Definition48IntegrableSectorDensity d N) :
      ∀ᵐ output : Configuration d N ∂volume, Summable
        (fun initial : {initial // extended.flowMap query initial = output} => |density initial.1|) :=
    (extended.rawFiber_transfer_integrable_and_integral_of_aemeasurable_of_finiteCollisions
      (M := section15PhysicalSectorCarrier N) hd he query
      (fun initial outside => finiteHistory initial outside query)
      (section15_aemeasurable_extended_sector_flow hd he extended finiteHistory query)
      density density.integrable).1
  filter_upwards [summable first, summable second] with output firstSum secondSum
  have firstNorm : Summable (fun initial : {initial // extended.flowMap query initial = output} =>
      ‖first initial.1‖) := by simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs] using firstSum
  have secondNorm : Summable (fun initial : {initial // extended.flowMap query initial = output} =>
      ‖second initial.1‖) := by simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs] using secondSum
  exact firstNorm.of_norm.tsum_sub secondNorm.of_norm

end
end Boltzmann.HardSphere
