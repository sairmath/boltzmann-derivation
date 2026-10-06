module

public import Boltzmann.HardSphere.Section15ExtendedFiniteSemigroup
public import Boltzmann.HardSphere.Section15ExtendedSectorAlgebra
public import Boltzmann.HardSphere.ExtendedAESelectionIndependence
public import Boltzmann.Molecule.RawComposedFiberEquivalence

/-!
# Actual E raw-fiber semigroup on the original sector density

Source: (3.4), Proposition 4.5(2) and Appendix A. The finite-history
flow semigroup holds only input-AE. Actual forward-null laws for BOTH
the direct and the composed map transfer it to output-AE fibers. Genuine
absolute convergence and the original-point-preserving composed-fiber
equivalence then justify the nested sum. No pointwise bundle equality,
supplied semigroup or legacy Definition-4.3 context is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal
noncomputable section

variable {d N : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
  (extended : ModifiedDynamicsAERealization epsilon (extendedGoverningProperty d N epsilon))
  (finiteHistory : ∀ initial (outside : initial ∉ extended.exceptional) (query : ℝ≥0),
    (collisionTimesUpTo epsilon (extended.certificate initial outside).trajectory query).Finite)

/-- The literal two-stage E transfer equals the actual total-time transfer
AE, with the original two nested fibers and original input density. -/
theorem section15ExtendedSectorTransport_ae_semigroup (time start : ℝ≥0)
    (density : Definition48IntegrableSectorDensity d N) :
    (fun output => section15ExtendedSectorTransport hd he extended finiteHistory
      (time + start) density output) =ᵐ[volume]
    fun output => section15ExtendedSectorTransport hd he extended finiteHistory time
      (section15ExtendedSectorTransport hd he extended finiteHistory start density) output := by
  let direct := extended.flowMap (time + start)
  let first := extended.flowMap start
  let second := extended.flowMap time
  let composed := fun initial => second (first initial)
  have equal : direct =ᵐ[volume] composed :=
    extended.section15_ae_extended_add hd he finiteHistory time start
  have directNull (exceptional : Set (Configuration d N))
      (null : volume exceptional = 0) : volume (direct '' exceptional) = 0 :=
    extended.volume_flowMap_image_eq_zero_of_finiteCollisions
      (M := section15PhysicalSectorCarrier N) hd he (time + start)
      (fun initial outside => finiteHistory initial outside (time + start)) exceptional null
  have composedNull (exceptional : Set (Configuration d N))
      (null : volume exceptional = 0) : volume (composed '' exceptional) = 0 := by
    have firstNull := extended.volume_flowMap_image_eq_zero_of_finiteCollisions
      (M := section15PhysicalSectorCarrier N) hd he start
      (fun initial outside => finiteHistory initial outside start) exceptional null
    have secondNull := extended.volume_flowMap_image_eq_zero_of_finiteCollisions
      (M := section15PhysicalSectorCarrier N) hd he time
      (fun initial outside => finiteHistory initial outside time) (first '' exceptional) firstNull
    simp only [composed, second, Set.image_image] at secondNull ⊢
    exact secondNull
  have sumEqual := ae_rawFiber_sum_congr_of_nullImages volume volume
    direct composed equal directNull composedNull
  have summableEqual := ae_rawFiber_summable_congr_of_nullImages volume volume
    direct composed equal directNull composedNull
  have absolute : ∀ᵐ output : Configuration d N ∂volume, Summable
      (fun initial : {initial // direct initial = output} => |density initial.1|) :=
    (extended.rawFiber_transfer_integrable_and_integral_of_aemeasurable_of_finiteCollisions
      (M := section15PhysicalSectorCarrier N) hd he (time + start)
      (fun initial outside => finiteHistory initial outside (time + start))
      (section15_aemeasurable_extended_sector_flow hd he extended finiteHistory (time + start))
      density density.integrable).1
  filter_upwards [sumEqual, summableEqual, absolute]
    with output equality summability directAbsolute
  have composedAbsolute : Summable
      (fun initial : {initial // second (first initial) = output} => |density initial.1|) :=
    (summability (fun initial => |density initial|)).mp directAbsolute
  exact (equality density).trans
    (tsum_rawComposedFiber_eq_iterated_of_summable_abs
      first second output density composedAbsolute)

/-- At time zero the genuine raw fiber is a singleton, including on
exceptional inputs because the original fallback is identity. -/
theorem section15ExtendedSectorTransport_zero
    (density : Definition48IntegrableSectorDensity d N) (output : Configuration d N) :
    section15ExtendedSectorTransport hd he extended finiteHistory 0 density output = density output := by
  let point : {initial // extended.flowMap 0 initial = output} :=
    ⟨output, extended.flowMap_zero output⟩
  have unique (other : {initial // extended.flowMap 0 initial = output}) : other = point := by
    apply Subtype.ext
    exact (extended.flowMap_zero other.1).symm.trans other.property
  exact (hasSum_single
    (f := fun initial : {initial // extended.flowMap 0 initial = output} => density initial.1)
    point (fun other different => (different (unique other)).elim)).tsum_eq

end
end Boltzmann.HardSphere
