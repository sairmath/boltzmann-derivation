module

public import Boltzmann.HardSphere.Section5CausalReplayCertificateTransport
public import Boltzmann.HardSphere.ModifiedDynamicsAEFlow
public import Boltzmann.HardSphere.ExtendedAESelectionIndependence
public import Boltzmann.Molecule.BareModifiedFiniteHistoryNullImage

/-!
# Actual cross-carrier replay transport on the output AE domain

Source: Definitions 3.15--3.17 and (3.4), printed pages 29--30, and the
coordinate-transport component needed by (5.15), page 41, of the locked
arXiv:2408.07818v3. The two actual selections obey their respective constructed
causal replay rules. Their selected finite histories and the existing
certificate comparison prove coordinate covariance on one input AE set
before every query through the supplied horizon.

For each fixed output query, BOTH forward null-image laws are derived from
finite physical histories and coordinate volume preservation. The existing
generic raw-fiber theorem then controls every original preimage on one output
AE set, before all densities. An actual coordinate equivalence transports
raw sums and, independently, their summability. The flow maps retain their
identity fallbacks; no bad-state certificate or arbitrary fallback law is used.

The Footnote-6 geometric rule identification, existence of the two replay
selections and physical Penrose multipliers remain upstream obligations.
This is not full (5.15), P3.25 or chapter closure. No all-query output AE set,
all-point FiberSummable statement or finiteness of every ENNReal sum is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5CausalReplayAE

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

variable {sourceData targetData : MoleculeData}

private def coordinateMeasurableEquiv (d : ℕ)
    (iso : MoleculeDataIso sourceData targetData) :
    Configuration d targetData.incidence.lineCount ≃ᵐ
      Configuration d sourceData.incidence.lineCount where
  toEquiv := iso.configurationEquiv d
  measurable_toFun := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  measurable_invFun := measurable_pi_lambda _ fun _ => measurable_pi_apply _

private theorem coordinateMeasurePreserving (d : ℕ)
    (iso : MoleculeDataIso sourceData targetData) :
    MeasurePreserving (coordinateMeasurableEquiv d iso) volume volume := by
  convert volume_measurePreserving_piCongrLeft
    (fun _ : Fin sourceData.incidence.lineCount => PhasePoint d)
    iso.lineFinEquiv.symm using 1
  funext initial particle
  change initial (iso.lineFinEquiv particle) = _
  simpa only [Equiv.symm_apply_apply] using
    (MeasurableEquiv.piCongrLeft_apply_apply iso.lineFinEquiv.symm
      (β := fun _ : Fin sourceData.incidence.lineCount => PhasePoint d) initial
      (iso.lineFinEquiv particle)).symm

variable (iso : MoleculeDataIso sourceData targetData)
  (wellFormed : sourceData.WellFormed)
  {sourceLabels : NormalizedLineLabeling sourceData.incidence}
  {targetLabels : NormalizedLineLabeling targetData.incidence}
  (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
  {d : ℕ} {epsilon : ℝ}
  (source : ModifiedDynamicsAERealization epsilon
    (section5CausalReplayGoverning (d := d) sourceLabels))
  (target : ModifiedDynamicsAERealization epsilon
    (section5CausalReplayGoverning (d := d) targetLabels))
  (horizon : ℝ≥0)
  (sourceFinite : ∀ initial (outside : initial ∉ source.exceptional),
    (collisionTimesUpTo epsilon (source.certificate initial outside).trajectory horizon).Finite)
  (targetFinite : ∀ initial (outside : initial ∉ target.exceptional),
    (collisionTimesUpTo epsilon (target.certificate initial outside).trajectory horizon).Finite)

include wellFormed compatible sourceFinite targetFinite

/-- ONE input full-volume set supports coordinate covariance before ALL
queries through the fixed horizon. Actual finite-certificate uniqueness
supplies the equality; no selected-flow covariance is an input. -/
theorem ae_allQueries_flowMap_covariant :
    ∀ᵐ initial : Configuration d targetData.incidence.lineCount ∂volume,
      ∀ query : ℝ≥0, query ≤ horizon →
        source.flowMap query (iso.configurationEquiv d initial) =
          iso.configurationEquiv d (target.flowMap query initial) := by
  have sourceGood := (coordinateMeasurePreserving d iso).quasiMeasurePreserving.ae
    (measure_eq_zero_iff_ae_notMem.mp source.exceptional_null)
  filter_upwards [sourceGood, measure_eq_zero_iff_ae_notMem.mp target.exceptional_null]
    with initial outsideSource outsideTarget
  intro query within
  change iso.configurationEquiv d initial ∉ source.exceptional at outsideSource
  rw [source.flowMap_of_notMem query outsideSource,
    target.flowMap_of_notMem query outsideTarget]
  funext particle
  exact (source.certificate _ outsideSource).section5CausalReplayConjugateOn_of_finiteCollisions
    iso wellFormed compatible (target.certificate initial outsideTarget) horizon
    (sourceFinite _ outsideSource) (targetFinite initial outsideTarget) query within particle

/-- For each FIXED output query, one output AE set identifies every
literal preimage, including exceptional initials after both forward images
are discarded. Coordinate null-image laws are proved internally. -/
theorem ae_allInitials_fiber_iff
    (dimensionPositive : 0 < d) (diameterPositive : 0 < epsilon)
    (query : ℝ≥0) (within : query ≤ horizon) :
    ∀ᵐ output : Configuration d targetData.incidence.lineCount ∂volume,
      ∀ initial : Configuration d targetData.incidence.lineCount,
        target.flowMap query initial = output ↔
          source.flowMap query (iso.configurationEquiv d initial) =
            iso.configurationEquiv d output := by
  let P := coordinateMeasurableEquiv d iso
  let conjugate := fun initial => P.symm (source.flowMap query (P initial))
  have equal : target.flowMap query =ᵐ[volume] conjugate := by
    filter_upwards [ae_allQueries_flowMap_covariant iso wellFormed compatible
      source target horizon sourceFinite targetFinite] with initial agrees
    exact (P.symm_apply_apply (target.flowMap query initial)).symm.trans
      (congrArg P.symm (agrees query within)).symm
  have finiteSource (initial) (outside : initial ∉ source.exceptional) :
      (collisionTimesUpTo epsilon (source.certificate initial outside).trajectory query).Finite :=
    ((⟨(source.certificate initial outside).admissible, sourceFinite initial outside⟩ :
      RegularTrajectoryOn epsilon (source.certificate initial outside).trajectory horizon
      ).mono within).collisionTimesFinite
  have finiteTarget (initial) (outside : initial ∉ target.exceptional) :
      (collisionTimesUpTo epsilon (target.certificate initial outside).trajectory query).Finite :=
    ((⟨(target.certificate initial outside).admissible, targetFinite initial outside⟩ :
      RegularTrajectoryOn epsilon (target.certificate initial outside).trajectory horizon
      ).mono within).collisionTimesFinite
  have preserving : MeasurePreserving P volume volume := coordinateMeasurePreserving d iso
  have sourceNull (bad : Set (Configuration d sourceData.incidence.lineCount))
      (null : volume bad = 0) : volume (source.flowMap query '' bad) = 0 :=
    source.volume_flowMap_image_eq_zero_of_finiteCollisions
      dimensionPositive diameterPositive query finiteSource bad null
  have conjugateNull (bad : Set (Configuration d targetData.incidence.lineCount))
      (null : volume bad = 0) : volume (conjugate '' bad) = 0 := by
    have movedNull : volume (P '' bad) = 0 := by
      rw [P.image_eq_preimage_symm]
      exact (preserving.symm).preimage_null null
    have reachedNull := sourceNull (P '' bad) movedNull
    have inverseNull : volume (P.symm '' (source.flowMap query '' (P '' bad))) = 0 := by
      rw [P.symm.image_eq_preimage_symm]
      exact preserving.preimage_null reachedNull
    simpa only [Set.image_image, Function.comp_def, conjugate] using inverseNull
  have fibers := ae_rawFiber_equiv_of_nullImages volume volume
    (target.flowMap query) conjugate equal
    (fun bad null => target.volume_flowMap_image_eq_zero_of_finiteCollisions
      dimensionPositive diameterPositive query finiteTarget bad null)
    conjugateNull
  filter_upwards [fibers] with output transported
  obtain ⟨equiv, forward, inverse⟩ := transported
  intro initial
  have same : target.flowMap query initial = output ↔ conjugate initial = output := by
    constructor
    · intro member
      have result := (equiv ⟨initial, member⟩).property
      rw [forward] at result
      exact result
    · intro member
      have result := (equiv.symm ⟨initial, member⟩).property
      rw [inverse] at result
      exact result
  rw [same]
  exact P.symm_apply_eq

/-- Literal source and target raw sums agree on the same fixed-query output
AE set for ALL densities, with the exact coordinate pullback. This includes
real and ENNReal sums and does not assert convergence or finiteness. -/
theorem ae_rawFiber_sum_covariant
    (dimensionPositive : 0 < d) (diameterPositive : 0 < epsilon)
    (query : ℝ≥0) (within : query ≤ horizon)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E] :
    ∀ᵐ output : Configuration d targetData.incidence.lineCount ∂volume,
      ∀ density : Configuration d sourceData.incidence.lineCount → E,
        (∑' initial : source.Preimage query (iso.configurationEquiv d output), density initial.1) =
          ∑' initial : target.Preimage query output,
            density (iso.configurationEquiv d initial.1) := by
  filter_upwards [ae_allInitials_fiber_iff iso wellFormed compatible source target
    horizon sourceFinite targetFinite dimensionPositive diameterPositive query within]
    with output same
  intro density
  let equiv : target.Preimage query output ≃
      source.Preimage query (iso.configurationEquiv d output) :=
    Equiv.subtypeEquiv (iso.configurationEquiv d) same
  exact (equiv.tsum_eq (fun initial => density initial.1)).symm

/-- Actual signed summability is transported by that same coordinate fiber
equivalence, separately from equality of totalized sums. The claim is
pointwise on one output AE set, not the all-output FiberSummable predicate. -/
theorem ae_fiber_summable_iff
    (dimensionPositive : 0 < d) (diameterPositive : 0 < epsilon)
    (query : ℝ≥0) (within : query ≤ horizon) :
    ∀ᵐ output : Configuration d targetData.incidence.lineCount ∂volume,
      ∀ density : Configuration d sourceData.incidence.lineCount → ℝ,
        Summable (fun initial : source.Preimage query (iso.configurationEquiv d output) =>
          density initial.1) ↔
        Summable (fun initial : target.Preimage query output =>
          density (iso.configurationEquiv d initial.1)) := by
  filter_upwards [ae_allInitials_fiber_iff iso wellFormed compatible source target
    horizon sourceFinite targetFinite dimensionPositive diameterPositive query within]
    with output same
  intro density
  let equiv : target.Preimage query output ≃
      source.Preimage query (iso.configurationEquiv d output) :=
    Equiv.subtypeEquiv (iso.configurationEquiv d) same
  exact (equiv.summable_iff (f := fun initial => density initial.1)).symm

end

end Boltzmann.HardSphere.Section5CausalReplayAE
