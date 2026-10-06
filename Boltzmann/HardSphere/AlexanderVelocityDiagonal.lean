module

public import Boltzmann.HardSphere.AlexanderGrazingBadSet

/-!
# Nullity of actual equal-velocity particle diagonals

Positive Euclidean dimension makes a fixed velocity singleton null.
Fubini and the genuine coordinate-splitting volume equivalence then prove
nullity for every distinct pair in the original labeled phase volume.
The resulting common full-measure set has pairwise distinct velocities.
This is a fixed-configuration statement, not an assertion at every real
time along a physical trajectory. Zero dimension is explicitly excluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set

private instance configurationVolume_sigmaFinite (d n : ℕ) :
    SigmaFinite (volume : Measure (Boltzmann.Configuration d n)) := by
  rw [Boltzmann.configuration_volume_eq_pi]
  exact Measure.pi.sigmaFinite _

/-- Actual particle velocities are distinct for each distinct pair of
labels. No quotient representatives or synthetic speed labels are used. -/
def AlexanderDistinctVelocities {d N : ℕ} (Z : Boltzmann.Configuration d N) : Prop :=
  ∀ i j : Fin N, i ≠ j → (Z i).2 ≠ (Z j).2

/-- A prescribed velocity is null in full one-particle phase volume,
including all positions, when Euclidean dimension is positive. -/
theorem volume_alexander_equalVelocity_phaseFiber
    {d : ℕ} (dimension : 0 < d) (v : Boltzmann.Velocity d) :
    volume {z : Boltzmann.PhasePoint d | z.2 = v} = 0 := by
  letI : Nonempty (Fin d) := ⟨⟨0, dimension⟩⟩
  have singleton : volume ({v} : Set (Boltzmann.Velocity d)) = 0 := measure_singleton v
  have carrier : {z : Boltzmann.PhasePoint d | z.2 = v} =
      (univ : Set (Boltzmann.Position d)) ×ˢ {v} := by
    ext z
    simp only [mem_ofPred_eq, mem_prod, mem_univ, mem_singleton_iff, true_and]
  rw [carrier, Boltzmann.phasePoint_volume_eq_prod, Measure.prod_prod, singleton, mul_zero]

/-- The target velocity may vary with all other continuously represented
data. Genuine product integration retains nullity of its equality fiber. -/
theorem measure_alexander_equalVelocity_family
    {d : ℕ} (dimension : 0 < d)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [SFinite μ]
    (target : Y → Boltzmann.PhasePoint d) (continuousTarget : Continuous target) :
    (μ.prod volume) {p : Y × Boltzmann.PhasePoint d | p.2.2 = (target p.1).2} = 0 := by
  have measurable : MeasurableSet
      {p : Y × Boltzmann.PhasePoint d | p.2.2 = (target p.1).2} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  rw [Measure.measure_prod_null measurable]
  exact Filter.Eventually.of_forall fun y =>
    volume_alexander_equalVelocity_phaseFiber dimension (target y).2

/-- A fixed distinct physical pair has equal velocities only on a null
set of the original configuration volume. Both original labels survive. -/
theorem volume_alexander_configuration_pairEqualVelocity
    {d N : ℕ} (dimension : 0 < d) (first second : Fin N)
    (different : first ≠ second) :
    volume {Z : Boltzmann.Configuration d N | (Z first).2 = (Z second).2} = 0 := by
  cases N with
  | zero => exact Fin.elim0 first
  | succ n =>
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq different.symm
    let split : Boltzmann.Configuration d (n + 1) →
        Boltzmann.Configuration d n × Boltzmann.PhasePoint d :=
      fun Z => (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) =>
        Boltzmann.PhasePoint d) first Z).swap
    have preserving : MeasurePreserving split volume
        ((volume : Measure (Boltzmann.Configuration d n)).prod volume) :=
      Measure.measurePreserving_swap.comp
        (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Boltzmann.PhasePoint d) first)
    exact preserving.quasiMeasurePreserving.preimage_null
      (measure_alexander_equalVelocity_family dimension
        (volume : Measure (Boltzmann.Configuration d n)) (fun Z => Z j) (continuous_apply j))

/-- One full-measure configuration set simultaneously separates all
distinct physical particle velocities. Vacuum and singleton labels remain. -/
theorem alexander_distinctVelocities_ae
    {d N : ℕ} (dimension : 0 < d) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume, AlexanderDistinctVelocities Z := by
  change ∀ᵐ Z : Boltzmann.Configuration d N ∂volume,
    ∀ i j : Fin N, i ≠ j → (Z i).2 ≠ (Z j).2
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases different : i ≠ j
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (volume_alexander_configuration_pairEqualVelocity dimension i j different)] with Z separated
    exact fun _ => separated
  · exact Filter.Eventually.of_forall fun _ distinct => (different distinct).elim

end Boltzmann.HardSphere
