module

public import Boltzmann.Molecule.Definition93OriginalTwoClockResidualChart
public import Boltzmann.Kinetic.FreeTransport
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Native volume in the original two-clock residual coordinates



Locked arXiv:2408.07818v3, Proposition 9.3(2), equations (9.33)--(9.34),
printed pages 79--80. The literal residual chart sends ordinary native
phase volume to the native product of the two position volumes, multiplied
by the inverse absolute time-gap power. Both signed clocks and both fixed
endpoint phases remain unchanged; all natural dimensions, including zero,
are retained.

The proof factors the chart into free transport, a scalar multiplication
on the velocity factor, and measure-preserving affine maps. It assumes no
determinant or source law. No singular residual-zero fiber, contact source,
or Proposition 9.3 estimate is identified here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoClockResidualMeasure

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Exact native-volume law for the two original residuals. The sole clock
restriction is that the two original real times are different. -/
theorem map_residualChart_volume {d : ℕ}
    (t1 t2 : ℝ) (different : t1 ≠ t2) (z1 z7 : PhasePoint d) :
    Measure.map
      (OriginalTwoClockResidualChart.residualChart t1 t2 different z1 z7)
      (volume : Measure (PhasePoint d)) =
      (ENNReal.ofReal (|t2 - t1| ^ d))⁻¹ •
        ((volume : Measure (Position d)).prod
          (volume : Measure (Position d))) := by
  let gap := t2 - t1
  have gap_ne : gap ≠ 0 := sub_ne_zero.mpr different.symm
  let a : Position d := z1.1 + t1 • z1.2
  let b : Position d := z7.1 + t2 • z7.2
  let μ : Measure (PhasePoint d) :=
    (volume : Measure (Position d)).prod (volume : Measure (Velocity d))
  let c : ℝ≥0∞ := (ENNReal.ofReal (|gap| ^ d))⁻¹
  let scale : PhasePoint d → PhasePoint d := fun p => (p.1, gap • p.2)
  let finish : PhasePoint d → PhasePoint d := fun p => (p.1 - a, b - (p.1 + p.2))
  change Measure.map
    (OriginalTwoClockResidualChart.residualChart t1 t2 different z1 z7) μ = c • μ
  have velocityLaw :
      Measure.map (fun v : Velocity d => gap • v) volume = c • volume := by
    rw [Measure.map_addHaar_smul volume gap_ne, finrank_euclideanSpace_fin,
      abs_inv, abs_pow,
      ENNReal.ofReal_inv_of_pos (pow_pos (abs_pos.mpr gap_ne) d)]
  have scaleMeasurable : Measurable scale :=
    measurable_fst.prodMk ((measurable_const_smul gap).comp measurable_snd)
  have scaleLaw : Measure.map scale μ = c • μ := by
    change Measure.map (Prod.map id (fun v : Velocity d => gap • v))
      ((volume : Measure (Position d)).prod (volume : Measure (Velocity d))) = _
    rw [← Measure.map_prod_map (volume : Measure (Position d))
      (volume : Measure (Velocity d)) measurable_id (measurable_const_smul gap),
      Measure.map_id, velocityLaw, Measure.prod_smul_right]
  have sumMP : MeasurePreserving
      (fun p : PhasePoint d => (p.1, p.1 + p.2)) μ μ :=
    measurePreserving_prod_add
      (volume : Measure (Position d)) (volume : Measure (Velocity d))
  have affineMP :=
    (measurePreserving_sub_right (volume : Measure (Position d)) a).prod
      (Measure.measurePreserving_sub_left (volume : Measure (Velocity d)) b)
  change MeasurePreserving (fun p : PhasePoint d => (p.1 - a, b - p.2)) μ μ
    at affineMP
  have finishMP : MeasurePreserving finish μ μ := affineMP.comp sumMP
  have flowMP : MeasurePreserving (Kinetic.freeTransport (d := d) t1) μ μ :=
    Kinetic.measurePreserving_freeTransport t1
  have factorization :
      (OriginalTwoClockResidualChart.residualChart t1 t2 different z1 z7 :
        PhasePoint d → PhasePoint d) =
      finish ∘ scale ∘ Kinetic.freeTransport t1 := by
    funext phase
    rw [OriginalTwoClockResidualChart.residualChart_apply]
    apply Prod.ext
    · change phase.1 - z1.1 + t1 • (phase.2 - z1.2) =
        phase.1 + t1 • phase.2 - (z1.1 + t1 • z1.2)
      module
    · change z7.1 - phase.1 + t2 • (z7.2 - phase.2) =
        (z7.1 + t2 • z7.2) -
          ((phase.1 + t1 • phase.2) + (t2 - t1) • phase.2)
      module
  calc
    Measure.map
        (OriginalTwoClockResidualChart.residualChart t1 t2 different z1 z7) μ =
        Measure.map finish (Measure.map scale
          (Measure.map (Kinetic.freeTransport t1) μ)) := by
      rw [Measure.map_map scaleMeasurable flowMP.measurable,
        Measure.map_map finishMP.measurable (scaleMeasurable.comp flowMP.measurable)]
      exact congrArg (fun f : PhasePoint d → PhasePoint d => Measure.map f μ) factorization
    _ = Measure.map finish (Measure.map scale μ) := by rw [flowMP.map_eq]
    _ = Measure.map finish (c • μ) := by rw [scaleLaw]
    _ = c • μ := by rw [Measure.map_smul _ finishMP.measurable.aemeasurable, finishMP.map_eq]

end

end Boltzmann.Molecule.OriginalTwoClockResidualMeasure
