module

public import Boltzmann.Estimates.MaxwellianDensity

/-!
# From the corrected `Bol` norm to the `L^1` norm

The author correction to (1.15) uses Euclidean radius `sqrt(d)` about each
integer lattice point. Integration over one cell produces the volume of
that radius-sqrt(d) ball times the Gaussian velocity mass and the local
supremum. Summing gives the page-62 conversion with the dimension-dependent
ball-volume factor retained explicitly.

Coverage is an explicit interface here and is proved for every dimension
in `LatticeBallsCoverDimension`; it is no longer a dimension restriction.
-/

@[expose] public section

namespace Boltzmann.Estimates

open MeasureTheory Metric Boltzmann.Kinetic
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ}

/-- The author-corrected radius-sqrt(d) lattice balls cover position space. -/
def LatticeBallsCover (d : ℕ) : Prop :=
  ∀ x : Boltzmann.Position d,
    ∃ k : Fin d → ℤ, ‖x - Boltzmann.Kinetic.latticePosition k‖ ≤ Real.sqrt (d : ℝ)

/-- The phase points sitting over the radius-sqrt(d) ball around a lattice point. -/
def latticeCell (d : ℕ) (k : Fin d → ℤ) : Set (Boltzmann.PhasePoint d) :=
  {z : Boltzmann.PhasePoint d |
    ‖z.1 - Boltzmann.Kinetic.latticePosition k‖ ≤ Real.sqrt (d : ℝ)}

theorem latticeCell_eq_prod (k : Fin d → ℤ) :
    latticeCell d k =
      closedBall (Boltzmann.Kinetic.latticePosition k) (Real.sqrt (d : ℝ)) ×ˢ
        (Set.univ : Set (Boltzmann.Velocity d)) := by
  ext z
  simp [latticeCell, Metric.mem_closedBall, dist_eq_norm]

/-- Under the covering hypothesis the cells exhaust phase space. -/
theorem iUnion_latticeCell (hcov : LatticeBallsCover d) :
    (⋃ k : Fin d → ℤ, latticeCell d k) = Set.univ := by
  refine Set.eq_univ_of_forall fun z ↦ ?_
  obtain ⟨k, hk⟩ := hcov z.1
  exact Set.mem_iUnion.mpr ⟨k, hk⟩

/-- Inside a cell, the density is at most a Gaussian times the local
supremum. -/
theorem le_gaussian_mul_bolLocalSup {beta : ℝ}
    (g : Boltzmann.PhasePoint d → ℝ≥0∞) (k : Fin d → ℤ)
    {z : Boltzmann.PhasePoint d} (hz : z ∈ latticeCell d k) :
    g z ≤ ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)) *
      bolLocalSup beta g k := by
  have hle : maxwellianWeight beta z * g z ≤ bolLocalSup beta g k :=
    le_iSup (fun w : {w : Boltzmann.PhasePoint d //
      ‖w.1 - Boltzmann.Kinetic.latticePosition k‖ ≤ Real.sqrt (d : ℝ)} ↦
      bolIntegrand beta g w.1) ⟨z, hz⟩
  have hw : maxwellianWeight beta z =
      (ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)))⁻¹ := by
    rw [maxwellianWeight, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
      ← Real.exp_neg]
    ring_nf
  rw [hw] at hle
  have hne : ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)) ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le, Real.exp_pos]
  calc g z
      = ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)) *
          ((ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)))⁻¹ * g z) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hne ENNReal.ofReal_ne_top,
          one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)) *
          bolLocalSup beta g k := mul_le_mul' le_rfl hle

/-- The mass of a density over one cell is at most the ball volume times the
Gaussian mass times the local supremum. -/
theorem lintegral_latticeCell_le {beta : ℝ}
    (g : Boltzmann.PhasePoint d → ℝ≥0∞) (k : Fin d → ℤ) :
    (∫⁻ z in latticeCell d k, g z ∂volume) ≤
      volume (closedBall (Boltzmann.Kinetic.latticePosition k) (Real.sqrt (d : ℝ))) *
        (gaussianMass beta d * bolLocalSup beta g k) := by
  calc (∫⁻ z in latticeCell d k, g z ∂volume)
      ≤ ∫⁻ z in latticeCell d k,
          ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)) *
            bolLocalSup beta g k ∂volume :=
        setLIntegral_mono' (by
          rw [latticeCell_eq_prod]
          exact (measurableSet_closedBall).prod MeasurableSet.univ)
          fun z hz ↦ le_gaussian_mul_bolLocalSup g k hz
    _ ≤ ∫⁻ z : Boltzmann.PhasePoint d,
          ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)) *
            bolLocalSup beta g k ∂(volume.restrict
              (closedBall (Boltzmann.Kinetic.latticePosition k) (Real.sqrt (d : ℝ)) ×ˢ
                (Set.univ : Set (Boltzmann.Velocity d)))) := by
        rw [latticeCell_eq_prod]
    _ = volume (closedBall (Boltzmann.Kinetic.latticePosition k) (Real.sqrt (d : ℝ))) *
          (gaussianMass beta d * bolLocalSup beta g k) := by
        have hexp : Measurable fun v : Boltzmann.Velocity d ↦
            ENNReal.ofReal (Real.exp (-beta * ‖v‖ ^ 2)) :=
          (Real.measurable_exp.comp
            (measurable_const.mul
              (measurable_norm.pow_const 2))).ennreal_ofReal
        have hmeas : Measurable fun z : Boltzmann.PhasePoint d ↦
            ENNReal.ofReal (Real.exp (-beta * ‖z.2‖ ^ 2)) *
              bolLocalSup beta g k :=
          (hexp.comp measurable_snd).mul measurable_const
        rw [Boltzmann.phasePoint_volume_eq_prod,
          ← Measure.restrict_prod_eq_prod_univ,
          lintegral_prod _ hmeas.aemeasurable]
        dsimp only
        rw [lintegral_mul_const _ hexp, ← gaussianMass, setLIntegral_const]
        ring

/-- **The `Bol` norm dominates the `L^1` norm.**

Under the covering hypothesis, the total mass of a density is at most the volume
of a radius-sqrt(d) ball times the Gaussian mass times the `Bol_beta` norm.

This is the step page 62 uses to turn the `Bol` bound of (6.2) into an `L^1`
bound.  The covering premise is proved in every dimension in the coverage module. -/
theorem lintegral_le_bolNorm {beta : ℝ} (hcov : LatticeBallsCover d)
    (g : Boltzmann.PhasePoint d → ℝ≥0∞) :
    (∫⁻ z : Boltzmann.PhasePoint d, g z ∂volume) ≤
      volume (closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
        (gaussianMass beta d * bolNorm beta g) := by
  have hcell : ∀ k : Fin d → ℤ,
      (∫⁻ z in latticeCell d k, g z ∂volume) ≤
        volume (closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
          (gaussianMass beta d * bolLocalSup beta g k) := by
    intro k
    refine (lintegral_latticeCell_le (beta := beta) g k).trans ?_
    rw [Measure.addHaar_closedBall_center]
  calc (∫⁻ z : Boltzmann.PhasePoint d, g z ∂volume)
      = ∫⁻ z in ⋃ k : Fin d → ℤ, latticeCell d k, g z ∂volume := by
        rw [iUnion_latticeCell hcov, Measure.restrict_univ]
    _ ≤ ∑' k : Fin d → ℤ, ∫⁻ z in latticeCell d k, g z ∂volume :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' k : Fin d → ℤ,
          volume (closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
            (gaussianMass beta d * bolLocalSup beta g k) :=
        ENNReal.tsum_le_tsum hcell
    _ = volume (closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
          (gaussianMass beta d * bolNorm beta g) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, bolNorm]

end

end Boltzmann.Estimates
