module

public import Boltzmann.Statistical.KnownSliceInitialRegularity
public import Boltzmann.Kinetic.IntervalClassicalTimeShift
public import Boltzmann.Main.TheoremOneClassicalLocalConstruction
public import Boltzmann.Main.LocalClassicalAEComparison
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# A uniform genuine spatial-differentiability restart for the same density

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual equation (1.13), initial joint norm (1.17), and
the spatial derivative discussion in Appendix A.

One positive numerical step is chosen from the fixed original weight
and finite JOINT norm bound BEFORE the specified solution or restart
time. At a slice with genuinely known spatial differentiability, the
actual normalized density and the joint literal gradient bound supply
the exact initial regularity at half that weight. The local constructor
then provides a true differentiable classical comparison solution.

The specified solution is literally shifted in time. Actual local
source uniqueness gives spatial-AE equality separately at each time and
velocity. Continuity of BOTH spatial slices upgrades this to equality
of their whole functions BEFORE genuine derivatives are transferred.
No equality at exceptional positions of an original noncontinuous
representative is inferred.

The restart uses the SAME fixed-weight joint bound each time, not the
weaker endpoint weight of a previous comparison solution. No evolving
derivative, desired equality, derivative continuity, time-integrability
or new reserve is assumed. Closed endpoints and the zero remaining
interval are retained. Finite-grid continuation is a separate consumer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Statistical Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A genuine known differentiability slice propagates for one positive
step uniform in the SAME solution and restart time. The step depends only
on the numerical weight and finite joint bound, before all solution data. -/
theorem exists_pos_uniform_classical_spatial_differentiability_restart
    {d : ℕ} {beta : ℝ} {M : ℝ≥0∞}
    (hbeta : 0 < beta) (hM : M ≠ ⊤)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (T A : ℝ) (initial : NonnegativePhaseDensity d) (q : TimeDependentDensity d),
        FiniteIntervalClassicalBoltzmannSolution T initial q →
        (∀ s ∈ paperSolutionTimeInterval T, totalMass (q s) = 1) →
        (∀ s ∈ paperSolutionTimeInterval T, ∀ v : Velocity d,
          Continuous (fun x : Position d => q s (x,v))) →
        (∀ s ∈ paperSolutionTimeInterval T, ∀ z : PhasePoint d,
          q s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-beta*‖z.2‖^2))) →
        (∀ s ∈ paperSolutionTimeInterval T,
          bolNorm beta (q s) + bolNorm beta (fun z : PhasePoint d => ENNReal.ofReal
            ‖gradient (fun x : Position d => (q s (x,z.2)).toReal) z.1‖) ≤ M) →
        ∀ a ∈ paperSolutionTimeInterval T,
          (∀ z : PhasePoint d,
            DifferentiableAt ℝ (fun x : Position d => (q a (x,z.2)).toReal) z.1) →
          ∀ u ∈ Icc 0 (min delta (T-a)), ∀ z : PhasePoint d,
            DifferentiableAt ℝ (fun x : Position d => (q (a+u) (x,z.2)).toReal) z.1 := by
  obtain ⟨delta, hdelta, hbase, hconstruct⟩ :=
    theoremOneClassical_exists_pos_local_solution_density_gradient_bolNorm
      (d := d) (beta := beta/2) (Bsrc := M.toReal) (half_pos hbeta) hcover
  refine ⟨delta, hdelta, ?_⟩
  intro T A initial q solution hmass hspatial source hjoint a ha hdiff
  obtain ⟨p, hp, regularity⟩ :=
    exists_probabilityDensity_initialRegularity_of_joint_gradient_bound
      (beta := beta) (M := M) (q a) (solution.measurable_on_interval a ha)
      (hmass a ha) (solution.finite_on_interval a ha) hdiff hM (hjoint a ha)
  obtain ⟨g, D, _, hgfinite, _, _, hgcap, _, _, _, _, _, hgspatial,
      _, _, _, _, _, _, _, _, _, hgactual, hgclassical, _⟩ := hconstruct p regularity
  have htwice : 2*(beta/2) = beta := by ring
  let R := min delta (T-a)
  have hR : 0 ≤ R := le_min hdelta.le (sub_nonneg.mpr ha.2)
  have hRdelta : R ≤ delta := min_le_left _ _
  have hRT : R ≤ T-a := min_le_right _ _
  have hshift : FiniteIntervalClassicalBoltzmannSolution (T-a) p
      (fun s z => q (a+s) z) := by
    rw [hp]
    exact solution.shift_time ha.1 (by linarith)
  have hmem (s : ℝ) (hs : s ∈ paperSolutionTimeInterval (T-a)) :
      a+s ∈ paperSolutionTimeInterval T := ⟨add_nonneg ha.1 hs.1, by linarith [hs.2]⟩
  have hbound : maxwellianEssSupBound (beta/2) A (fun s z => q (a+s) z) (T-a) := by
    apply maxwellianEssSupBound_of_sup
    intro s hs z
    have hinverse : maxwellianWeight beta z *
        ENNReal.ofReal (Real.exp (-beta*‖z.2‖^2)) = 1 := by
      rw [maxwellianWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      simp
    rw [htwice]
    calc maxwellianWeight beta z * q (a+s) z
        ≤ maxwellianWeight beta z * (ENNReal.ofReal A *
            ENNReal.ofReal (Real.exp (-beta*‖z.2‖^2))) :=
          mul_le_mul' le_rfl (source (a+s) (hmem s hs) z)
      _ = ENNReal.ofReal A * (maxwellianWeight beta z *
            ENNReal.ofReal (Real.exp (-beta*‖z.2‖^2))) := by ring
      _ = ENNReal.ofReal A := by rw [hinverse, mul_one]
  have hcap : ∀ s ∈ paperSolutionTimeInterval delta, ∀ z : PhasePoint d,
      g s z ≤ ENNReal.ofReal (max M.toReal 0+1) *
        ENNReal.ofReal (Real.exp (-(beta-(beta/2)*s)*‖z.2‖^2)) := by
    simpa only [paperSolutionTimeInterval, htwice] using hgcap
  have hbaseR : beta/2 ≤ beta-(beta/2)*R := by
    simpa only [htwice] using hbase R ⟨hR, hRdelta⟩
  have hequal := theoremOneClassical_ae_eq_local_gaussian_solution
    (d := d) (beta := beta/2) (Told := T-a) (Tq := delta) (R := R)
    (b := beta/2) (c := beta/2) (beta0 := beta) (Aold := A)
    (Aq := max M.toReal 0+1) (Bsrc := M.toReal)
    p hshift hgclassical hd hcover hR hRT hRdelta
    (half_pos hbeta) (half_pos hbeta).le hbaseR (by rw [htwice]) hbound regularity hcap
  intro u hu z
  have huR : u ∈ paperSolutionTimeInterval R := hu
  have hudelta : u ∈ paperSolutionTimeInterval delta := ⟨hu.1, hu.2.trans hRdelta⟩
  have huT : u ∈ paperSolutionTimeInterval (T-a) := ⟨hu.1, hu.2.trans hRT⟩
  have hgcontinuous : Continuous (fun x : Position d => g u (x,z.2)) := by
    have hreal := (hgspatial u hudelta z.2).continuous
    have hback : (fun x : Position d => ENNReal.ofReal ((g u (x,z.2)).toReal)) =
        (fun x : Position d => g u (x,z.2)) :=
      funext (fun x => ENNReal.ofReal_toReal (hgfinite u (x,z.2)))
    rw [← hback]
    exact ENNReal.continuous_ofReal.comp hreal
  have hfunction : (fun x : Position d => q (a+u) (x,z.2)) =
      (fun x : Position d => g u (x,z.2)) :=
    Measure.eq_of_ae_eq (hequal u huR z.2) (hspatial (a+u) (hmem u huT) z.2) hgcontinuous
  have hrealfunction : (fun x : Position d => (q (a+u) (x,z.2)).toReal) =
      (fun x : Position d => (g u (x,z.2)).toReal) := by
    funext x
    exact congrArg ENNReal.toReal (congrFun hfunction x)
  rw [hrealfunction]
  exact (hgactual u hudelta z).differentiableAt

end

end Boltzmann.Main
