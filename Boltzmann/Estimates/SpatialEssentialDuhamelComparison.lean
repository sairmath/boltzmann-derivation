module

public import Boltzmann.Estimates.FixedVelocityDuhamelOfEssSup
public import Boltzmann.Estimates.IntegralEssSup

/-!
# Actual spatial-essential Duhamel comparison on the literal closed cell

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual Duhamel formula (A.6) and localization in (A.9).
The original finite interval-classical solution is unchanged. The existing
fixed-velocity source theorem proves genuine time integrability before FTC,
and supplies its actual Duhamel equality for every fixed velocity at AE
position. The target density's finite value is identified before the
extended-nonnegative comparison is formed.

Joint measurability of the actual interval collision integrand allows the
proved essential-supremum/integral inequality to be applied with position
restricted to the ORIGINAL CLOSED unit ball. Taking the universal velocity
supremum afterward gives a one-sided comparison, not an interchange identity.
The time measure is exactly restricted to (0,t], where the interval operator
is the actual physical collision operator, including its true certificates.

Only the explicit source essential bound and existing finite classical
solution are used. No norm finiteness, desired evolution inequality, evolved
regularity, all-position formula, or universal-velocity event is assumed.
The collision-side time integral may be infinite. No measurability of the
uncountable velocity supremum is claimed, and no real conversion of that
possibly infinite quantity is made. Zero time and T=0 are included.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set Boltzmann.Estimates
open scoped ENNReal

noncomputable section

/-- The original weighted density's spatial essential supremum on the
literal closed cell is bounded by the free cell and the actual integrated
collision-cell essential bounds, for every fixed velocity. -/
theorem FiniteIntervalClassicalBoltzmannSolution.essSup_position_duhamel_le_of_essSup
    {d : ℕ} {T A b : ℝ} {initial : NonnegativePhaseDensity d}
    {f : TimeDependentDensity d}
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hd : 2 ≤ d) (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) (betaTime : ℝ)
    (k : Fin d → ℤ) (v : Boltzmann.Velocity d) :
    essSup (fun x : Boltzmann.Position d ↦ bolIntegrand betaTime (f t) (x, v))
        (volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) ≤
      essSup (fun x : Boltzmann.Position d ↦
        bolIntegrand betaTime (transportDensity t initial) (x, v))
        (volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) +
      ∫⁻ s in Ioc 0 t, essSup (fun x : Boltzmann.Position d ↦
        maxwellianWeight betaTime (x, v) * ENNReal.ofReal
          |intervalDuhamelIntegrand T f solution.equation.collision_finite t (x, v) s|)
        (volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) := by
  let ν : Measure (Boltzmann.Position d) :=
    volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}
  let W : Boltzmann.Position d → ℝ≥0∞ := fun x ↦ maxwellianWeight betaTime (x, v)
  let H : ℝ × Boltzmann.Position d → ℝ := fun p ↦
    intervalDuhamelIntegrand T f solution.equation.collision_finite t (p.2, v) p.1
  let J : Boltzmann.Position d → ℝ≥0∞ := fun x ↦
    W x * ENNReal.ofReal |∫ s in (0 : ℝ)..t, H (s, x)|
  let U : Boltzmann.Position d → ℝ≥0∞ := fun x ↦
    bolIntegrand betaTime (transportDensity t initial) (x, v)
  have hH : Measurable H := by
    have hcoordinates : Measurable (fun p : ℝ × Boltzmann.Position d ↦
        (p.1, (p.2, v))) := by fun_prop
    exact (solution.measurable_jointIntervalDuhamelIntegrand t).comp hcoordinates
  have hW : Measurable W := by unfold W maxwellianWeight; fun_prop
  have hJ : essSup J ν ≤
      ∫⁻ s in Ioc 0 t, essSup (fun x : Boltzmann.Position d ↦
        W x * ENNReal.ofReal |H (s, x)|) ν := by
    simpa only [J, intervalIntegral.integral_of_le ht.1] using
      essSup_weighted_abs_integral_le_lintegral_essSup
        (volume.restrict (Ioc 0 t)) ν hH hW (fun _ ↦ ENNReal.ofReal_ne_top)
  have hduhamel := solution.forall_velocity_ae_position_duhamel_of_essSup hd hb bound t ht v
  have hpoint : ∀ᵐ x : Boltzmann.Position d ∂ν,
      bolIntegrand betaTime (f t) (x, v) ≤ essSup U ν + essSup J ν := by
    filter_upwards [ae_restrict_of_ae hduhamel,
      ENNReal.ae_le_essSup U, ENNReal.ae_le_essSup J] with x hx hU hJx
    have hupper : f t (x, v) ≤ transportDensity t initial (x, v) +
        ENNReal.ofReal |∫ s in (0 : ℝ)..t, H (s, x)| := by
      calc
        f t (x, v) = ENNReal.ofReal (f t (x, v)).toReal :=
          (solution.ofReal_toReal t ht (x, v)).symm
        _ = ENNReal.ofReal ((transportDensity t initial (x, v)).toReal +
            ∫ s in (0 : ℝ)..t, H (s, x)) := congrArg ENNReal.ofReal hx
        _ ≤ ENNReal.ofReal (transportDensity t initial (x, v)).toReal +
            ENNReal.ofReal (∫ s in (0 : ℝ)..t, H (s, x)) := ENNReal.ofReal_add_le
        _ ≤ _ := add_le_add ENNReal.ofReal_toReal_le
          (ENNReal.ofReal_le_ofReal (le_abs_self _))
    calc
      bolIntegrand betaTime (f t) (x, v) ≤ W x *
          (transportDensity t initial (x, v) +
            ENNReal.ofReal |∫ s in (0 : ℝ)..t, H (s, x)|) :=
        mul_le_mul' le_rfl hupper
      _ = U x + J x := by simp only [mul_add, U, J, W, bolIntegrand]
      _ ≤ _ := add_le_add hU hJx
  exact (essSup_le_of_ae_le _ hpoint).trans (add_le_add le_rfl hJ)

/-- The same exact local comparison with EVERY velocity retained outside
the spatial essential supremum. The collision integral contains the
universal velocity supremum only as an upper envelope; no interchange
identity or uncountable measurable intersection is asserted. -/
theorem FiniteIntervalClassicalBoltzmannSolution.iSup_essSup_position_duhamel_le_of_essSup
    {d : ℕ} {T A b : ℝ} {initial : NonnegativePhaseDensity d}
    {f : TimeDependentDensity d}
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hd : 2 ≤ d) (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) (betaTime : ℝ)
    (k : Fin d → ℤ) :
    (⨆ v : Boltzmann.Velocity d, essSup
      (fun x : Boltzmann.Position d ↦ bolIntegrand betaTime (f t) (x, v))
      (volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) ≤
      (⨆ v : Boltzmann.Velocity d, essSup
        (fun x : Boltzmann.Position d ↦ bolIntegrand betaTime (transportDensity t initial) (x, v))
        (volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) +
      ∫⁻ s in Ioc 0 t, ⨆ v : Boltzmann.Velocity d, essSup
        (fun x : Boltzmann.Position d ↦ maxwellianWeight betaTime (x, v) * ENNReal.ofReal
          |intervalDuhamelIntegrand T f solution.equation.collision_finite t (x, v) s|)
        (volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) := by
  apply iSup_le
  intro v
  apply (solution.essSup_position_duhamel_le_of_essSup hd hb bound t ht betaTime k v).trans
  apply add_le_add
  · exact le_iSup (fun w : Boltzmann.Velocity d ↦ essSup
      (fun x : Boltzmann.Position d ↦ bolIntegrand betaTime (transportDensity t initial) (x, w))
      (volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) v
  · apply lintegral_mono
    intro s
    exact le_iSup (fun w : Boltzmann.Velocity d ↦ essSup
      (fun x : Boltzmann.Position d ↦ maxwellianWeight betaTime (x, w) * ENNReal.ofReal
        |intervalDuhamelIntegrand T f solution.equation.collision_finite t (x, w) s|)
      (volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) v

end

end Boltzmann.Kinetic
