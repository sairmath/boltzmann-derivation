module

public import Boltzmann.Kinetic.BolLocalizationGeometry
public import Boltzmann.Estimates.LatticeBallsCoverDimension

/-!
# Exact nearby-lattice localization for the density part of Appendix A

Source: complete printed pages 188--189 of locked arXiv:2408.07818v3,
especially the spatial shift y = x - (t - s) v in (A.9).
The author-corrected Euclidean radius-sqrt(d) cells and their pointwise
bolLocalSup are retained. Coverage is proved for every dimension.

The displacement bound gives the explicit neighboring-center radius R+2(d+1).
Every velocity at the shifted position is allowed, including either
outgoing collision velocity. No essential bound is promoted to pointwise,
and no continuity, collision estimate, lattice counting bound, dyadic
summability, or Bol-norm propagation is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The exact Euclidean neighboring-center set is genuinely finite, in
every dimension and at every real radius. This is not yet a count bound. -/
theorem finite_latticePosition_neighborhood (k : Fin d → ℤ) (R : ℝ) :
    {j : Fin d → ℤ | ‖latticePosition j - latticePosition k‖ ≤ R}.Finite := by
  apply (Set.Finite.pi' (fun i : Fin d =>
    Set.finite_Icc (k i - Int.ceil R) (k i + Int.ceil R))).subset
  intro j hj i
  have coordinate : |(j i : ℝ) - (k i : ℝ)| ≤ R := by
    have component := PiLp.norm_apply_le (latticePosition j - latticePosition k) i
    have component' : |(j i : ℝ) - (k i : ℝ)| ≤
        ‖latticePosition j - latticePosition k‖ := by
      simpa [latticePosition, Real.norm_eq_abs] using component
    exact component'.trans hj
  have sides := abs_le.mp (coordinate.trans (Int.le_ceil R))
  constructor
  · have lower : (k i : ℝ) - (Int.ceil R : ℝ) ≤ (j i : ℝ) := by linarith [sides.1]
    exact_mod_cast lower
  · have upper : (j i : ℝ) ≤ (k i : ℝ) + (Int.ceil R : ℝ) := by linarith [sides.2]
    exact_mod_cast upper

/-- A bounded spatial displacement enters a genuine neighboring lattice
cell. The weighted density is controlled by the original local suprema
over precisely the radius R+2(d+1) neighboring-center carrier. -/
theorem bolIntegrand_shift_le_tsum_bolLocalSup
    (hcover : LatticeBallsCover d) {beta R : ℝ}
    (f : Boltzmann.PhasePoint d → ℝ≥0∞) (k : Fin d → ℤ)
    (x h : Boltzmann.Position d) (u : Boltzmann.Velocity d)
    (hx : ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)) (hh : ‖h‖ ≤ R) :
    bolIntegrand beta f (x + h, u) ≤
      ∑' j : {j : Fin d → ℤ //
        ‖latticePosition j - latticePosition k‖ ≤ R + 2 * ((d : ℝ) + 1)},
        bolLocalSup beta f j.1 := by
  obtain ⟨j, hj⟩ := hcover (x + h)
  have nearby : ‖latticePosition j - latticePosition k‖ ≤ R + 2 * ((d : ℝ) + 1) := by
    have first : ‖latticePosition j - (x + h)‖ ≤ Real.sqrt (d : ℝ) := by
      rw [norm_sub_rev]
      exact hj
    have second := norm_sub_le_norm_sub_add_norm_sub (x + h) x (latticePosition k)
    rw [add_sub_cancel_left] at second
    have total := norm_sub_le_norm_sub_add_norm_sub
      (latticePosition j) (x + h) (latticePosition k)
    linarith only [first, second, total, hx, hh, bolLocalization_sqrt_le_dimension_add_one d]
  calc
    bolIntegrand beta f (x + h, u) ≤ bolLocalSup beta f j :=
      le_iSup (fun z : {z : Boltzmann.PhasePoint d //
        ‖z.1 - latticePosition j‖ ≤ Real.sqrt (d : ℝ)} => bolIntegrand beta f z.1)
        ⟨(x + h, u), hj⟩
    _ ≤ ∑' j : {j : Fin d → ℤ //
        ‖latticePosition j - latticePosition k‖ ≤ R + 2 * ((d : ℝ) + 1)},
        bolLocalSup beta f j.1 := ENNReal.le_tsum
          (f := fun q : {q : Fin d → ℤ //
            ‖latticePosition q - latticePosition k‖ ≤ R + 2 * ((d : ℝ) + 1)} => bolLocalSup beta f q.1)
          ⟨j, nearby⟩

/-- The exact characteristic displacement in (A.9), retaining an arbitrary
velocity u at the shifted position rather than conflating it with v. -/
theorem bolIntegrand_characteristic_shift_le_tsum_bolLocalSup
    (hcover : LatticeBallsCover d) {beta r R : ℝ}
    (f : Boltzmann.PhasePoint d → ℝ≥0∞) (k : Fin d → ℤ)
    (x : Boltzmann.Position d) (v u : Boltzmann.Velocity d)
    (hx : ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)) (hshift : |r| * ‖v‖ ≤ R) :
    bolIntegrand beta f (x - r • v, u) ≤
      ∑' j : {j : Fin d → ℤ //
        ‖latticePosition j - latticePosition k‖ ≤ R + 2 * ((d : ℝ) + 1)},
        bolLocalSup beta f j.1 := by
  simpa only [sub_eq_add_neg] using
    bolIntegrand_shift_le_tsum_bolLocalSup hcover f k x (-(r • v)) u hx
      (by simpa only [norm_neg, norm_smul, Real.norm_eq_abs] using hshift)

end

end Boltzmann.Estimates
