module

public import Boltzmann.Kinetic.BolNorm
public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Geometry of the author-corrected Bol localization cells

The closed carrier always has the literal Euclidean radius `sqrt(d)`.
For closure arguments its open carrier uses the same radius in positive
dimension. In dimension zero the whole one-point space is open, so radius
one supplies an open presentation of that same closed carrier.
-/

@[expose] public section

namespace Boltzmann.Kinetic

noncomputable section

/-- An open-ball radius presenting the exact corrected closed cell,
including the one-point position space in dimension zero. -/
def bolLocalizationOpenRadius (d : ℕ) : ℝ :=
  if d = 0 then 1 else Real.sqrt (d : ℝ)

/-- The auxiliary open radius is positive in every dimension. -/
theorem bolLocalizationOpenRadius_pos (d : ℕ) : 0 < bolLocalizationOpenRadius d := by
  by_cases hd : d = 0
  · simp [bolLocalizationOpenRadius, hd]
  · have positive : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
    simpa [bolLocalizationOpenRadius, hd] using Real.sqrt_pos.mpr positive

/-- Changing only the auxiliary radius at dimension zero leaves the actual
closed spatial carrier exactly unchanged. -/
theorem bolLocalization_closedBall_eq_openRadius {d : ℕ} (k : Fin d → ℤ) :
    Metric.closedBall (latticePosition k) (Real.sqrt (d : ℝ)) =
      Metric.closedBall (latticePosition k) (bolLocalizationOpenRadius d) := by
  by_cases hd : d = 0
  · subst d
    ext x
    have same : x = latticePosition k := Subsingleton.elim _ _
    simp [same, bolLocalizationOpenRadius]
  · simp [bolLocalizationOpenRadius, hd]

/-- The corrected closed cell is the closure of the displayed open cell
in every dimension. -/
theorem bolLocalization_closedBall_eq_closure {d : ℕ} (k : Fin d → ℤ) :
    Metric.closedBall (latticePosition k) (Real.sqrt (d : ℝ)) =
      closure (Metric.ball (latticePosition k) (bolLocalizationOpenRadius d)) := by
  rw [closure_ball _ (bolLocalizationOpenRadius_pos d).ne']
  exact bolLocalization_closedBall_eq_openRadius k

/-- Membership in the auxiliary open cell implies membership in the exact
radius-sqrt(d) closed cell. -/
theorem bolLocalization_norm_lt_openRadius_le {d : ℕ}
    {x : Boltzmann.Position d} {k : Fin d → ℤ}
    (h : ‖x - latticePosition k‖ < bolLocalizationOpenRadius d) :
    ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ) := by
  have member : x ∈ Metric.closedBall (latticePosition k) (bolLocalizationOpenRadius d) :=
    Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using h.le)
  rw [← bolLocalization_closedBall_eq_openRadius k] at member
  simpa only [Metric.mem_closedBall, dist_eq_norm] using member

/-- A natural dimension-dependent enlargement used to count neighboring
integer centers. It is only an upper bound, not the norm's actual radius. -/
theorem bolLocalization_sqrt_le_dimension_add_one (d : ℕ) :
    Real.sqrt (d : ℝ) ≤ (d : ℝ) + 1 := by
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg d), Real.sqrt_nonneg (d : ℝ),
    sq_nonneg (Real.sqrt (d : ℝ) - 1)]

end

end Boltzmann.Kinetic
