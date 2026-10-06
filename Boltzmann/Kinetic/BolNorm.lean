module

public import Boltzmann.Kinetic.FreeTransport

/-!
# The `Bol_beta` norm of equation (1.15)

Equation (1.15) defines, for functions on one-particle phase space,

```text
‖f‖_{Bol_beta} := sum over k in Z^d of
                    sup over |x - k| <= sqrt(d) and v in R^d of e^{beta |v|^2} |f(x,v)|
```

a lattice sum of local suprema of a Maxwellian-weighted absolute value.  It is
the norm in which the initial data bound (1.17) and the standing bound (1.29)
are stated. The author clarification retains the Euclidean norm and corrects
the printed unit radius to `sqrt(d)`; the integer lattice is unchanged.

Following the plan, the value is extended nonnegative.  Both the supremum and
the lattice sum can be infinite, and forcing a real value would mean either
carrying finiteness everywhere or silently truncating; the extended value is
taken as primary and a separate predicate records a finite real bound.

Nothing is proved about the norm here beyond what its shape gives: monotonicity
in the function, and the fact that a finite bound in the sense below is exactly
finiteness of the extended value together with that bound.  In particular no
triangle inequality, no completeness, and no relation to the `L^infinity`
Maxwellian bound of (1.16) is claimed.  Those are separate statements and the
plan lists them separately.
-/

@[expose] public section

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The lattice point of `Z^d` at integer coordinates `k`, as a position. -/
def latticePosition (k : Fin d → ℤ) : Boltzmann.Position d :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (k i : ℝ)

/-- The Maxwellian weight `e^{beta |v|^2}` attached to a phase point, as an
extended nonnegative value. -/
def maxwellianWeight (beta : ℝ) (z : Boltzmann.PhasePoint d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (beta * ‖z.2‖ ^ 2))

/-- The weighted absolute value whose local suprema are summed in (1.15). -/
def bolIntegrand (beta : ℝ) (f : Boltzmann.PhasePoint d → ℝ≥0∞)
    (z : Boltzmann.PhasePoint d) : ℝ≥0∞ :=
  maxwellianWeight beta z * f z

/-- The local supremum of the author-corrected (1.15) over the closed
Euclidean ball of radius `sqrt(d)`, taken over all velocities. -/
def bolLocalSup (beta : ℝ) (f : Boltzmann.PhasePoint d → ℝ≥0∞)
    (k : Fin d → ℤ) : ℝ≥0∞ :=
  ⨆ z : {z : Boltzmann.PhasePoint d // ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)},
    bolIntegrand beta f z.1

/-- The `Bol_beta` norm of equation (1.15), as an extended nonnegative value. -/
def bolNorm (beta : ℝ) (f : Boltzmann.PhasePoint d → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k : Fin d → ℤ, bolLocalSup beta f k

/-- Monotonicity in the function, which holds pointwise at every stage of the
definition. -/
theorem bolNorm_mono {beta : ℝ} {f g : Boltzmann.PhasePoint d → ℝ≥0∞}
    (h : ∀ z, f z ≤ g z) : bolNorm beta f ≤ bolNorm beta g := by
  refine ENNReal.tsum_le_tsum fun k ↦ ?_
  refine iSup_mono fun z ↦ ?_
  unfold bolIntegrand
  exact mul_le_mul' le_rfl (h z.1)

/-- The `Bol_beta` norm of a signed real-valued function.

Equation (1.15) prints `|f(x,v)|` inside the supremum, so a function that takes
both signs has a `Bol` norm without any further convention.  The densities of
this development are extended nonnegative, for which the absolute value is
invisible, but the errors of Section 14 are differences and are genuinely
signed; this is the norm those statements use. -/
def bolNormReal (beta : ℝ) (f : Boltzmann.PhasePoint d → ℝ) : ℝ≥0∞ :=
  bolNorm beta fun z ↦ ENNReal.ofReal |f z|

/-- On a nonnegative function the absolute value drops out, so the signed norm
agrees with the extended-nonnegative one. -/
theorem bolNormReal_of_nonneg {beta : ℝ} {f : Boltzmann.PhasePoint d → ℝ}
    (hf : ∀ z, 0 ≤ f z) :
    bolNormReal beta f = bolNorm beta fun z ↦ ENNReal.ofReal (f z) := by
  unfold bolNormReal
  congr 1
  funext z
  rw [abs_of_nonneg (hf z)]

/-- The signed norm is monotone in the function, through the absolute value. -/
theorem bolNormReal_mono {beta : ℝ} {f g : Boltzmann.PhasePoint d → ℝ}
    (h : ∀ z, |f z| ≤ |g z|) : bolNormReal beta f ≤ bolNormReal beta g :=
  bolNorm_mono fun z ↦ ENNReal.ofReal_le_ofReal (h z)

/-- A finite real bound on the `Bol_beta` norm, in the sense used by the source
in equations (1.17) and (1.29).

Stated separately from the norm so that the extended value stays primary: the
bound asserts both that the norm is finite and what it is bounded by. -/
def BolNormBounded (beta : ℝ) (f : Boltzmann.PhasePoint d → ℝ≥0∞)
    (bound : ℝ) : Prop :=
  bolNorm beta f ≤ ENNReal.ofReal bound

theorem bolNorm_ne_top_of_bounded {beta bound : ℝ}
    {f : Boltzmann.PhasePoint d → ℝ≥0∞}
    (h : BolNormBounded beta f bound) : bolNorm beta f ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

/-- The bound transfers along pointwise domination. -/
theorem BolNormBounded.mono {beta bound : ℝ}
    {f g : Boltzmann.PhasePoint d → ℝ≥0∞}
    (h : BolNormBounded beta g bound) (hfg : ∀ z, f z ≤ g z) :
    BolNormBounded beta f bound :=
  le_trans (bolNorm_mono hfg) h

end

end Boltzmann.Kinetic
