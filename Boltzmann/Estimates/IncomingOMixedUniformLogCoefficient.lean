module

public import Boltzmann.Estimates.OriginalTwoTopSerialUniformLogCoefficient
public import Boltzmann.Estimates.OriginalTwoTopUniformLogCoefficient

/-!
# Exact incoming mixed slot coefficients and uniform logarithmic gain



Locked arXiv:2408.07818v3, P9.3(1), complete printed78--79, with the
fixed-constant convention on printed14. This numerical comparison takes
the exact mixed native high/half/small/short coefficient. The slot-zero
small term is the normal-flux coefficient; the other slot uses the
transverse-cylinder coefficient. These are dispatched, never identified
or summed, so no factor two enters the threshold or the conclusion.

The same explicit d/ellHi/tau-only threshold works for both slots and
precedes upsilon, arbitrary real Cstar and endpoint phases. The previous
two numerical comparisons apply exactly to the two displayed expressions;
no source geometry or physical conditional fibers are identified. Both
angular logarithms and all real powers remain, yielding coefficient one
at exponent ((d+1)*max(0,Cstar)+3). This is only coefficient control, not
an L1/source/physicalDelta or complete P9.3/Section6 assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.IncomingOMixedUniformLogCoefficient

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Both exact native mixed slot coefficients obey the SAME coefficient-one
log bound, with the threshold chosen before the slot and support exponent. -/
theorem incoming_mixed_coefficient_toReal_le_log
    {d : ℕ} (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (ellHi : ℕ) (tau : ℝ) (htau : 0 ≤ tau)
    (hsmall :
      let T : ℝ := max 1 (ellHi : ℝ) * tau
      let kappa : ℝ := 2 * max 1 T
      let sigma : ℝ≥0∞ := collisionSphereMeasure d Set.univ
      let q : ℝ := 1 + 1 / Real.log 2
      let D₀ : ℝ := (d : ℝ) * 2 * (2 : ℝ) ^ (d - 1)
      let K_C : ℝ :=
        (2 : ℝ) ^ (d + 1) *
          (D₀ * tau + 2 * kappa * sigma.toReal +
            32 * D₀ * kappa * q ^ 2 + 8 * D₀ * tau * q) +
        D₀ * tau * (2 : ℝ) ^ (d + 1) * (1 + 16 * q) +
        (3 + T) * tau * sigma.toReal * (2 : ℝ) ^ d +
        4 * tau * sigma.toReal * (2 * (3 + T)) ^ (d - 1)
      epsilon ≤ Real.exp (-(max 1 (K_C + sigma.toReal * (2 : ℝ) ^ (d + 1)))))
    (slot : Fin 2) (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (Cstar : ℝ) (z₁ z₇ : PhasePoint d)
    (firstSpeed : ‖z₁.2‖ ≤ |Real.log epsilon| ^ Cstar)
    (lastSpeed : ‖z₇.2‖ ≤ |Real.log epsilon| ^ Cstar) :
    let L := |Real.log epsilon|
    let R := L ^ Cstar
    let T : ℝ := max 1 (ellHi : ℝ) * tau
    let kappa : ℝ := 2 * max 1 T
    let sigma : ℝ≥0∞ := collisionSphereMeasure d Set.univ
    let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
    let W : ℝ≥0∞ := sigma * V
    let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
    let N : ℝ := 1 + L / Real.log 2
    let X : ℝ≥0∞ := D * V
    let Y : ℝ≥0∞ := D * (8 * ENNReal.ofReal N * ENNReal.ofReal (R + ‖z₇.2‖) *
      ENNReal.ofReal (2 * R) ^ (d - 1))
    let c : ℝ≥0∞ := ENNReal.ofReal (‖z₁.2‖ + R) * ENNReal.ofReal (1 : ℝ)
    let g : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ upsilon)
    let Khigh : ℝ≥0∞ := c * (X * ENNReal.ofReal tau +
      2 * ENNReal.ofReal kappa * W + 4 * ENNReal.ofReal N * ENNReal.ofReal kappa * Y +
      Y * ENNReal.ofReal tau)
    let half : ℝ := (2 * R) ^ d + 16 * (1 + upsilon * L / Real.log 2) *
      (R + ‖z₇.2‖) * (2 * R) ^ (d - 1)
    let Khalf : ℝ≥0∞ := c * D * ENNReal.ofReal half * ENNReal.ofReal tau
    let Ksmall : ℝ≥0∞ := if slot = 0 then
        ENNReal.ofReal (3 + T) * ENNReal.ofReal (1 : ℝ) * W * ENNReal.ofReal tau
      else c * sigma * ENNReal.ofReal (2 * R) *
        ENNReal.ofReal (2 * (3 + T)) ^ (d - 1) * ENNReal.ofReal tau
    let Kshort : ℝ≥0∞ := c * W
    (g * (Khigh + Khalf + Ksmall + Kshort)).toReal ≤
      epsilon ^ upsilon * L ^ (((d : ℝ) + 1) * max 0 Cstar + 3) := by
  dsimp only
  split_ifs with firstSlot
  · exact OriginalTwoTopSerialUniformLogCoefficient.original_two_top_serial_coefficient_toReal_le_log
      hd2 he ellHi tau htau hsmall upsilon hupsilon Cstar z₁ z₇ firstSpeed lastSpeed
  · exact OriginalTwoTopUniformLogCoefficient.original_two_top_coefficient_toReal_le_log
      hd2 he ellHi tau htau hsmall upsilon hupsilon Cstar z₁ z₇ firstSpeed lastSpeed

end

end Boltzmann.HardSphere.IncomingOMixedUniformLogCoefficient
