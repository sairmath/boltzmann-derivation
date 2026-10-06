module

public import Boltzmann.Molecule.Definition73LocalVectorDelta

/-!
# The literal vector residuals in Definition 7.3

Locked source: arXiv:2408.07818v3, equations (7.3)--(7.4), printed page 64,
and the vector-coordinate integrations in Proposition 7.5, printed page 66.
The four printed residuals are packaged in the original ordered phase-pair
carrier, with position before velocity for each serial strand. In the C case
the position residual retains its time-dependent velocity shear; it is not
replaced by the outgoing phase minus the serial output.

Their exact zero set is the existing serial-output graph. At fixed incoming
phases and time, the literal residual map is injective and preserves ordinary
outgoing phase volume. Joint continuity and measurability hold at every fixed
real diameter, including zero, in every natural dimension. No unit normal,
contact, strict incoming sign or admissibility hypothesis is required.

This is only the local vector-coordinate block. No scalar radial residual,
full history Jacobian, global Delta product, physical realization, or
incoming-position volume replacement is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory

noncomputable section

/-- The four vector residuals printed in (7.3) and (7.4), ordered as
`((first position, first velocity), (second position, second velocity))`.
The collision position coordinates include their literal time shear. -/
def definition73PrintedVectorResidual {d : ℕ} (kind : AtomKind) (epsilon : ℝ)
    (p : ℝ × (PhasePoint d × PhasePoint d)) (q : PhasePoint d × PhasePoint d) :
    PhasePoint d × PhasePoint d :=
  match kind with
  | .C =>
      let w := definition73ContactNormal epsilon p
      let a := HardSphere.collisionCoefficient p.2.1.2 p.2.2.2 w
      ((q.1.1 - p.2.1.1 + p.1 • (q.1.2 - p.2.1.2),
          q.1.2 - p.2.1.2 + a • w),
        (q.2.1 - p.2.2.1 + p.1 • (q.2.2 - p.2.2.2),
          q.2.2 - p.2.2.2 - a • w))
  | .O =>
      ((q.1.1 - p.2.1.1, q.1.2 - p.2.1.2),
        (q.2.1 - p.2.2.1, q.2.2 - p.2.2.2))

/-- At fixed real diameter, the exact residual is jointly continuous in
the time, both incoming phases, and both outgoing phases. -/
theorem continuous_definition73PrintedVectorResidual {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) :
    Continuous (fun input :
      (ℝ × (PhasePoint d × PhasePoint d)) × (PhasePoint d × PhasePoint d) ↦
      definition73PrintedVectorResidual kind epsilon input.1 input.2) := by
  cases kind <;> unfold definition73PrintedVectorResidual
  · unfold HardSphere.collisionCoefficient definition73ContactNormal
    fun_prop
  · fun_prop

/-- The same literal joint residual map is measurable, without any contact
or nonzero-diameter premise. -/
theorem measurable_definition73PrintedVectorResidual {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) :
    Measurable (fun input :
      (ℝ × (PhasePoint d × PhasePoint d)) × (PhasePoint d × PhasePoint d) ↦
      definition73PrintedVectorResidual kind epsilon input.1 input.2) :=
  (continuous_definition73PrintedVectorResidual kind epsilon).measurable

/-- Vanishing of the actual four vector residuals is exactly the original
ordered serial-output equation. No radial contact equation is included. -/
theorem definition73PrintedVectorResidual_eq_zero_iff {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ)
    (p : ℝ × (PhasePoint d × PhasePoint d)) (q : PhasePoint d × PhasePoint d) :
    definition73PrintedVectorResidual kind epsilon p q = 0 ↔
      q = definition73SerialOutput kind epsilon p := by
  cases kind
  · simpa [definition73PrintedVectorResidual, Prod.ext_iff,
      and_assoc, and_left_comm, and_comm] using
      definition73_collision_constraints_iff epsilon p q
  · simpa [definition73PrintedVectorResidual, Prod.ext_iff,
      and_assoc, and_left_comm, and_comm] using
      definition73_overlap_constraints_iff epsilon p q

/-- At each fixed incoming phase pair and time, the printed residuals
preserve the actual outgoing phase volume, with scalar one. -/
theorem measurePreserving_definition73PrintedVectorResidual {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ)
    (p : ℝ × (PhasePoint d × PhasePoint d)) :
    MeasurePreserving (definition73PrintedVectorResidual kind epsilon p)
      (volume : Measure (PhasePoint d × PhasePoint d))
      (volume : Measure (PhasePoint d × PhasePoint d)) := by
  cases kind
  · exact measurePreserving_definition73CollisionResidual epsilon p
  · exact measurePreserving_definition73OverlapResidual p

/-- The exact fixed-parameter residual map is injective everywhere. The
velocity equations first identify the two velocities, after which the
position shears cancel; no contact or sign assumption is used. -/
theorem injective_definition73PrintedVectorResidual {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ)
    (p : ℝ × (PhasePoint d × PhasePoint d)) :
    Function.Injective (definition73PrintedVectorResidual kind epsilon p) := by
  intro first second h
  have hx₁ := congrArg (fun residual : PhasePoint d × PhasePoint d ↦ residual.1.1) h
  have hv₁ := congrArg (fun residual : PhasePoint d × PhasePoint d ↦ residual.1.2) h
  have hx₂ := congrArg (fun residual : PhasePoint d × PhasePoint d ↦ residual.2.1) h
  have hv₂ := congrArg (fun residual : PhasePoint d × PhasePoint d ↦ residual.2.2) h
  cases kind <;> dsimp only [definition73PrintedVectorResidual] at hx₁ hv₁ hx₂ hv₂
  · have hvelocity₁ : first.1.2 = second.1.2 := by simpa using hv₁
    have hvelocity₂ : first.2.2 = second.2.2 := by simpa using hv₂
    have hposition₁ : first.1.1 = second.1.1 := by
      simpa [hvelocity₁] using hx₁
    have hposition₂ : first.2.1 = second.2.1 := by
      simpa [hvelocity₂] using hx₂
    exact Prod.ext (Prod.ext hposition₁ hvelocity₁) (Prod.ext hposition₂ hvelocity₂)
  · exact Prod.ext
      (Prod.ext (by simpa using hx₁) (by simpa using hv₁))
      (Prod.ext (by simpa using hx₂) (by simpa using hv₂))

end

end Boltzmann.Molecule
