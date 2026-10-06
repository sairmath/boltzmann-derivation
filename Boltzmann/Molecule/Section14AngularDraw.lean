module

public import Boltzmann.Molecule.Section14BackwardPairSlots

/-!
# Section 14: the literal angular draw in either original branch slot

This deterministic tuple records the existing formula's free top phase,
ordered backward output, signed time and single incoming flux. It is not
a kernel. Its free velocity has the original angular velocity norm, even
for C's velocity reversal; original signed clocks stay explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory CollisionJointReversal
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The exact free phase, actual ordered backward output and one flux of
the two-slot formula, at the original supplied anchor. -/
def section14AngularDraw {d : ℕ} (kind : AtomKind) (slot : Fin 2) (epsilon : ℝ)
    (topAnchor : PhasePoint d) (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    PhasePoint d × ((ℝ × (PhasePoint d × PhasePoint d)) × ℝ≥0∞) :=
  let phaseFlip := fun phase : PhasePoint d =>
    match kind with | .C => (phase.1, -phase.2) | .O => phase
  let outputFlip := fun output : ℝ × (PhasePoint d × PhasePoint d) =>
    match kind with | .C => reverseOutput output | .O => output
  let anchor := phaseFlip topAnchor
  let time := parameters.1
  let omega := parameters.2.1
  let velocity := parameters.2.2
  let second :=
    (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
  let recovered := outputFlip (time, definition73SerialOutput kind epsilon (time, (anchor, second)))
  (phaseFlip second,
    ((if slot = 0 then recovered else definition73LocalTimePhaseBranchSwap d recovered),
      ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0)))

/-- The same native draw is jointly measurable in its anchor and all
three angular parameters; no contact-support premise is required. -/
theorem measurable_section14AngularDraw {d : ℕ} (kind : AtomKind) (slot : Fin 2) (epsilon : ℝ) :
    Measurable (fun point : PhasePoint d × (ℝ × (HardSphere.CollisionNormal d × Velocity d)) =>
      section14AngularDraw kind slot epsilon point.1 point.2) := by
  let phaseFlip := fun phase : PhasePoint d =>
    match kind with | .C => (phase.1, -phase.2) | .O => phase
  have hphaseFlip : Measurable phaseFlip := by cases kind <;> dsimp only [phaseFlip] <;> fun_prop
  let second := fun point : PhasePoint d × (ℝ × (HardSphere.CollisionNormal d × Velocity d)) =>
    ((phaseFlip point.1).1 + point.2.1 • ((phaseFlip point.1).2 - point.2.2.2) -
      epsilon • (point.2.2.1 : Velocity d), point.2.2.2)
  have hsecond : Measurable second := by dsimp only [second]; fun_prop
  let input := fun point : PhasePoint d × (ℝ × (HardSphere.CollisionNormal d × Velocity d)) =>
    (point.2.1, (phaseFlip point.1, second point))
  have hinput : Measurable input := by dsimp only [input]; fun_prop
  have houtput := (continuous_definition73SerialOutput kind epsilon).measurable.comp hinput
  have htimeOutput := measurable_snd.fst.prodMk houtput
  have hflux : Measurable (fun point : PhasePoint d × (ℝ × (HardSphere.CollisionNormal d × Velocity d)) =>
      ENNReal.ofReal (-min (⟪(phaseFlip point.1).2 - point.2.2.2, (point.2.2.1 : Velocity d)⟫_ℝ) 0)) := by fun_prop
  cases kind <;> unfold section14AngularDraw <;> dsimp only
  · split_ifs
    · exact (hphaseFlip.comp hsecond).prodMk ((measurable_reverseOutput.comp htimeOutput).prodMk hflux)
    · exact (hphaseFlip.comp hsecond).prodMk
        (((definition73LocalTimePhaseBranchSwap d).measurable.comp
          (measurable_reverseOutput.comp htimeOutput)).prodMk hflux)
  · split_ifs
    · exact (hphaseFlip.comp hsecond).prodMk (htimeOutput.prodMk hflux)
    · exact (hphaseFlip.comp hsecond).prodMk
        (((definition73LocalTimePhaseBranchSwap d).measurable.comp htimeOutput).prodMk hflux)

/-- C reverses the real clock and O retains it; branch-slot exchange never
changes that original signed clock. -/
theorem section14AngularDraw_time {d : ℕ} (kind : AtomKind) (slot : Fin 2) (epsilon : ℝ)
    (anchor : PhasePoint d) (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    (section14AngularDraw kind slot epsilon anchor parameters).2.1.1 =
      match kind with | .C => -parameters.1 | .O => parameters.1 := by
  cases kind <;> unfold section14AngularDraw <;> dsimp only <;> split_ifs <;> rfl

/-- Each original free velocity has exactly the norm of its own angular
velocity variable, including the reverse-C orientation. -/
theorem section14AngularDraw_free_velocity_norm {d : ℕ}
    (kind : AtomKind) (slot : Fin 2) (epsilon : ℝ)
    (anchor : PhasePoint d) (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    ‖(section14AngularDraw kind slot epsilon anchor parameters).1.2‖ = ‖parameters.2.2‖ := by
  cases kind
  · exact norm_neg _
  · rfl

end

end Boltzmann.Molecule
