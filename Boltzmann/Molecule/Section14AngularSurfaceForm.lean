module

public import Boltzmann.Molecule.Section14AngularDraw

/-!
# Equations (14.16)--(14.18): the explicit angular surface expression

On the native angular input, the positive-radius contact normal is the
supplied sphere variable. Writing this normal explicitly removes the
division by epsilon BEFORE the zero-radius expression is formed. The
velocities, clocks and flux are independent of radius; only the partner
position is translated. This is a deterministic coordinate tuple using
the existing collision map, not a new measure or kernel.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory CollisionJointReversal
open scoped ENNReal InnerProductSpace

noncomputable section

private def surfacePair {d : ℕ} (kind : AtomKind) (omega : Velocity d)
    (time : ℝ) (first second : PhasePoint d) : PhasePoint d × PhasePoint d :=
  match kind with
  | .C =>
      let v := HardSphere.postVelocity first.2 second.2 omega
      let w := HardSphere.postPartnerVelocity first.2 second.2 omega
      ((first.1 + time • (first.2 - v), v), (second.1 + time • (second.2 - w), w))
  | .O => (first, second)

/-- The paper's surface-coordinate expression, including zero spatial
displacement while retaining the original nonzero collision normal. -/
def section14AngularSurfaceDraw {d : ℕ} (kind : AtomKind) (slot : Fin 2) (epsilon : ℝ)
    (topAnchor : PhasePoint d) (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    PhasePoint d × ((ℝ × (PhasePoint d × PhasePoint d)) × ℝ≥0∞) :=
  let phaseFlip := fun phase : PhasePoint d => match kind with | .C => (phase.1, -phase.2) | .O => phase
  let outputFlip := fun output : ℝ × (PhasePoint d × PhasePoint d) =>
    match kind with | .C => reverseOutput output | .O => output
  let anchor := phaseFlip topAnchor
  let time := parameters.1
  let omega := parameters.2.1
  let velocity := parameters.2.2
  let second := (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
  let recovered := outputFlip (time, surfacePair kind (omega : Velocity d) time anchor second)
  (phaseFlip second,
    ((if slot = 0 then recovered else definition73LocalTimePhaseBranchSwap d recovered),
      ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0)))

private theorem native_normal {d : ℕ} {epsilon : ℝ} (nonzero : epsilon ≠ 0)
    (anchor : PhasePoint d) (time : ℝ) (omega velocity : Velocity d) :
    definition73ContactNormal epsilon
      (time, (anchor, (anchor.1 + time • (anchor.2 - velocity) - epsilon • omega, velocity))) = omega := by
  unfold definition73ContactNormal
  dsimp only
  have separation : anchor.1 - (anchor.1 + time • (anchor.2 - velocity) - epsilon • omega) +
      time • (anchor.2 - velocity) = epsilon • omega := by module
  rw [separation, smul_smul, inv_mul_cancel₀ nonzero, one_smul]

/-- For every positive radius this expression is EXACTLY the native
angular draw already identified with the retained integral. -/
theorem section14AngularDraw_eq_surface {d : ℕ} (kind : AtomKind) (slot : Fin 2)
    {epsilon : ℝ} (positive : 0 < epsilon) (anchor : PhasePoint d)
    (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    section14AngularDraw kind slot epsilon anchor parameters =
      section14AngularSurfaceDraw kind slot epsilon anchor parameters := by
  cases kind
  · unfold section14AngularDraw section14AngularSurfaceDraw
    dsimp only
    rw [show definition73SerialOutput .C epsilon
        (parameters.1, ((anchor.1, -anchor.2),
          (anchor.1 + parameters.1 • (-anchor.2 - parameters.2.2) - epsilon • (parameters.2.1 : Velocity d), parameters.2.2))) =
        surfacePair .C (parameters.2.1 : Velocity d) parameters.1 (anchor.1, -anchor.2)
          (anchor.1 + parameters.1 • (-anchor.2 - parameters.2.2) - epsilon • (parameters.2.1 : Velocity d), parameters.2.2) from
      by simp only [definition73SerialOutput, native_normal positive.ne', surfacePair]]
  · rfl

/-- The complete zero-radius and positive-radius tuples remain measurable
in the literal anchor and angular parameters used by the original source. -/
theorem measurable_section14AngularSurfaceDraw {d : ℕ} (kind : AtomKind) (slot : Fin 2) (epsilon : ℝ) :
    Measurable (fun point : PhasePoint d × (ℝ × (HardSphere.CollisionNormal d × Velocity d)) =>
      section14AngularSurfaceDraw kind slot epsilon point.1 point.2) := by
  cases kind <;> unfold section14AngularSurfaceDraw <;> dsimp only [surfacePair]
  all_goals split_ifs
  all_goals try simp only [reverseOutput, reversePair, definition73LocalTimePhaseBranchSwap_apply, Prod.swap_prod_mk]
  all_goals try simp only [HardSphere.postVelocity, HardSphere.postPartnerVelocity, HardSphere.collisionCoefficient]
  all_goals fun_prop

/-- The original free velocity, both actual backward velocities, clock
and flux do not change when only the diameter changes. -/
theorem section14AngularSurfaceDraw_velocity_clock_flux {d : ℕ}
    (kind : AtomKind) (slot : Fin 2) (first second : ℝ) (anchorFirst anchorSecond : PhasePoint d)
    (sameVelocity : anchorFirst.2 = anchorSecond.2)
    (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    let a := section14AngularSurfaceDraw kind slot first anchorFirst parameters
    let b := section14AngularSurfaceDraw kind slot second anchorSecond parameters
    (a.1.2, a.2.1.1, a.2.1.2.1.2, a.2.1.2.2.2, a.2.2) =
      (b.1.2, b.2.1.1, b.2.1.2.1.2, b.2.1.2.2.2, b.2.2) := by
  rcases anchorFirst with ⟨x, v⟩
  rcases anchorSecond with ⟨y, w⟩
  dsimp only at sameVelocity
  subst w
  cases kind <;> unfold section14AngularSurfaceDraw <;> dsimp only [surfacePair]
  all_goals split_ifs <;> rfl

/-- The only diameter change in the actual surface coordinates is the
literal partner translation; either original slot is retained. -/
theorem section14AngularSurfaceDraw_position_difference {d : ℕ}
    (kind : AtomKind) (slot : Fin 2) (first second : ℝ) (anchorFirst anchorSecond : PhasePoint d)
    (sameVelocity : anchorFirst.2 = anchorSecond.2)
    (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    let a := section14AngularSurfaceDraw kind slot first anchorFirst parameters
    let b := section14AngularSurfaceDraw kind slot second anchorSecond parameters
    let shift := -((first - second) • (parameters.2.1 : Velocity d))
    let displacement := anchorFirst.1 - anchorSecond.1
    a.1.1 - b.1.1 = displacement + shift ∧
      (a.2.1.2.1.1 - b.2.1.2.1.1, a.2.1.2.2.1 - b.2.1.2.2.1) =
        if slot = 0 then (displacement, displacement + shift) else (displacement + shift, displacement) := by
  rcases anchorFirst with ⟨x, v⟩
  rcases anchorSecond with ⟨y, w⟩
  dsimp only at sameVelocity
  subst w
  cases kind <;> unfold section14AngularSurfaceDraw <;> dsimp only [surfacePair]
  all_goals split_ifs
  all_goals try simp only [reverseOutput, reversePair, definition73LocalTimePhaseBranchSwap_apply, Prod.swap_prod_mk]
  all_goals constructor
  all_goals first | module | (apply Prod.ext <;> dsimp only <;> module)

end

end Boltzmann.Molecule
