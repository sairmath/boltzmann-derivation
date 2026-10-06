module

public import Boltzmann.Molecule.Definition73LocalVectorDelta
public import Boltzmann.HardSphere.SphereMeasure

/-!
# Literal angular positions and conservative drift bounds

Locked arXiv:2408.07818v3, the original ordered
coordinates (9.1), angular formula (9.5), and the position paragraph in
the proof of Proposition 9.2, complete printed pages 75--78.

The existing C serial-output geometry, together with the literal O
identity, gives the exact two transported positions on the SAME angular
input: x1 + time*v1 and x1 + time*v1 - epsilon*omega. No independently
chosen output, normal equation or source-support hypothesis is supplied.

The triangle bounds retain signed time and every real epsilon by using
abs epsilon; nonnegative epsilon gives the printed epsilon + rho bound.
The selected phases below are literal members of the original angular
input/output tuple, not replacement edge coordinates. All dimensions and
zero radii are retained. There is no measure, time-volume gain, source-AE
transfer, or unrestricted Delta assertion. In particular these algebraic
bounds can be trivial for the excluded O serial cases: they do not remove
the paper's restrictions on which position conditions yield a gain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualAngularPositionReadbacks

open scoped InnerProductSpace

noncomputable section

/-- Both actual atom kinds preserve their serial transported positions.
On the angular input the second position is exactly the first common
point minus epsilon times the original normal, with its original sign. -/
theorem serialOutput_angular_transported_positions
    {d : ℕ} (kind : AtomKind) (epsilon : ℝ) (z₁ : PhasePoint d)
    (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
    let z₂ : PhasePoint d :=
      (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
    let q := definition73SerialOutput kind epsilon (time, (z₁, z₂))
    z₂.1 + time • z₂.2 = z₁.1 + time • z₁.2 - epsilon • (omega : Velocity d) ∧
    q.1.1 + time • q.1.2 = z₁.1 + time • z₁.2 ∧
    q.2.1 + time • q.2.2 = z₁.1 + time • z₁.2 - epsilon • (omega : Velocity d) := by
  let z₂ : PhasePoint d :=
    (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
  have second_position : z₂.1 + time • z₂.2 =
      z₁.1 + time • z₁.2 - epsilon • (omega : Velocity d) := by
    dsimp only [z₂]
    module
  refine ⟨second_position, ?_⟩
  cases kind with
  | C =>
    have geometry := definition73SerialOutput_collision_geometry epsilon (time, (z₁, z₂))
    have first := congrArg Prod.fst geometry.1
    have second := congrArg Prod.fst geometry.2
    change (definition73SerialOutput .C epsilon (time, (z₁, z₂))).1.1 +
      time • (definition73SerialOutput .C epsilon (time, (z₁, z₂))).1.2 =
      z₁.1 + time • z₁.2 at first
    change (definition73SerialOutput .C epsilon (time, (z₁, z₂))).2.1 +
      time • (definition73SerialOutput .C epsilon (time, (z₁, z₂))).2.2 =
      z₂.1 + time • z₂.2 at second
    exact ⟨first, second.trans second_position⟩
  | O =>
    exact ⟨rfl, second_position⟩

private theorem angular_transported_distance_le
    {d : ℕ} (kind : AtomKind) (epsilon : ℝ) (z₁ : PhasePoint d)
    (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d)
    (left right : PhasePoint d)
    (left_mem :
      let z₂ : PhasePoint d :=
        (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
      let q := definition73SerialOutput kind epsilon (time, (z₁, z₂))
      left = z₁ ∨ left = z₂ ∨ left = q.1 ∨ left = q.2)
    (right_mem :
      let z₂ : PhasePoint d :=
        (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
      let q := definition73SerialOutput kind epsilon (time, (z₁, z₂))
      right = z₁ ∨ right = z₂ ∨ right = q.1 ∨ right = q.2) :
    ‖(left.1 + time • left.2) - (right.1 + time • right.2)‖ ≤ |epsilon| := by
  let z₂ : PhasePoint d :=
    (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
  let q := definition73SerialOutput kind epsilon (time, (z₁, z₂))
  let common := z₁.1 + time • z₁.2
  have positions := serialOutput_angular_transported_positions kind epsilon z₁ time omega v₂
  have endpoint (phase : PhasePoint d)
      (member : phase = z₁ ∨ phase = z₂ ∨ phase = q.1 ∨ phase = q.2) :
      phase.1 + time • phase.2 = common ∨
        phase.1 + time • phase.2 = common - epsilon • (omega : Velocity d) := by
    rcases member with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr positions.1
    · exact Or.inl positions.2.1
    · exact Or.inr positions.2.2
  have radius : ‖epsilon • (omega : Velocity d)‖ = |epsilon| := by
    rw [norm_smul, Real.norm_eq_abs, HardSphere.CollisionNormal.norm_coe, mul_one]
  rcases endpoint left left_mem with hl | hl <;>
    rcases endpoint right right_mem with hr | hr
  · rw [hl, hr, sub_self, norm_zero]
    exact abs_nonneg _
  · rw [hl, hr, show common - (common - epsilon • (omega : Velocity d)) =
        epsilon • (omega : Velocity d) by abel, radius]
  · rw [hl, hr, show (common - epsilon • (omega : Velocity d)) - common =
        -(epsilon • (omega : Velocity d)) by abel, norm_neg, radius]
  · rw [hl, hr, sub_self, norm_zero]
    exact abs_nonneg _

/-- Proximity of a literal non-anchor angular slot to an external center
implies the conservative drift bound used before the paper's time/velocity
decomposition. It is not itself a volume gain, including in trivial O cases. -/
theorem angular_external_position_drift_le
    {d : ℕ} (kind : AtomKind) (epsilon : ℝ) (z₁ : PhasePoint d)
    (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d)
    (phase : PhasePoint d) (center : Position d) (rho : ℝ)
    (member :
      let z₂ : PhasePoint d :=
        (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
      let q := definition73SerialOutput kind epsilon (time, (z₁, z₂))
      phase = z₂ ∨ phase = q.1 ∨ phase = q.2)
    (close : ‖phase.1 - center‖ ≤ rho) :
    ‖(z₁.1 - center) + time • (z₁.2 - phase.2)‖ ≤ |epsilon| + rho := by
  have distance := angular_transported_distance_le kind epsilon z₁ time omega v₂
    z₁ phase (Or.inl rfl) (Or.inr member)
  have decomposition : (z₁.1 - center) + time • (z₁.2 - phase.2) =
      ((z₁.1 + time • z₁.2) - (phase.1 + time • phase.2)) +
        (phase.1 - center) := by module
  rw [decomposition]
  exact (norm_add_le _ _).trans (add_le_add distance close)

/-- Two literal angular positions within rho give the exact signed-time
relative-velocity drift bound. The factor is abs time, not a nonnegative
clock assumption. No claim that every such pair yields a gain is made. -/
theorem angular_pair_position_drift_le
    {d : ℕ} (kind : AtomKind) (epsilon : ℝ) (z₁ : PhasePoint d)
    (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d)
    (left right : PhasePoint d) (rho : ℝ)
    (left_mem :
      let z₂ : PhasePoint d :=
        (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
      let q := definition73SerialOutput kind epsilon (time, (z₁, z₂))
      left = z₁ ∨ left = z₂ ∨ left = q.1 ∨ left = q.2)
    (right_mem :
      let z₂ : PhasePoint d :=
        (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
      let q := definition73SerialOutput kind epsilon (time, (z₁, z₂))
      right = z₁ ∨ right = z₂ ∨ right = q.1 ∨ right = q.2)
    (close : ‖left.1 - right.1‖ ≤ rho) :
    |time| * ‖left.2 - right.2‖ ≤ |epsilon| + rho := by
  have distance := angular_transported_distance_le kind epsilon z₁ time omega v₂
    left right left_mem right_mem
  have decomposition : time • (left.2 - right.2) =
      ((left.1 + time • left.2) - (right.1 + time • right.2)) -
        (left.1 - right.1) := by module
  calc
    _ = ‖time • (left.2 - right.2)‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = _ := congrArg norm decomposition
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add distance close)

end

end Boltzmann.Molecule.ActualAngularPositionReadbacks
