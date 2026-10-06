module

public import Boltzmann.Estimates.Section92ActualGoodThreeEventVolume
public import Boltzmann.Molecule.ActualTopCAngularVariables

/-!
# The slot phases of the fold's `{3}` chart and the good-`{3}` chart events

Locked arXiv:2408.07818v3: Proposition 9.1(2), (9.1), (9.5), (9.12)--(9.13),
printed pp. 75--77; Proposition 9.2(1), (9.14), (9.21) and the position
paragraph after (9.21), printed pp. 77--78; Definition 9.4(3a), (9.46),
printed pp. 83--84.

In the chart `θ = (t, (ω, v))` of the fold's `{3}` step, with fixed end
`z₁ = (x₁, v₁)`, `u = v₁ - v`, `P = (u · ω) ω`, the four ends of the atom are
(slot `0` the fixed end, `1` the partner on the same side, `2` the end serial
with the fixed end, `3` the end serial with the partner)

* C atom: `z₁`, `(x₁ + t u + s, v)`, `(x₁ + t P, v₁ - P)`, `(x₁ + t (u - P) + s, v + P)`
  (`cPhases z₁ s θ`), where `s = -ε ω` in the retained-bottom chart and
  `s = +ε ω` in the fixed-top chart (`serialOutput_C_minus`, `serialOutput_C_plus`:
  the Definition 7.3 output (7.3) of the chart partner, with contact normal `±ω`);
* O atom: `z₁`, `z₂`, `z₁`, `z₂` with `z₂ = (x₁ + t u - ε ω, v)` (`oPhases`; (7.4)).

Positions are the virtual time-zero positions of the all-edge variables
(Definition 7.3); the end positions differ by `t` times velocity
differences, so the position conditions of Definition 9.4 at one atom are
genuine tube constraints, not trivial ones.

For every pair of different slots (C) or non-serial slots (O), closeness of
the velocities or positions puts `θ` in the velocity / position-pair event of
`Section92ActualGoodThreeEventVolume`; closeness of a non-fixed slot (C) or of
a slot not serial with the fixed end (O) to an external center `x*` puts `θ`
in the external event with `c = x₁ - x*`. The radius of the position events
is enlarged by `‖s‖ ≤ ε`.

Nonclaims: pure chart algebra; no molecule, chart parent, support or mass.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualGoodThreeEventChart

open MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere ActualNormalThreeAngularChart
open Section92ActualGoodThreeEventVolume
open scoped ENNReal InnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## Slot phases -/

/-- The four C slot phases in the chart; `shift` is the contact shift `∓ ε ω`. -/
def cPhases (z₁ : PhasePoint d) (shift : Velocity d) (theta : AngularVariables d) :
    Fin 4 → PhasePoint d :=
  ![z₁, (z₁.1 + theta.1 • (z₁.2 - theta.2.2) + shift, theta.2.2),
    (z₁.1 + theta.1 • (⟪z₁.2 - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ •
        (theta.2.1 : Velocity d)),
      z₁.2 - ⟪z₁.2 - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ • (theta.2.1 : Velocity d)),
    (z₁.1 + theta.1 • ((z₁.2 - theta.2.2) -
        ⟪z₁.2 - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ • (theta.2.1 : Velocity d)) +
          shift,
      theta.2.2 +
        ⟪z₁.2 - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ • (theta.2.1 : Velocity d))]

/-- The four O slot phases in the chart. -/
def oPhases (z₁ : PhasePoint d) (shift : Velocity d) (theta : AngularVariables d) :
    Fin 4 → PhasePoint d :=
  ![z₁, (z₁.1 + theta.1 • (z₁.2 - theta.2.2) + shift, theta.2.2), z₁,
    (z₁.1 + theta.1 • (z₁.2 - theta.2.2) + shift, theta.2.2)]

/-- Two slots are serial: `{0, 2}` or `{1, 3}`. -/
def SerialSlots (i j : Fin 4) : Prop :=
  (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)

/-! ## The charts' outputs -/

private theorem contact_normal_of_shift {ε : ℝ} (he : ε ≠ 0) (z₁ : PhasePoint d) (t : ℝ)
    (v n : Velocity d) :
    definition73ContactNormal ε (t, (z₁, (z₁.1 + t • (z₁.2 - v) - ε • n, v))) = n := by
  have displacement :
      z₁.1 - (z₁.1 + t • (z₁.2 - v) - ε • n) + t • (z₁.2 - v) = ε • n := by
    module
  change ε⁻¹ • (z₁.1 - (z₁.1 + t • (z₁.2 - v) - ε • n) + t • (z₁.2 - v)) = n
  rw [displacement, ← mul_smul, inv_mul_cancel₀ he, one_smul]

/-- The Definition 7.3 C output of a chart partner with contact normal `n`. -/
theorem serialOutput_C_of_normal {ε : ℝ} (he : ε ≠ 0) (z₁ : PhasePoint d) (t : ℝ)
    (v n : Velocity d) :
    definition73SerialOutput .C ε (t, (z₁, (z₁.1 + t • (z₁.2 - v) - ε • n, v))) =
      ((z₁.1 + t • (⟪z₁.2 - v, n⟫_ℝ • n), z₁.2 - ⟪z₁.2 - v, n⟫_ℝ • n),
        (z₁.1 + t • ((z₁.2 - v) - ⟪z₁.2 - v, n⟫_ℝ • n) - ε • n,
          v + ⟪z₁.2 - v, n⟫_ℝ • n)) := by
  have normal := contact_normal_of_shift he z₁ t v n
  unfold definition73SerialOutput
  dsimp only
  rw [normal]
  unfold HardSphere.postVelocity HardSphere.postPartnerVelocity HardSphere.collisionCoefficient
  apply Prod.ext <;> apply Prod.ext
  · change z₁.1 + t • (z₁.2 - (z₁.2 - ⟪z₁.2 - v, n⟫_ℝ • n)) =
      z₁.1 + t • (⟪z₁.2 - v, n⟫_ℝ • n)
    congr 2
    abel
  · rfl
  · change (z₁.1 + t • (z₁.2 - v) - ε • n) +
        t • (v - (v + ⟪z₁.2 - v, n⟫_ℝ • n)) =
      z₁.1 + t • ((z₁.2 - v) - ⟪z₁.2 - v, n⟫_ℝ • n) - ε • n
    module
  · rfl

private theorem normalPart_neg (u : Velocity d) (omega : Velocity d) :
    ⟪u, -omega⟫_ℝ • (-omega) = ⟪u, omega⟫_ℝ • omega := by
  rw [inner_neg_right, neg_smul, smul_neg, neg_neg]

/-- The retained-bottom (and normal O) chart partner `(x₁ + t u - ε ω, v)`. -/
theorem minus_partner_eq (ε : ℝ) (z₁ : PhasePoint d) (theta : AngularVariables d) :
    ((z₁.1 + theta.1 • (z₁.2 - theta.2.2) - ε • (theta.2.1 : Velocity d), theta.2.2) :
      PhasePoint d) = cPhases z₁ (-(ε • (theta.2.1 : Velocity d))) theta 1 := by
  simp only [cPhases, Matrix.cons_val_one, Matrix.cons_val_zero, sub_eq_add_neg]

/-- The fixed-top C chart partner `(x₁ + t u + ε ω, v)`. -/
theorem plus_partner_eq (ε : ℝ) (z₁ : PhasePoint d) (theta : AngularVariables d) :
    ActualTopCAngularVariables.partner ε z₁ theta =
      cPhases z₁ (ε • (theta.2.1 : Velocity d)) theta 1 := rfl

/-- C output of the retained-bottom chart: slots `2` and `3` of `cPhases`. -/
theorem serialOutput_C_minus {ε : ℝ} (he : ε ≠ 0) (z₁ : PhasePoint d)
    (theta : AngularVariables d) :
    definition73SerialOutput .C ε (theta.1,
        (z₁, (z₁.1 + theta.1 • (z₁.2 - theta.2.2) - ε • (theta.2.1 : Velocity d),
          theta.2.2))) =
      (cPhases z₁ (-(ε • (theta.2.1 : Velocity d))) theta 2,
        cPhases z₁ (-(ε • (theta.2.1 : Velocity d))) theta 3) := by
  rw [serialOutput_C_of_normal he]
  simp only [cPhases, Matrix.cons_val, sub_eq_add_neg]

/-- C output of the fixed-top chart (contact normal `-ω`): slots `2` and `3`. -/
theorem serialOutput_C_plus {ε : ℝ} (he : ε ≠ 0) (z₁ : PhasePoint d)
    (theta : AngularVariables d) :
    definition73SerialOutput .C ε
        (theta.1, (z₁, ActualTopCAngularVariables.partner ε z₁ theta)) =
      (cPhases z₁ (ε • (theta.2.1 : Velocity d)) theta 2,
        cPhases z₁ (ε • (theta.2.1 : Velocity d)) theta 3) := by
  have partner : ActualTopCAngularVariables.partner ε z₁ theta =
      (z₁.1 + theta.1 • (z₁.2 - theta.2.2) - ε • (-(theta.2.1 : Velocity d)),
        theta.2.2) := by
    change ((z₁.1 + theta.1 • (z₁.2 - theta.2.2) + ε • (theta.2.1 : Velocity d),
      theta.2.2) : PhasePoint d) = _
    rw [smul_neg, sub_neg_eq_add]
  rw [partner, serialOutput_C_of_normal he, normalPart_neg]
  simp only [cPhases, Matrix.cons_val, smul_neg, sub_neg_eq_add]

/-- The O output (7.4) is the incoming pair itself. -/
theorem serialOutput_O_eq (ε : ℝ) (p : ℝ × (PhasePoint d × PhasePoint d)) :
    definition73SerialOutput .O ε p = p.2 := rfl

/-! ## Elementary geometry of the slots -/

private theorem abs_inner_unit_le (w : Velocity d) (omega : CollisionNormal d) :
    |⟪w, (omega : Velocity d)⟫_ℝ| ≤ ‖w‖ := by
  simpa only [CollisionNormal.norm_coe, mul_one] using
    abs_real_inner_le_norm w (omega : Velocity d)

private theorem norm_normalPart (w : Velocity d) (omega : CollisionNormal d) :
    ‖⟪w, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)‖ =
      |⟪w, (omega : Velocity d)⟫_ℝ| := by
  rw [norm_smul, Real.norm_eq_abs, CollisionNormal.norm_coe, mul_one]

private theorem inner_normalPart (w : Velocity d) (omega : CollisionNormal d) :
    ⟪⟪w, (omega : Velocity d)⟫_ℝ • (omega : Velocity d), (omega : Velocity d)⟫_ℝ =
      ⟪w, (omega : Velocity d)⟫_ℝ := by
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, CollisionNormal.norm_coe, one_pow,
    mul_one]

/-- `|u · ω| ≤ ‖u - 2 (u · ω) ω‖`. -/
private theorem coefficient_le_reflected (w : Velocity d) (omega : CollisionNormal d) :
    |⟪w, (omega : Velocity d)⟫_ℝ| ≤
      ‖w - (2 : ℝ) • (⟪w, (omega : Velocity d)⟫_ℝ • (omega : Velocity d))‖ := by
  have inner : ⟪w - (2 : ℝ) • (⟪w, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)),
      (omega : Velocity d)⟫_ℝ = -⟪w, (omega : Velocity d)⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left, inner_normalPart]
    ring
  have := abs_inner_unit_le
    (w - (2 : ℝ) • (⟪w, (omega : Velocity d)⟫_ℝ • (omega : Velocity d))) omega
  rwa [inner, abs_neg] at this

/-- `‖t (u · ω) ω‖ ≤ ‖t w‖` for `w = u` or `w = (u·ω)ω - (u - (u·ω)ω)`. -/
private theorem normalTube_of_projection (t : ℝ) (w P : Velocity d) (omega : CollisionNormal d)
    (inner : ⟪w, (omega : Velocity d)⟫_ℝ = ⟪P, (omega : Velocity d)⟫_ℝ)
    (normal : P = ⟪P, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)) :
    ‖t • P‖ ≤ ‖t • w‖ := by
  rw [norm_smul, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg t)
  rw [normal, norm_normalPart, ← inner]
  exact abs_inner_unit_le w omega

private theorem norm_le_of_shift {x s : Velocity d} {h ε : ℝ} (close : ‖x + s‖ ≤ h)
    (shift : ‖s‖ ≤ ε) : ‖x‖ ≤ h + ε := by
  calc
    ‖x‖ = ‖(x + s) - s‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖x + s‖ + ‖s‖ := norm_sub_le _ _
    _ ≤ h + ε := add_le_add close shift

/-! ## C slots: velocity, position-pair and external events -/

/-- **C velocity pair.** Different slots with velocities within `δ` give the
velocity event (slab or cylinder), by (9.21). -/
theorem cPhases_velocity_mem (z₁ : PhasePoint d) (shift : Velocity d)
    (theta : AngularVariables d) {R delta : ℝ} (speed : ‖theta.2.2‖ ≤ R) {i j : Fin 4}
    (different : i ≠ j)
    (close : ‖(cPhases z₁ shift theta i).2 - (cPhases z₁ shift theta j).2‖ ≤ delta) :
    theta ∈ cVelocityEvent R z₁.2 delta := by
  set omega := theta.2.1
  set u := z₁.2 - theta.2.2
  set P := ⟪u, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)
  have slab : |⟪u, (omega : Velocity d)⟫_ℝ| ≤ delta →
      theta ∈ cVelocityEvent R z₁.2 delta :=
    fun h => Or.inl ⟨speed, h⟩
  have cylinder : ‖u - P‖ ≤ delta → theta ∈ cVelocityEvent R z₁.2 delta :=
    fun h => Or.inr ⟨speed, h⟩
  have byU : ‖u‖ ≤ delta → theta ∈ cVelocityEvent R z₁.2 delta :=
    fun h => slab ((abs_inner_unit_le u omega).trans h)
  have byP : ‖P‖ ≤ delta → theta ∈ cVelocityEvent R z₁.2 delta := fun h => by
    apply slab
    rwa [norm_normalPart] at h
  have byReflect : ‖u - (2 : ℝ) • P‖ ≤ delta →
      theta ∈ cVelocityEvent R z₁.2 delta :=
    fun h => slab ((coefficient_le_reflected u omega).trans h)
  have sym : ‖(cPhases z₁ shift theta j).2 - (cPhases z₁ shift theta i).2‖ ≤ delta := by
    rwa [norm_sub_rev]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl different
    | skip
  all_goals simp only [cPhases, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one] at close sym
  · exact byU close
  · exact byP (by simpa only [sub_sub_cancel] using close)
  · exact cylinder (by rwa [show z₁.2 - (theta.2.2 + P) = u - P by simp only [u]; abel] at close)
  · exact byU sym
  · exact cylinder (by
      rwa [show theta.2.2 - (z₁.2 - P) = -(u - P) by simp only [u]; abel, norm_neg] at close)
  · exact byP (by rwa [show theta.2.2 - (theta.2.2 + P) = -P by abel, norm_neg] at close)
  · exact byP (by simpa only [sub_sub_cancel] using sym)
  · exact cylinder (by
      rwa [show theta.2.2 - (z₁.2 - P) = -(u - P) by simp only [u]; abel, norm_neg] at sym)
  · exact byReflect (by
      rwa [show z₁.2 - P - (theta.2.2 + P) = u - (2 : ℝ) • P by simp only [u]; module]
        at close)
  · exact cylinder (by rwa [show z₁.2 - (theta.2.2 + P) = u - P by simp only [u]; abel] at sym)
  · exact byP (by rwa [show theta.2.2 - (theta.2.2 + P) = -P by abel, norm_neg] at sym)
  · exact byReflect (by
      rwa [show z₁.2 - P - (theta.2.2 + P) = u - (2 : ℝ) • P by simp only [u]; module] at sym)

/-- **C position pair.** Different slots with positions within `h` give the
position-pair event at radius `h + ε` (`‖shift‖ ≤ ε`). -/
theorem cPhases_position_mem (z₁ : PhasePoint d) (shift : Velocity d)
    (theta : AngularVariables d) {R h ε : ℝ} (speed : ‖theta.2.2‖ ≤ R)
    (shiftBound : ‖shift‖ ≤ ε) {i j : Fin 4} (different : i ≠ j)
    (close : ‖(cPhases z₁ shift theta i).1 - (cPhases z₁ shift theta j).1‖ ≤ h) :
    theta ∈ cPositionPairEvent R z₁.2 (h + ε) := by
  set omega := theta.2.1
  set t := theta.1
  set u := z₁.2 - theta.2.2
  set P := ⟪u, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)
  have hε : 0 ≤ ε := (norm_nonneg _).trans shiftBound
  have innerP : ⟪P, (omega : Velocity d)⟫_ℝ = ⟪u, (omega : Velocity d)⟫_ℝ :=
    inner_normalPart u omega
  have normalP : P = ⟪P, (omega : Velocity d)⟫_ℝ • (omega : Velocity d) := by rw [innerP]
  have byNormal : ‖t • P‖ ≤ h + ε → theta ∈ cPositionPairEvent R z₁.2 (h + ε) :=
    fun bound => Or.inl ⟨speed, by simpa only [zero_add] using bound⟩
  have byPerp : ‖t • (u - P)‖ ≤ h + ε → theta ∈ cPositionPairEvent R z₁.2 (h + ε) :=
    fun bound => Or.inr ⟨speed, by simpa only [zero_add] using bound⟩
  have byFull : ‖t • u‖ ≤ h + ε → theta ∈ cPositionPairEvent R z₁.2 (h + ε) :=
    fun bound =>
    byNormal ((normalTube_of_projection t u P omega innerP.symm normalP).trans bound)
  have byOutputs : ‖t • (P - (u - P))‖ ≤ h + ε →
      theta ∈ cPositionPairEvent R z₁.2 (h + ε) := by
    intro bound
    apply byNormal
    refine (normalTube_of_projection t (P - (u - P)) P omega ?_ normalP).trans bound
    rw [inner_sub_left, inner_sub_left, innerP]
    ring
  have direct (x : Velocity d) (eq : x = 0) : ‖x‖ ≤ h + ε := by
    rw [eq, norm_zero]
    exact add_nonneg ((norm_nonneg _).trans close) hε
  have sym : ‖(cPhases z₁ shift theta j).1 - (cPhases z₁ shift theta i).1‖ ≤ h := by
    rwa [norm_sub_rev]
  have widen : h ≤ h + ε := le_add_of_nonneg_right hε
  have e01 : z₁.1 - (z₁.1 + t • u + shift) = -(t • u + shift) := by abel
  have e02 : z₁.1 - (z₁.1 + t • P) = -(t • P) := by abel
  have e03 : z₁.1 - (z₁.1 + t • (u - P) + shift) = -(t • (u - P) + shift) := by abel
  have e12 : z₁.1 + t • u + shift - (z₁.1 + t • P) = t • (u - P) + shift := by module
  have e13 : z₁.1 + t • u + shift - (z₁.1 + t • (u - P) + shift) = t • P := by module
  have e23 : z₁.1 + t • P - (z₁.1 + t • (u - P) + shift) =
      t • (P - (u - P)) + -shift := by
    module
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl different
    | skip
  all_goals simp only [cPhases, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one] at close sym
  · exact byFull (norm_le_of_shift (s := shift) (by rwa [e01, norm_neg] at close) shiftBound)
  · exact byNormal (by
      rw [e02, norm_neg] at close
      exact close.trans widen)
  · exact byPerp (norm_le_of_shift (s := shift) (by rwa [e03, norm_neg] at close) shiftBound)
  · exact byFull (norm_le_of_shift (s := shift) (by rwa [e01, norm_neg] at sym) shiftBound)
  · exact byPerp (norm_le_of_shift (s := shift) (by rwa [e12] at close) shiftBound)
  · exact byNormal (by
      rw [e13] at close
      exact close.trans widen)
  · exact byNormal (by
      rw [e02, norm_neg] at sym
      exact sym.trans widen)
  · exact byPerp (norm_le_of_shift (s := shift) (by rwa [e12] at sym) shiftBound)
  · exact byOutputs (norm_le_of_shift (s := -shift) (by rwa [e23] at close) (by rwa [norm_neg]))
  · exact byPerp (norm_le_of_shift (s := shift) (by rwa [e03, norm_neg] at sym) shiftBound)
  · exact byNormal (by
      rw [e13] at sym
      exact sym.trans widen)
  · exact byOutputs (norm_le_of_shift (s := -shift) (by rwa [e23] at sym) (by rwa [norm_neg]))

/-- **C external position.** A non-fixed slot within `h` of the external
center `x*` gives the external event at radius `h + ε`, `c = x₁ - x*`. -/
theorem cPhases_external_mem (z₁ : PhasePoint d) (shift : Velocity d)
    (theta : AngularVariables d) {R h ε : ℝ} (speed : ‖theta.2.2‖ ≤ R)
    (shiftBound : ‖shift‖ ≤ ε) (xStar : Position d) {i : Fin 4} (notFixed : i ≠ 0)
    (close : ‖(cPhases z₁ shift theta i).1 - xStar‖ ≤ h) :
    theta ∈ cExternalEvent R z₁.2 (z₁.1 - xStar) (h + ε) := by
  set omega := theta.2.1
  set t := theta.1
  set u := z₁.2 - theta.2.2
  set P := ⟪u, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)
  have hε : 0 ≤ ε := (norm_nonneg _).trans shiftBound
  fin_cases i
  · exact absurd rfl notFixed
  · simp only [cPhases, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at close
    refine Or.inl ⟨speed, norm_le_of_shift (s := shift) ?_ shiftBound⟩
    rwa [show z₁.1 + t • u + shift - xStar = z₁.1 - xStar + t • u + shift by abel] at close
  · simp only [cPhases, Fin.reduceFinMk, Matrix.cons_val] at close
    refine Or.inr (Or.inl ⟨speed, ?_⟩)
    rw [show z₁.1 + t • P - xStar = z₁.1 - xStar + t • P by abel] at close
    exact close.trans (le_add_of_nonneg_right hε)
  · simp only [cPhases, Fin.reduceFinMk, Matrix.cons_val] at close
    refine Or.inr (Or.inr ⟨speed, norm_le_of_shift (s := shift) ?_ shiftBound⟩)
    rwa [show z₁.1 + t • (u - P) + shift - xStar = z₁.1 - xStar + t • (u - P) + shift by
      abel] at close

/-! ## O slots -/

/-- **O velocity pair.** Different non-serial slots with velocities within `δ`
give the O velocity event. -/
theorem oPhases_velocity_mem (z₁ : PhasePoint d) (shift : Velocity d)
    (theta : AngularVariables d) {R delta : ℝ} (speed : ‖theta.2.2‖ ≤ R) {i j : Fin 4}
    (different : i ≠ j) (nonserial : ¬ SerialSlots i j)
    (close : ‖(oPhases z₁ shift theta i).2 - (oPhases z₁ shift theta j).2‖ ≤ delta) :
    theta ∈ oVelocityEvent R z₁.2 delta := by
  have byU : ‖z₁.2 - theta.2.2‖ ≤ delta → theta ∈ oVelocityEvent R z₁.2 delta :=
    fun h => ⟨speed, (abs_inner_unit_le _ theta.2.1).trans h⟩
  have sym : ‖(oPhases z₁ shift theta j).2 - (oPhases z₁ shift theta i).2‖ ≤ delta := by
    rwa [norm_sub_rev]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl different
    | exact (nonserial (Or.inl ⟨rfl, rfl⟩)).elim
    | exact (nonserial (Or.inr (Or.inl ⟨rfl, rfl⟩))).elim
    | exact (nonserial (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).elim
    | exact (nonserial (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))).elim
    | skip
  all_goals simp only [oPhases, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one] at close sym
  all_goals first
    | exact byU close
    | exact byU sym

/-- **O position pair.** Different non-serial slots with positions within `h`
give the O position-pair event at radius `h + ε`. -/
theorem oPhases_position_mem (z₁ : PhasePoint d) (shift : Velocity d)
    (theta : AngularVariables d) {R h ε : ℝ} (speed : ‖theta.2.2‖ ≤ R)
    (shiftBound : ‖shift‖ ≤ ε) {i j : Fin 4} (different : i ≠ j)
    (nonserial : ¬ SerialSlots i j)
    (close : ‖(oPhases z₁ shift theta i).1 - (oPhases z₁ shift theta j).1‖ ≤ h) :
    theta ∈ oPositionPairEvent R z₁.2 (h + ε) := by
  have byPartner : ‖z₁.1 - (z₁.1 + theta.1 • (z₁.2 - theta.2.2) + shift)‖ ≤ h →
      theta ∈ oPositionPairEvent R z₁.2 (h + ε) := by
    intro bound
    refine ⟨speed, ?_⟩
    rw [zero_add]
    refine norm_le_of_shift (s := shift) ?_ shiftBound
    rwa [show z₁.1 - (z₁.1 + theta.1 • (z₁.2 - theta.2.2) + shift) =
      -(theta.1 • (z₁.2 - theta.2.2) + shift) by abel, norm_neg] at bound
  have sym : ‖(oPhases z₁ shift theta j).1 - (oPhases z₁ shift theta i).1‖ ≤ h := by
    rwa [norm_sub_rev]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl different
    | exact (nonserial (Or.inl ⟨rfl, rfl⟩)).elim
    | exact (nonserial (Or.inr (Or.inl ⟨rfl, rfl⟩))).elim
    | exact (nonserial (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).elim
    | exact (nonserial (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))).elim
    | skip
  all_goals simp only [oPhases, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one] at close sym
  all_goals first
    | exact byPartner close
    | exact byPartner sym

/-- **O external position.** A slot not serial with the fixed end (slots `1`,
`3`) within `h` of `x*` gives the O external event at radius `h + ε`. -/
theorem oPhases_external_mem (z₁ : PhasePoint d) (shift : Velocity d)
    (theta : AngularVariables d) {R h ε : ℝ} (speed : ‖theta.2.2‖ ≤ R)
    (shiftBound : ‖shift‖ ≤ ε) (xStar : Position d) {i : Fin 4} (notFixed : i ≠ 0)
    (nonserial : ¬ SerialSlots i 0)
    (close : ‖(oPhases z₁ shift theta i).1 - xStar‖ ≤ h) :
    theta ∈ oExternalEvent R z₁.2 (z₁.1 - xStar) (h + ε) := by
  have byPartner : ‖z₁.1 + theta.1 • (z₁.2 - theta.2.2) + shift - xStar‖ ≤ h →
      theta ∈ oExternalEvent R z₁.2 (z₁.1 - xStar) (h + ε) := by
    intro bound
    refine ⟨speed, norm_le_of_shift (s := shift) ?_ shiftBound⟩
    rwa [show z₁.1 + theta.1 • (z₁.2 - theta.2.2) + shift - xStar =
      z₁.1 - xStar + theta.1 • (z₁.2 - theta.2.2) + shift by abel] at bound
  fin_cases i
  · exact absurd rfl notFixed
  · simp only [oPhases, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at close
    exact byPartner close
  · exact absurd (by simp [SerialSlots]) nonserial
  · simp only [oPhases, Fin.reduceFinMk, Matrix.cons_val] at close
    exact byPartner close

end

end Boltzmann.Estimates.Section92ActualGoodThreeEventChart
