module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Boltzmann.Molecule.ActualTopCAngularVariables
public import Boltzmann.Molecule.Definition93ActualCOutputScaledHighSpeedTimeVolume
public import Boltzmann.Molecule.Definition93ActualIncomingScaledHighSpeedTimeVolume
public import Boltzmann.Molecule.Definition93ActualCOutputHalfAxisGain
public import Boltzmann.Molecule.Definition93ActualIncomingHalfAxisGain
public import Boltzmann.Molecule.Definition93TwoContactVelocityGain
public import Boltzmann.HardSphere.PerpendicularVelocityVolume
public import Boltzmann.HardSphere.TranslatedNormalSlabVolume
public import Boltzmann.HardSphere.AffineTubeLogCoefficient

/-!
# The {33A} tube volume at the {3} step of the Section 9.2 co-spine fold

Locked arXiv:2408.07818v3, Proposition 9.3(1), printed pages 78--79,
equations (9.22) and (9.26)--(9.29), read in the angular chart of the
fold's {3} step (Proposition 9.1(2), (9.1), (9.5), printed pages 75--77).

## Chart and frozen statements

The {33A} component {m, n} is folded as the {2} atom n (zero or unit Dirac)
and then the {3} atom m. The chart of m is `θ = (t, (ω, v))` against
`angularMeasure d = volume × collisionSphereMeasure d × volume`, with NO
flux weight (the inventory speed factor pays it). `z₁` is the fixed end e1
of m and `z₇` the fixed end e7 of n, both read from the free state.

* `chartPartner .minus ε z₁ θ = (z₁.1 + t • (z₁.2 - v) - ε • ω, v)`: the
  retained-bottom C chart (`CGeometry` inr) and BOTH normal-three O charts;
  `chartPartner .plus ε z₁ θ = ActualTopCAngularVariables.partner ε z₁ θ`
  (radius shift `+ ε • ω`): the fixed-top C chart (`CGeometry` inl).
  The two remaining edges of m are `definition73SerialOutput kind ε (t, (z₁, partner))`.
* `bondPhase kind sign slot`: the bond e = e_j is the partner (j = 2),
  `serialFirst` (j = 3, u₃ = (u·ω)ω) or `serialSecond` (j = 4, u₄ = u⊥).
  `slot.Legal kind` excludes j = 3 at an O atom.
* `contactEvent kind sign slot ε υ T R z₁ z₇`: ‖v₇‖ ≤ R, |t| ≤ T, ‖v‖ ≤ R,
  ‖v_e‖ ≤ R and a clock s of n with |s| ≤ T, ‖x_e - x₇ + s(v_e - v₇)‖ ≤ ε
  (support of 1_col(z_e, z₇) in (9.26)) and the alternative (9.22)
  `ε^(1-υ) ≤ max ‖x₁ - x₇‖ ‖v₁ - v₇‖ ∨ ε^υ ≤ |t - s|`.

Main results, for `2 ≤ d`, `0 < ε ≤ 1`, `0 < υ < 1/3`, `0 ≤ T`, `0 ≤ R`,
`N = 1 + |log ε| / log 2`, every sign and every legal slot:
* `angularMeasure_contactEvent_le`:
  `angularMeasure d E ≤ ofReal (ε^υ * tubeCoefficient d T R N)`;
* `lintegral_window_contactEvent_gaussian_le`: the same bound for
  `∫⁻ θ, 1_(a,b)(t) * 1_E(θ) * exp(-γ‖v‖²)`, `0 ≤ γ`;
* `lintegral_le_of_support_subset_contactEvent` and
  `iterated_lintegral_le_of_support_subset_contactEvent`: any `F ≤ B`
  vanishing off E, on the product and on the iterated `∫ t ∫ ω ∫ v` form.
The coefficient is explicit and depends on d, T, R, N only.

## Reuse map

The paper's dyadic split of `|x₁ - x₇ + t(v₁ - v₇)| ~ ε^β` is realized by
the project's three-way split of the existing two-atom estimates, all of
which are stated in exactly the `.minus` chart coordinates:
* `.plus` reduces to `.minus` by `ω ↦ -ω` (`measurePreserving_collisionNormalNeg`);
* high relative speed `ε^(1-υ) ≤ 2 max(1,T) ‖v₁ - v₇‖` (t in an interval
  of length `ε^(β-1+υ)`): `ActualCOutputScaledHighSpeedTimeVolume` (C outputs)
  and `ActualIncomingScaledHighSpeedTimeVolume` (partner, after Tonelli);
* half axis `ε^(1-υ)/2 ≤ ‖x₁ - x₇ + t(v₁ - v₇)‖` (the tube (9.28), β ≤ 1-υ):
  `ActualCOutputHalfAxisGain`, `ActualIncomingHalfAxisGain`;
* small axis and low speed: (9.22) forces `ε^υ ≤ |t - s|`, and (9.29) gives
  `‖v_e - v₁‖ ≤ (3+T) ε^(1-2υ)` (`TwoContactVelocityGain`), which costs a
  ball (partner), a slab (`TranslatedNormalSlabVolume`) or a perpendicular
  cylinder (`PerpendicularVelocityVolume`).
New here: the chart and event, closedness of the event (projection along
the compact clock window, so Tonelli applies), the slice/fiber reduction
without flux weight, the explicit-T small-axis proximity, and the
coefficient bookkeeping. No contact, support or gain premise is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualThirtyThreeATubeVolume

open MeasureTheory Boltzmann.Molecule ActualNormalThreeAngularChart
open scoped ENNReal InnerProductSpace

noncomputable section

/-! ## Chart, bond and event -/

/-- Sign of the radius shift `∓ ε • ω` of the chart partner. -/
inductive ChartSign
  | minus
  | plus

/-- The partner phase of the fold's {3} chart. `minus`: retained-bottom C
chart and both normal-three O charts; `plus`: fixed-top C chart. -/
def chartPartner {d : ℕ} (sign : ChartSign) (epsilon : ℝ) (anchor : PhasePoint d)
    (theta : AngularVariables d) : PhasePoint d :=
  match sign with
  | .minus => (anchor.1 + theta.1 • (anchor.2 - theta.2.2) -
      epsilon • (theta.2.1 : Velocity d), theta.2.2)
  | .plus => ActualTopCAngularVariables.partner epsilon anchor theta

/-- Which non-fixed edge of the {3} atom is the bond e. -/
inductive BondSlot
  | partner
  | serialFirst
  | serialSecond

/-- The phase of the bond, read from the chart and the fixed end. -/
def bondPhase {d : ℕ} (kind : AtomKind) (sign : ChartSign) (slot : BondSlot)
    (epsilon : ℝ) (anchor : PhasePoint d) (theta : AngularVariables d) : PhasePoint d :=
  match slot with
  | .partner => chartPartner sign epsilon anchor theta
  | .serialFirst => (definition73SerialOutput kind epsilon
      (theta.1, (anchor, chartPartner sign epsilon anchor theta))).1
  | .serialSecond => (definition73SerialOutput kind epsilon
      (theta.1, (anchor, chartPartner sign epsilon anchor theta))).2

/-- In a regular molecule an O fixed end is never serial with a bond. -/
def BondSlot.Legal (kind : AtomKind) (slot : BondSlot) : Prop :=
  kind = .C ∨ slot ≠ .serialFirst

/-- The support at the {3} step: speed caps, the contact of the bond line
with the e7 line at a clock of n, and the alternative (9.22). -/
def contactSupport {d : ℕ} (phase : AngularVariables d → PhasePoint d)
    (epsilon upsilon T R : ℝ) (z₁ z₇ : PhasePoint d) : Set (AngularVariables d) :=
  {theta | ‖z₇.2‖ ≤ R ∧ |theta.1| ≤ T ∧ ‖theta.2.2‖ ≤ R ∧ ‖(phase theta).2‖ ≤ R ∧
    ∃ s : ℝ, |s| ≤ T ∧ ‖(phase theta).1 - z₇.1 + s • ((phase theta).2 - z₇.2)‖ ≤ epsilon ∧
      (epsilon ^ (1 - upsilon) ≤ max ‖z₁.1 - z₇.1‖ ‖z₁.2 - z₇.2‖ ∨
        epsilon ^ upsilon ≤ |theta.1 - s|)}

/-- The {33A} contact event in the chart of the {3} atom. -/
def contactEvent {d : ℕ} (kind : AtomKind) (sign : ChartSign) (slot : BondSlot)
    (epsilon upsilon T R : ℝ) (z₁ z₇ : PhasePoint d) : Set (AngularVariables d) :=
  contactSupport (bondPhase kind sign slot epsilon z₁) epsilon upsilon T R z₁ z₇

theorem chartPartner_minus_apply {d : ℕ} (epsilon : ℝ) (anchor : PhasePoint d)
    (theta : AngularVariables d) :
    chartPartner .minus epsilon anchor theta = (anchor.1 + theta.1 • (anchor.2 - theta.2.2) -
      epsilon • (theta.2.1 : Velocity d), theta.2.2) := rfl

theorem chartPartner_plus_apply {d : ℕ} (epsilon : ℝ) (anchor : PhasePoint d)
    (theta : AngularVariables d) :
    chartPartner .plus epsilon anchor theta =
      ActualTopCAngularVariables.partner epsilon anchor theta := rfl

theorem bondPhase_partner {d : ℕ} (kind : AtomKind) (sign : ChartSign) (epsilon : ℝ)
    (anchor : PhasePoint d) (theta : AngularVariables d) :
    bondPhase kind sign .partner epsilon anchor theta = chartPartner sign epsilon anchor theta :=
  rfl

theorem bondPhase_serialFirst {d : ℕ} (kind : AtomKind) (sign : ChartSign) (epsilon : ℝ)
    (anchor : PhasePoint d) (theta : AngularVariables d) :
    bondPhase kind sign .serialFirst epsilon anchor theta = (definition73SerialOutput kind epsilon
      (theta.1, (anchor, chartPartner sign epsilon anchor theta))).1 := rfl

theorem bondPhase_serialSecond {d : ℕ} (kind : AtomKind) (sign : ChartSign) (epsilon : ℝ)
    (anchor : PhasePoint d) (theta : AngularVariables d) :
    bondPhase kind sign .serialSecond epsilon anchor theta = (definition73SerialOutput kind epsilon
      (theta.1, (anchor, chartPartner sign epsilon anchor theta))).2 := rfl

/-- At an O atom the second serial edge carries the partner phase itself. -/
theorem bondPhase_O_serialSecond {d : ℕ} (sign : ChartSign) (epsilon : ℝ)
    (anchor : PhasePoint d) (theta : AngularVariables d) :
    bondPhase .O sign .serialSecond epsilon anchor theta =
      chartPartner sign epsilon anchor theta := rfl

theorem mem_contactEvent {d : ℕ} {kind : AtomKind} {sign : ChartSign} {slot : BondSlot}
    {epsilon upsilon T R : ℝ} {z₁ z₇ : PhasePoint d} {theta : AngularVariables d} :
    theta ∈ contactEvent kind sign slot epsilon upsilon T R z₁ z₇ ↔
      ‖z₇.2‖ ≤ R ∧ |theta.1| ≤ T ∧ ‖theta.2.2‖ ≤ R ∧
        ‖(bondPhase kind sign slot epsilon z₁ theta).2‖ ≤ R ∧
        ∃ s : ℝ, |s| ≤ T ∧ ‖(bondPhase kind sign slot epsilon z₁ theta).1 - z₇.1 +
          s • ((bondPhase kind sign slot epsilon z₁ theta).2 - z₇.2)‖ ≤ epsilon ∧
          (epsilon ^ (1 - upsilon) ≤ max ‖z₁.1 - z₇.1‖ ‖z₁.2 - z₇.2‖ ∨
            epsilon ^ upsilon ≤ |theta.1 - s|) := Iff.rfl

theorem continuous_chartPartner {d : ℕ} (sign : ChartSign) (epsilon : ℝ)
    (anchor : PhasePoint d) : Continuous (chartPartner sign epsilon anchor) := by
  have normal : Continuous fun theta : AngularVariables d => (theta.2.1 : Velocity d) :=
    continuous_subtype_val.comp continuous_snd.fst
  have line : Continuous fun theta : AngularVariables d =>
      anchor.1 + theta.1 • (anchor.2 - theta.2.2) :=
    continuous_const.add (continuous_fst.smul (continuous_const.sub continuous_snd.snd))
  have shift : Continuous fun theta : AngularVariables d =>
      epsilon • (theta.2.1 : Velocity d) :=
    normal.const_smul epsilon
  cases sign
  · show Continuous fun theta : AngularVariables d =>
      (anchor.1 + theta.1 • (anchor.2 - theta.2.2) - epsilon • (theta.2.1 : Velocity d),
        theta.2.2)
    exact (line.sub shift).prodMk continuous_snd.snd
  · show Continuous fun theta : AngularVariables d =>
      (anchor.1 + theta.1 • (anchor.2 - theta.2.2) + epsilon • (theta.2.1 : Velocity d),
        theta.2.2)
    exact (line.add shift).prodMk continuous_snd.snd

theorem continuous_bondPhase {d : ℕ} (kind : AtomKind) (sign : ChartSign) (slot : BondSlot)
    (epsilon : ℝ) (anchor : PhasePoint d) :
    Continuous (bondPhase kind sign slot epsilon anchor) := by
  have partner := continuous_chartPartner sign epsilon anchor
  have output : Continuous fun theta : AngularVariables d =>
      definition73SerialOutput kind epsilon
        (theta.1, (anchor, chartPartner sign epsilon anchor theta)) :=
    (continuous_definition73SerialOutput kind epsilon).comp
      (continuous_fst.prodMk (continuous_const.prodMk partner))
  cases slot
  · exact partner
  · exact output.fst
  · exact output.snd

/-- The support is closed: the clock of n ranges over a compact window. -/
theorem isClosed_contactSupport {d : ℕ} {phase : AngularVariables d → PhasePoint d}
    (hphase : Continuous phase) (epsilon upsilon T R : ℝ) (z₁ z₇ : PhasePoint d) :
    IsClosed (contactSupport phase epsilon upsilon T R z₁ z₇) := by
  let K : Set ℝ := Set.Icc (-T) T
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let C : Set (AngularVariables d × K) :=
    {p | ‖(phase p.1).1 - z₇.1 + (p.2 : ℝ) • ((phase p.1).2 - z₇.2)‖ ≤ epsilon} ∩
      ({_p | epsilon ^ (1 - upsilon) ≤ max ‖z₁.1 - z₇.1‖ ‖z₁.2 - z₇.2‖} ∪
        {p | epsilon ^ upsilon ≤ |p.1.1 - (p.2 : ℝ)|})
  have first : Continuous fun p : AngularVariables d × K => phase p.1 :=
    hphase.comp continuous_fst
  have clock : Continuous fun p : AngularVariables d × K => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have closedC : IsClosed C :=
    (isClosed_le (((first.fst.sub continuous_const).add
      (clock.smul (first.snd.sub continuous_const))).norm) continuous_const).inter
      (isClosed_const.union (isClosed_le continuous_const
        ((continuous_fst.comp continuous_fst).sub clock).abs))
  have contact : IsClosed {theta : AngularVariables d | ∃ s : ℝ, |s| ≤ T ∧
      ‖(phase theta).1 - z₇.1 + s • ((phase theta).2 - z₇.2)‖ ≤ epsilon ∧
      (epsilon ^ (1 - upsilon) ≤ max ‖z₁.1 - z₇.1‖ ‖z₁.2 - z₇.2‖ ∨
        epsilon ^ upsilon ≤ |theta.1 - s|)} := by
    have image : {theta : AngularVariables d | ∃ s : ℝ, |s| ≤ T ∧
        ‖(phase theta).1 - z₇.1 + s • ((phase theta).2 - z₇.2)‖ ≤ epsilon ∧
        (epsilon ^ (1 - upsilon) ≤ max ‖z₁.1 - z₇.1‖ ‖z₁.2 - z₇.2‖ ∨
          epsilon ^ upsilon ≤ |theta.1 - s|)} = Prod.fst '' C := by
      ext theta
      constructor
      · rintro ⟨s, bound, rest⟩
        exact ⟨(theta, ⟨s, abs_le.mp bound⟩), rest, rfl⟩
      · rintro ⟨⟨theta', s⟩, rest, rfl⟩
        exact ⟨s, abs_le.mpr s.2, rest⟩
    rw [image]
    exact isClosedMap_fst_of_compactSpace C closedC
  have split : contactSupport phase epsilon upsilon T R z₁ z₇ =
      {_theta : AngularVariables d | ‖z₇.2‖ ≤ R} ∩
        ({theta : AngularVariables d | |theta.1| ≤ T} ∩
          ({theta : AngularVariables d | ‖theta.2.2‖ ≤ R} ∩
            ({theta : AngularVariables d | ‖(phase theta).2‖ ≤ R} ∩
              {theta : AngularVariables d | ∃ s : ℝ, |s| ≤ T ∧
                ‖(phase theta).1 - z₇.1 + s • ((phase theta).2 - z₇.2)‖ ≤ epsilon ∧
                (epsilon ^ (1 - upsilon) ≤ max ‖z₁.1 - z₇.1‖ ‖z₁.2 - z₇.2‖ ∨
                  epsilon ^ upsilon ≤ |theta.1 - s|)}))) :=
    Set.ext fun _ => Iff.rfl
  rw [split]
  exact isClosed_const.inter ((isClosed_le continuous_fst.abs continuous_const).inter
    ((isClosed_le continuous_snd.snd.norm continuous_const).inter
      ((isClosed_le hphase.snd.norm continuous_const).inter contact)))

theorem measurableSet_contactEvent {d : ℕ} (kind : AtomKind) (sign : ChartSign)
    (slot : BondSlot) (epsilon upsilon T R : ℝ) (z₁ z₇ : PhasePoint d) :
    MeasurableSet (contactEvent kind sign slot epsilon upsilon T R z₁ z₇) :=
  (isClosed_contactSupport (continuous_bondPhase kind sign slot epsilon z₁)
    epsilon upsilon T R z₁ z₇).measurableSet

theorem contactEvent_mono_radius {d : ℕ} (kind : AtomKind) (sign : ChartSign)
    (slot : BondSlot) (epsilon upsilon T : ℝ) {R R' : ℝ} (hRR : R ≤ R')
    (z₁ z₇ : PhasePoint d) :
    contactEvent kind sign slot epsilon upsilon T R z₁ z₇ ⊆
      contactEvent kind sign slot epsilon upsilon T R' z₁ z₇ := by
  rintro theta ⟨last, time, partner, bond, rest⟩
  exact ⟨last.trans hRR, time, partner.trans hRR, bond.trans hRR, rest⟩

/-! ## The `plus` chart is the `minus` chart after `ω ↦ -ω` -/

/-- Reverse the chart normal only. -/
def flipNormal {d : ℕ} (theta : AngularVariables d) : AngularVariables d :=
  (theta.1, (HardSphere.collisionNormalNeg theta.2.1, theta.2.2))

theorem measurePreserving_flipNormal (d : ℕ) :
    MeasurePreserving (flipNormal (d := d)) (angularMeasure d) (angularMeasure d) := by
  have mp := (MeasurePreserving.id (volume : Measure ℝ)).prod
    ((HardSphere.measurePreserving_collisionNormalNeg (d := d)).prod
      (MeasurePreserving.id (volume : Measure (Velocity d))))
  exact mp.congr
    (measurable_fst.prodMk ((HardSphere.measurable_collisionNormalNeg.comp
      measurable_snd.fst).prodMk measurable_snd.snd))
    (Filter.Eventually.of_forall fun theta => rfl)

theorem chartPartner_plus {d : ℕ} (epsilon : ℝ) (anchor : PhasePoint d)
    (theta : AngularVariables d) :
    chartPartner .plus epsilon anchor theta =
      chartPartner .minus epsilon anchor (flipNormal theta) := by
  apply Prod.ext
  · show anchor.1 + theta.1 • (anchor.2 - theta.2.2) + epsilon • (theta.2.1 : Velocity d) =
      anchor.1 + theta.1 • (anchor.2 - theta.2.2) - epsilon • (-(theta.2.1 : Velocity d))
    rw [smul_neg, sub_neg_eq_add]
  · rfl

theorem bondPhase_plus {d : ℕ} (kind : AtomKind) (slot : BondSlot) (epsilon : ℝ)
    (anchor : PhasePoint d) (theta : AngularVariables d) :
    bondPhase kind .plus slot epsilon anchor theta =
      bondPhase kind .minus slot epsilon anchor (flipNormal theta) := by
  have same := chartPartner_plus epsilon anchor theta
  cases slot
  · exact same
  · exact congrArg (fun partner : PhasePoint d =>
      (definition73SerialOutput kind epsilon (theta.1, (anchor, partner))).1) same
  · exact congrArg (fun partner : PhasePoint d =>
      (definition73SerialOutput kind epsilon (theta.1, (anchor, partner))).2) same

theorem contactEvent_plus {d : ℕ} (kind : AtomKind) (slot : BondSlot)
    (epsilon upsilon T R : ℝ) (z₁ z₇ : PhasePoint d) :
    contactEvent kind .plus slot epsilon upsilon T R z₁ z₇ =
      flipNormal ⁻¹' contactEvent kind .minus slot epsilon upsilon T R z₁ z₇ := by
  ext theta
  exact Iff.of_eq (congrArg (fun phase : PhasePoint d =>
    ‖z₇.2‖ ≤ R ∧ |theta.1| ≤ T ∧ ‖theta.2.2‖ ≤ R ∧ ‖phase.2‖ ≤ R ∧
      ∃ s : ℝ, |s| ≤ T ∧ ‖phase.1 - z₇.1 + s • (phase.2 - z₇.2)‖ ≤ epsilon ∧
        (epsilon ^ (1 - upsilon) ≤ max ‖z₁.1 - z₇.1‖ ‖z₁.2 - z₇.2‖ ∨
          epsilon ^ upsilon ≤ |theta.1 - s|))
    (bondPhase_plus kind slot epsilon z₁ theta))

theorem angularMeasure_contactEvent_plus {d : ℕ} (kind : AtomKind) (slot : BondSlot)
    (epsilon upsilon T R : ℝ) (z₁ z₇ : PhasePoint d) :
    angularMeasure d (contactEvent kind .plus slot epsilon upsilon T R z₁ z₇) =
      angularMeasure d (contactEvent kind .minus slot epsilon upsilon T R z₁ z₇) := by
  rw [contactEvent_plus]
  exact (measurePreserving_flipNormal d).measure_preimage
    (measurableSet_contactEvent kind .minus slot epsilon upsilon T R z₁ z₇).nullMeasurableSet

/-! ## Slices and fibers of a measurable event -/

private theorem angularMeasure_eq_slices {d : ℕ} {E : Set (AngularVariables d)}
    (hE : MeasurableSet E) (T : ℝ) (time : ∀ theta ∈ E, |theta.1| ≤ T) :
    angularMeasure d E = ∫⁻ t in Set.Icc (-T) T,
      (HardSphere.collisionSphereMeasure d).prod volume (Prod.mk t ⁻¹' E) := by
  unfold ActualNormalThreeAngularChart.angularMeasure
  rw [Measure.prod_apply hE, ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro t
  by_cases inside : t ∈ Set.Icc (-T) T
  · rw [Set.indicator_of_mem inside]
  · rw [Set.indicator_of_notMem inside]
    have empty : Prod.mk t ⁻¹' E = ∅ :=
      Set.eq_empty_of_forall_notMem fun w member => inside (abs_le.mp (time (t, w) member))
    rw [empty, measure_empty]

private theorem slice_eq_fibers {d : ℕ} {E : Set (AngularVariables d)}
    (hE : MeasurableSet E) (t : ℝ) :
    (HardSphere.collisionSphereMeasure d).prod volume (Prod.mk t ⁻¹' E) =
      ∫⁻ omega, volume {v : Velocity d | (t, (omega, v)) ∈ E}
        ∂HardSphere.collisionSphereMeasure d :=
  Measure.prod_apply (hE.preimage measurable_prodMk_left)

private theorem measurable_fiber_volume {d : ℕ} {E : Set (AngularVariables d)}
    (hE : MeasurableSet E) :
    Measurable fun p : ℝ × HardSphere.CollisionNormal d =>
      volume {v : Velocity d | (p.1, (p.2, v)) ∈ E} := by
  have hE' : MeasurableSet {q : (ℝ × HardSphere.CollisionNormal d) × Velocity d |
      (q.1.1, (q.1.2, q.2)) ∈ E} :=
    hE.preimage (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  exact measurable_measure_prodMk_left hE'

private theorem lintegral_slices_swap {d : ℕ} {E : Set (AngularVariables d)}
    (hE : MeasurableSet E) (S : Set ℝ) :
    (∫⁻ t in S, (HardSphere.collisionSphereMeasure d).prod volume (Prod.mk t ⁻¹' E)) =
      ∫⁻ omega, (∫⁻ t in S, volume {v : Velocity d | (t, (omega, v)) ∈ E})
        ∂HardSphere.collisionSphereMeasure d := by
  have fibers := slice_eq_fibers (d := d) hE
  simp_rw [fibers]
  exact lintegral_lintegral_swap
    (f := fun t omega => volume {v : Velocity d | (t, (omega, v)) ∈ E})
    (measurable_fiber_volume hE).aemeasurable

private theorem angularMeasure_le_of_slices {d : ℕ} {E : Set (AngularVariables d)}
    (hE : MeasurableSet E) (T : ℝ) (time : ∀ theta ∈ E, |theta.1| ≤ T) (c : ℝ≥0∞)
    (slice : ∀ t, |t| ≤ T →
      (HardSphere.collisionSphereMeasure d).prod volume (Prod.mk t ⁻¹' E) ≤ c) :
    angularMeasure d E ≤ ENNReal.ofReal (2 * T) * c := by
  rw [angularMeasure_eq_slices hE T time]
  calc
    _ ≤ ∫⁻ _t in Set.Icc (-T) T, c :=
      setLIntegral_mono measurable_const fun t inside => slice t (abs_le.mpr inside)
    _ = ENNReal.ofReal (2 * T) * c := by
      rw [setLIntegral_const, Real.volume_Icc, mul_comm, show T - -T = 2 * T by ring]

private theorem slice_le_of_fibers {d : ℕ} {E : Set (AngularVariables d)}
    (hE : MeasurableSet E) (t : ℝ) (c : ℝ≥0∞)
    (fiber : ∀ omega : HardSphere.CollisionNormal d,
      volume {v : Velocity d | (t, (omega, v)) ∈ E} ≤ c) :
    (HardSphere.collisionSphereMeasure d).prod volume (Prod.mk t ⁻¹' E) ≤
      HardSphere.collisionSphereMeasure d Set.univ * c := by
  rw [slice_eq_fibers hE t]
  calc
    _ ≤ ∫⁻ _omega, c ∂HardSphere.collisionSphereMeasure d := lintegral_mono fiber
    _ = _ := by rw [lintegral_const, mul_comm]

/-! ## Pointwise geometry of the chart -/

private theorem native_contactNormal {d : ℕ} {epsilon : ℝ} (he : epsilon ≠ 0)
    (z₁ : PhasePoint d) (t : ℝ) (omega : HardSphere.CollisionNormal d) (v : Velocity d) :
    definition73ContactNormal epsilon
      (t, (z₁, (z₁.1 + t • (z₁.2 - v) - epsilon • (omega : Velocity d), v))) =
      (omega : Velocity d) := by
  have displacement : z₁.1 - (z₁.1 + t • (z₁.2 - v) - epsilon • (omega : Velocity d)) +
      t • (z₁.2 - v) = epsilon • (omega : Velocity d) := by module
  change epsilon⁻¹ • (z₁.1 - (z₁.1 + t • (z₁.2 - v) - epsilon • (omega : Velocity d)) +
    t • (z₁.2 - v)) = (omega : Velocity d)
  rw [displacement, ← mul_smul, inv_mul_cancel₀ he, one_smul]

/-- `u₃ = (u · ω) ω` for the first C output. -/
theorem first_output_velocity_gap {d : ℕ} {epsilon : ℝ} (he : epsilon ≠ 0)
    (z₁ : PhasePoint d) (t : ℝ) (omega : HardSphere.CollisionNormal d) (v : Velocity d) :
    ‖(definition73SerialOutput .C epsilon
        (t, (z₁, (z₁.1 + t • (z₁.2 - v) - epsilon • (omega : Velocity d), v)))).1.2 - z₁.2‖ =
      |⟪z₁.2 - v, (omega : Velocity d)⟫_ℝ| := by
  change ‖HardSphere.postVelocity z₁.2 v (definition73ContactNormal epsilon
    (t, (z₁, (z₁.1 + t • (z₁.2 - v) - epsilon • (omega : Velocity d), v)))) - z₁.2‖ = _
  rw [native_contactNormal he, HardSphere.postVelocity, HardSphere.collisionCoefficient,
    show z₁.2 - ⟪z₁.2 - v, (omega : Velocity d)⟫_ℝ • (omega : Velocity d) - z₁.2 =
      -(⟪z₁.2 - v, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)) by abel,
    norm_neg, norm_smul, Real.norm_eq_abs, HardSphere.CollisionNormal.norm_coe, mul_one]

/-- `u₄ = u - (u · ω) ω` for the second C output. -/
theorem second_output_velocity_gap {d : ℕ} {epsilon : ℝ} (he : epsilon ≠ 0)
    (z₁ : PhasePoint d) (t : ℝ) (omega : HardSphere.CollisionNormal d) (v : Velocity d) :
    ‖(definition73SerialOutput .C epsilon
        (t, (z₁, (z₁.1 + t • (z₁.2 - v) - epsilon • (omega : Velocity d), v)))).2.2 - z₁.2‖ =
      ‖(z₁.2 - v) - ⟪z₁.2 - v, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)‖ := by
  change ‖HardSphere.postPartnerVelocity z₁.2 v (definition73ContactNormal epsilon
    (t, (z₁, (z₁.1 + t • (z₁.2 - v) - epsilon • (omega : Velocity d), v)))) - z₁.2‖ = _
  rw [native_contactNormal he, HardSphere.postPartnerVelocity, HardSphere.collisionCoefficient,
    show v + ⟪z₁.2 - v, (omega : Velocity d)⟫_ℝ • (omega : Velocity d) - z₁.2 =
      -((z₁.2 - v) - ⟪z₁.2 - v, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)) by abel,
    norm_neg]

/-- Small axis, low relative speed and (9.22) force the time gap; the two
contacts (9.29) then give the velocity proximity of the bond. The clock
bound `T` is explicit; no original time domain is used. -/
theorem small_axis_velocity_proximity
    {d : ℕ} (kind : AtomKind) {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon T : ℝ) (hupsilon : 0 ≤ upsilon)
    (z₁ z₇ : PhasePoint d) (t s : ℝ) (omega : HardSphere.CollisionNormal d)
    (v : Velocity d) (phase : PhasePoint d)
    (member : phase = (z₁.1 + t • (z₁.2 - v) - epsilon • (omega : Velocity d), v) ∨
      phase = (definition73SerialOutput kind epsilon
        (t, (z₁, (z₁.1 + t • (z₁.2 - v) - epsilon • (omega : Velocity d), v)))).1 ∨
      phase = (definition73SerialOutput kind epsilon
        (t, (z₁, (z₁.1 + t • (z₁.2 - v) - epsilon • (omega : Velocity d), v)))).2)
    (time : |t| ≤ T) (otherTime : |s| ≤ T)
    (contact : ‖phase.1 - z₇.1 + s • (phase.2 - z₇.2)‖ ≤ epsilon)
    (small_axis : ‖z₁.1 - z₇.1 + t • (z₁.2 - z₇.2)‖ < epsilon ^ (1 - upsilon) / 2)
    (small_speed : 2 * max 1 T * ‖z₁.2 - z₇.2‖ < epsilon ^ (1 - upsilon))
    (alternative : epsilon ^ (1 - upsilon) ≤ max ‖z₁.1 - z₇.1‖ ‖z₁.2 - z₇.2‖ ∨
      epsilon ^ upsilon ≤ |t - s|) :
    ‖phase.2 - z₁.2‖ ≤ (3 + T) * epsilon ^ (1 - 2 * upsilon) := by
  have one_le : (1 : ℝ) ≤ max 1 T := le_max_left _ _
  have time_le : |t| ≤ max 1 T := time.trans (le_max_right _ _)
  have speed_nonneg : 0 ≤ ‖z₁.2 - z₇.2‖ := norm_nonneg _
  have radius_positive : 0 < epsilon ^ (1 - upsilon) := Real.rpow_pos_of_pos he _
  have scaled : max 1 T * ‖z₁.2 - z₇.2‖ < epsilon ^ (1 - upsilon) / 2 := by linarith
  have speed_le : ‖z₁.2 - z₇.2‖ ≤ max 1 T * ‖z₁.2 - z₇.2‖ :=
    le_mul_of_one_le_left speed_nonneg one_le
  have velocities : ‖z₁.2 - z₇.2‖ < epsilon ^ (1 - upsilon) := by linarith
  have drift : |t| * ‖z₁.2 - z₇.2‖ ≤ max 1 T * ‖z₁.2 - z₇.2‖ :=
    mul_le_mul_of_nonneg_right time_le speed_nonneg
  have position_le : ‖z₁.1 - z₇.1‖ ≤
      ‖z₁.1 - z₇.1 + t • (z₁.2 - z₇.2)‖ + |t| * ‖z₁.2 - z₇.2‖ := by
    calc
      ‖z₁.1 - z₇.1‖ = ‖(z₁.1 - z₇.1 + t • (z₁.2 - z₇.2)) - t • (z₁.2 - z₇.2)‖ := by
        rw [add_sub_cancel_right]
      _ ≤ ‖z₁.1 - z₇.1 + t • (z₁.2 - z₇.2)‖ + ‖t • (z₁.2 - z₇.2)‖ := norm_sub_le _ _
      _ = _ := by rw [norm_smul, Real.norm_eq_abs]
  have positions : ‖z₁.1 - z₇.1‖ < epsilon ^ (1 - upsilon) := by linarith
  have separated : epsilon ^ upsilon ≤ |s - t| := by
    rcases alternative with far | gap
    · exact absurd far (not_le.mpr (max_lt positions velocities))
    · rwa [abs_sub_comm]
  exact TwoContactVelocityGain.angular_relative_velocity_le_epsilon_power kind he heOne
    z₁ z₇ t s omega v phase upsilon T hupsilon member contact positions.le velocities.le
    otherTime separated

private theorem contact_radius_power_gain {epsilon upsilon : ℝ} (he : 0 < epsilon)
    (heOne : epsilon ≤ 1) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3) (c : ℝ) (hc : 0 ≤ c)
    {k : ℕ} (hk : 1 ≤ k) :
    (c * epsilon ^ (1 - 2 * upsilon)) ^ k ≤ c ^ k * epsilon ^ upsilon := by
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc k)
  have base_nonneg : 0 ≤ epsilon ^ (1 - 2 * upsilon) := Real.rpow_nonneg he.le _
  have base_le_one : epsilon ^ (1 - 2 * upsilon) ≤ 1 :=
    Real.rpow_le_one he.le heOne (by linarith [hupsilon.2])
  exact (pow_le_of_le_one base_nonneg base_le_one (by omega)).trans
    (Real.rpow_le_rpow_of_exponent_ge he heOne (by linarith [hupsilon.2]))

/-! ## Coefficients -/

/-- The unnormalized sphere mass, as a real number. -/
def sphereMass (d : ℕ) : ℝ := (HardSphere.collisionSphereMeasure d Set.univ).toReal

theorem sphereMass_nonneg (d : ℕ) : 0 ≤ sphereMass d := ENNReal.toReal_nonneg

theorem collisionSphereMeasure_univ_eq (d : ℕ) :
    HardSphere.collisionSphereMeasure d Set.univ = ENNReal.ofReal (sphereMass d) :=
  (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

/-- High relative speed, bond equal to the partner (or its O copy). -/
def highPartnerCoefficient (d : ℕ) (T R N : ℝ) : ℝ :=
  sphereMass d * (2 * (2 * max 1 T) * (2 * R) ^ d +
    4 * N * (2 * max 1 T) * (4 * (2 * R) * (2 * R) ^ (d - 1)) +
    4 * (2 * R) * (2 * R) ^ (d - 1) * (2 * T))

/-- Low relative speed, bond equal to the partner (or its O copy). -/
def lowPartnerCoefficient (d : ℕ) (T R : ℝ) : ℝ :=
  2 * T * (sphereMass d * (2 * R * (8 * (2 * R)) ^ (d - 1) + (2 * (3 + T)) ^ d))

/-- High relative speed, bond equal to a C output. -/
def highOutputCoefficient (d : ℕ) (T R N : ℝ) : ℝ :=
  (d : ℝ) * 2 * 2 ^ (d - 1) * (2 * R) ^ d * (2 * T) +
    2 * (2 * max 1 T) * (sphereMass d * (2 * R) ^ d) +
    4 * N * (2 * max 1 T) * ((d : ℝ) * 2 * 2 ^ (d - 1) * (8 * N * (2 * R) * (2 * R) ^ (d - 1))) +
    (d : ℝ) * 2 * 2 ^ (d - 1) * (8 * N * (2 * R) * (2 * R) ^ (d - 1)) * (2 * T)

/-- Low relative speed, bond equal to a C output. -/
def lowOutputCoefficient (d : ℕ) (T R N : ℝ) : ℝ :=
  2 * T * ((d : ℝ) * 2 * 2 ^ (d - 1) * ((2 * R) ^ d + 16 * N * (2 * R) * (2 * R) ^ (d - 1)) +
    sphereMass d * (2 * (3 + T) * (2 * R) ^ (d - 1) + 2 * R * (2 * (3 + T)) ^ (d - 1)))

/-- The explicit coefficient of the {33A} tube volume; it depends on the
dimension, the clock bound, the speed cap and `N = 1 + |log ε| / log 2` only. -/
def tubeCoefficient (d : ℕ) (T R N : ℝ) : ℝ :=
  highPartnerCoefficient d T R N + lowPartnerCoefficient d T R +
    highOutputCoefficient d T R N + lowOutputCoefficient d T R N

private theorem incoming_high_bracket_le {d : ℕ} {kappa N T R w : ℝ}
    (hkappa : 0 ≤ kappa) (hN : 0 ≤ N) (hT : 0 ≤ T) (hR : 0 ≤ R) (hw : w ≤ R) :
    2 * ENNReal.ofReal kappa * volume (Metric.closedBall (0 : Velocity d) R) +
        4 * ENNReal.ofReal N * ENNReal.ofReal kappa *
          (4 * ENNReal.ofReal (R + w) * ENNReal.ofReal (2 * R) ^ (d - 1)) +
        4 * ENNReal.ofReal (R + w) * ENNReal.ofReal (2 * R) ^ (d - 1) *
          volume (Set.Icc (-T) T) ≤
      ENNReal.ofReal (2 * kappa * (2 * R) ^ d +
        4 * N * kappa * (4 * (2 * R) * (2 * R) ^ (d - 1)) +
        4 * (2 * R) * (2 * R) ^ (d - 1) * (2 * T)) := by
  have twoR : 0 ≤ 2 * R := by linarith
  have ball : volume (Metric.closedBall (0 : Velocity d) R) ≤ ENNReal.ofReal ((2 * R) ^ d) := by
    rw [ENNReal.ofReal_pow twoR]
    exact HardSphere.AffineTubeLogCoefficient.volume_velocity_closedBall_le_box d R hR
  have sum : ENNReal.ofReal (R + w) ≤ ENNReal.ofReal (2 * R) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have window : volume (Set.Icc (-T) T) ≤ ENNReal.ofReal (2 * T) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc
    _ ≤ 2 * ENNReal.ofReal kappa * ENNReal.ofReal ((2 * R) ^ d) +
          4 * ENNReal.ofReal N * ENNReal.ofReal kappa *
            (4 * ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * R) ^ (d - 1)) +
          4 * ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * R) ^ (d - 1) *
            ENNReal.ofReal (2 * T) := by gcongr
    _ = _ := by
      simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
        ENNReal.ofReal_pow, ENNReal.ofReal_ofNat]

private theorem output_high_bracket_le {d : ℕ} {kappa N T R w : ℝ}
    (hkappa : 0 ≤ kappa) (hN : 0 ≤ N) (hT : 0 ≤ T) (hR : 0 ≤ R) (hw : w ≤ R) :
    (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1) * volume (Metric.closedBall (0 : Velocity d) R) *
          volume (Set.Icc (-T) T) +
        2 * ENNReal.ofReal kappa * (HardSphere.collisionSphereMeasure d Set.univ *
          volume (Metric.closedBall (0 : Velocity d) R)) +
        4 * ENNReal.ofReal N * ENNReal.ofReal kappa * ((d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1) *
          (8 * ENNReal.ofReal N * ENNReal.ofReal (R + w) * ENNReal.ofReal (2 * R) ^ (d - 1))) +
        (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1) *
          (8 * ENNReal.ofReal N * ENNReal.ofReal (R + w) * ENNReal.ofReal (2 * R) ^ (d - 1)) *
          volume (Set.Icc (-T) T) ≤
      ENNReal.ofReal ((d : ℝ) * 2 * 2 ^ (d - 1) * (2 * R) ^ d * (2 * T) +
        2 * kappa * (sphereMass d * (2 * R) ^ d) +
        4 * N * kappa * ((d : ℝ) * 2 * 2 ^ (d - 1) * (8 * N * (2 * R) * (2 * R) ^ (d - 1))) +
        (d : ℝ) * 2 * 2 ^ (d - 1) * (8 * N * (2 * R) * (2 * R) ^ (d - 1)) * (2 * T)) := by
  have twoR : 0 ≤ 2 * R := by linarith
  have hsigma := sphereMass_nonneg d
  have ball : volume (Metric.closedBall (0 : Velocity d) R) ≤ ENNReal.ofReal ((2 * R) ^ d) := by
    rw [ENNReal.ofReal_pow twoR]
    exact HardSphere.AffineTubeLogCoefficient.volume_velocity_closedBall_le_box d R hR
  have sum : ENNReal.ofReal (R + w) ≤ ENNReal.ofReal (2 * R) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have window : volume (Set.Icc (-T) T) ≤ ENNReal.ofReal (2 * T) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have sphere : HardSphere.collisionSphereMeasure d Set.univ ≤ ENNReal.ofReal (sphereMass d) :=
    (collisionSphereMeasure_univ_eq d).le
  calc
    _ ≤ (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1) * ENNReal.ofReal ((2 * R) ^ d) *
          ENNReal.ofReal (2 * T) +
        2 * ENNReal.ofReal kappa * (ENNReal.ofReal (sphereMass d) * ENNReal.ofReal ((2 * R) ^ d)) +
        4 * ENNReal.ofReal N * ENNReal.ofReal kappa * ((d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1) *
          (8 * ENNReal.ofReal N * ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * R) ^ (d - 1))) +
        (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1) *
          (8 * ENNReal.ofReal N * ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * R) ^ (d - 1)) *
          ENNReal.ofReal (2 * T) := by gcongr
    _ = _ := by
      simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
        ENNReal.ofReal_pow, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]

private theorem output_half_bracket_le {d : ℕ} {epsilon upsilon R w : ℝ}
    (he : 0 < epsilon) (hupsilon : 0 < upsilon ∧ upsilon < 1) (hR : 0 ≤ R)
    (hw0 : 0 ≤ w) (hw : w ≤ R) :
    (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1) * ENNReal.ofReal (epsilon ^ upsilon *
        ((2 * R) ^ d + 16 * (1 + upsilon * |Real.log epsilon| / Real.log 2) * (R + w) *
          (2 * R) ^ (d - 1))) ≤
      ENNReal.ofReal (epsilon ^ upsilon * ((d : ℝ) * 2 * 2 ^ (d - 1) *
        ((2 * R) ^ d + 16 * (1 + |Real.log epsilon| / Real.log 2) * (2 * R) *
          (2 * R) ^ (d - 1)))) := by
  have hD : (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1) =
      ENNReal.ofReal ((d : ℝ) * 2 * 2 ^ (d - 1)) := by
    simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  have hgain : 0 < epsilon ^ upsilon := Real.rpow_pos_of_pos he _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hupsilon0 : 0 < upsilon := hupsilon.1
  have shrink : upsilon * |Real.log epsilon| ≤ |Real.log epsilon| :=
    mul_le_of_le_one_left (abs_nonneg _) hupsilon.2.le
  have factor : 1 + upsilon * |Real.log epsilon| / Real.log 2 ≤
      1 + |Real.log epsilon| / Real.log 2 := by gcongr
  have sum : R + w ≤ 2 * R := by linarith
  have key : (2 * R) ^ d + 16 * (1 + upsilon * |Real.log epsilon| / Real.log 2) * (R + w) *
      (2 * R) ^ (d - 1) ≤ (2 * R) ^ d + 16 * (1 + |Real.log epsilon| / Real.log 2) * (2 * R) *
      (2 * R) ^ (d - 1) := by gcongr
  rw [hD, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = epsilon ^ upsilon * ((d : ℝ) * 2 * 2 ^ (d - 1) *
        ((2 * R) ^ d + 16 * (1 + upsilon * |Real.log epsilon| / Real.log 2) * (R + w) *
          (2 * R) ^ (d - 1))) := by ring
    _ ≤ _ := by gcongr

/-! ## The partner bond -/

private theorem partner_small_axis_fiber {d : ℕ} (phase : AngularVariables d → PhasePoint d)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3) (T R : ℝ) (hT : 0 ≤ T)
    (z₁ z₇ : PhasePoint d) (hd : 1 ≤ d)
    (hphase : ∀ theta, phase theta = chartPartner .minus epsilon z₁ theta)
    (t : ℝ) (omega : HardSphere.CollisionNormal d)
    (small_axis : ‖z₁.1 - z₇.1 + t • (z₁.2 - z₇.2)‖ < epsilon ^ (1 - upsilon) / 2)
    (small_speed : 2 * max 1 T * ‖z₁.2 - z₇.2‖ < epsilon ^ (1 - upsilon)) :
    volume {v : Velocity d | (t, (omega, v)) ∈ contactSupport phase epsilon upsilon T R z₁ z₇} ≤
      ENNReal.ofReal (epsilon ^ upsilon * (2 * (3 + T)) ^ d) := by
  have hdelta : 0 ≤ (3 + T) * epsilon ^ (1 - 2 * upsilon) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg he.le _)
  calc
    _ ≤ volume (Metric.closedBall z₁.2 ((3 + T) * epsilon ^ (1 - 2 * upsilon))) := by
      apply measure_mono
      intro v member
      obtain ⟨_, time, _, _, s, otherTime, contact, alternative⟩ := member
      rw [hphase] at contact
      have close := small_axis_velocity_proximity .C he heOne upsilon T hupsilon.1.le z₁ z₇
        t s omega v (chartPartner .minus epsilon z₁ (t, (omega, v))) (Or.inl rfl) time
        otherTime contact small_axis small_speed alternative
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact close
    _ = volume (Metric.closedBall (0 : Velocity d) ((3 + T) * epsilon ^ (1 - 2 * upsilon))) :=
      Measure.addHaar_closedBall_center volume z₁.2 _
    _ ≤ ENNReal.ofReal (2 * ((3 + T) * epsilon ^ (1 - 2 * upsilon))) ^ d :=
      HardSphere.AffineTubeLogCoefficient.volume_velocity_closedBall_le_box d _ hdelta
    _ = ENNReal.ofReal ((2 * ((3 + T) * epsilon ^ (1 - 2 * upsilon))) ^ d) :=
      (ENNReal.ofReal_pow (by positivity) d).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have gain := contact_radius_power_gain he heOne hupsilon (2 * (3 + T))
        (by positivity) (k := d) hd
      calc
        (2 * ((3 + T) * epsilon ^ (1 - 2 * upsilon))) ^ d =
            (2 * (3 + T) * epsilon ^ (1 - 2 * upsilon)) ^ d := by ring
        _ ≤ (2 * (3 + T)) ^ d * epsilon ^ upsilon := gain
        _ = _ := by ring

/-- Partner bond (any kind; also the O copy `serialSecond`). -/
theorem angularMeasure_partner_support_le
    {d : ℕ} (hd : 2 ≤ d) (phase : AngularVariables d → PhasePoint d)
    (continuous : Continuous phase) {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (T R : ℝ) (hT : 0 ≤ T) (hR : 0 ≤ R) (z₁ z₇ : PhasePoint d)
    (hphase : ∀ theta, phase theta = chartPartner .minus epsilon z₁ theta) :
    angularMeasure d (contactSupport phase epsilon upsilon T R z₁ z₇) ≤
      ENNReal.ofReal (epsilon ^ upsilon *
        (highPartnerCoefficient d T R (1 + |Real.log epsilon| / Real.log 2) +
          lowPartnerCoefficient d T R)) := by
  have hE := (isClosed_contactSupport continuous epsilon upsilon T R z₁ z₇).measurableSet
  have time : ∀ theta ∈ contactSupport phase epsilon upsilon T R z₁ z₇, |theta.1| ≤ T :=
    fun theta member => member.2.1
  have hgain : 0 ≤ epsilon ^ upsilon := (Real.rpow_pos_of_pos he _).le
  have hN : 0 ≤ 1 + |Real.log epsilon| / Real.log 2 := by positivity
  have hkappa : 0 < 2 * max 1 T := by positivity
  have hsigma := sphereMass_nonneg d
  have upsilonOne : 0 < upsilon ∧ upsilon < 1 := ⟨hupsilon.1, hupsilon.2.trans (by norm_num)⟩
  have hhigh : 0 ≤ highPartnerCoefficient d T R (1 + |Real.log epsilon| / Real.log 2) := by
    unfold highPartnerCoefficient
    positivity
  have hlow : 0 ≤ lowPartnerCoefficient d T R := by
    unfold lowPartnerCoefficient
    positivity
  by_cases hz : ‖z₇.2‖ ≤ R
  swap
  · have empty : contactSupport phase epsilon upsilon T R z₁ z₇ = ∅ :=
      Set.eq_empty_of_forall_notMem fun theta member => hz member.1
    rw [empty, measure_empty]
    exact zero_le
  by_cases high : epsilon ^ (1 - upsilon) ≤ 2 * max 1 T * ‖z₁.2 - z₇.2‖
  · have perNormal : ∀ omega : HardSphere.CollisionNormal d,
        (∫⁻ t in Set.Icc (-T) T, volume {v : Velocity d |
          (t, (omega, v)) ∈ contactSupport phase epsilon upsilon T R z₁ z₇}) ≤
        ENNReal.ofReal (epsilon ^ upsilon) *
          ENNReal.ofReal (2 * (2 * max 1 T) * (2 * R) ^ d +
            4 * (1 + |Real.log epsilon| / Real.log 2) * (2 * max 1 T) *
              (4 * (2 * R) * (2 * R) ^ (d - 1)) +
            4 * (2 * R) * (2 * R) ^ (d - 1) * (2 * T)) := by
      intro omega
      refine le_trans (lintegral_mono fun t => measure_mono ?_)
        (le_trans (ActualIncomingScaledHighSpeedTimeVolume.lintegral_volume_angular_incoming_contact_exists_le_power_log
          hd epsilon upsilon (2 * max 1 T) he heOne upsilonOne hkappa z₁ z₇ omega (-T) T R hR
          high) (mul_le_mul_right (incoming_high_bracket_le hkappa.le hN hT hR hz) _))
      intro v member
      obtain ⟨_, _, speed, _, s, _, contact, _⟩ := member
      rw [hphase] at contact
      exact ⟨speed, s, contact⟩
    calc
      angularMeasure d (contactSupport phase epsilon upsilon T R z₁ z₇) =
          ∫⁻ t in Set.Icc (-T) T, (HardSphere.collisionSphereMeasure d).prod volume
            (Prod.mk t ⁻¹' contactSupport phase epsilon upsilon T R z₁ z₇) :=
        angularMeasure_eq_slices hE T time
      _ = ∫⁻ omega, (∫⁻ t in Set.Icc (-T) T, volume {v : Velocity d |
            (t, (omega, v)) ∈ contactSupport phase epsilon upsilon T R z₁ z₇})
            ∂HardSphere.collisionSphereMeasure d := lintegral_slices_swap hE _
      _ ≤ ∫⁻ _omega, ENNReal.ofReal (epsilon ^ upsilon) *
            ENNReal.ofReal (2 * (2 * max 1 T) * (2 * R) ^ d +
              4 * (1 + |Real.log epsilon| / Real.log 2) * (2 * max 1 T) *
                (4 * (2 * R) * (2 * R) ^ (d - 1)) +
              4 * (2 * R) * (2 * R) ^ (d - 1) * (2 * T))
            ∂HardSphere.collisionSphereMeasure d := lintegral_mono perNormal
      _ = HardSphere.collisionSphereMeasure d Set.univ * (ENNReal.ofReal (epsilon ^ upsilon) *
            ENNReal.ofReal (2 * (2 * max 1 T) * (2 * R) ^ d +
              4 * (1 + |Real.log epsilon| / Real.log 2) * (2 * max 1 T) *
                (4 * (2 * R) * (2 * R) ^ (d - 1)) +
              4 * (2 * R) * (2 * R) ^ (d - 1) * (2 * T))) := by
        rw [lintegral_const, mul_comm]
      _ = ENNReal.ofReal (epsilon ^ upsilon *
            highPartnerCoefficient d T R (1 + |Real.log epsilon| / Real.log 2)) := by
        rw [collisionSphereMeasure_univ_eq, ← ENNReal.ofReal_mul hgain,
          ← ENNReal.ofReal_mul hsigma]
        congr 1
        unfold highPartnerCoefficient
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hlow) hgain)
  · have low : 2 * max 1 T * ‖z₁.2 - z₇.2‖ < epsilon ^ (1 - upsilon) := lt_of_not_ge high
    have fiber : ∀ t, |t| ≤ T → ∀ omega : HardSphere.CollisionNormal d,
        volume {v : Velocity d | (t, (omega, v)) ∈ contactSupport phase epsilon upsilon T R z₁ z₇} ≤
          ENNReal.ofReal (epsilon ^ upsilon *
            (2 * R * (8 * (2 * R)) ^ (d - 1) + (2 * (3 + T)) ^ d)) := by
      intro t _ omega
      by_cases axis : epsilon ^ (1 - upsilon) / 2 ≤ ‖z₁.1 - z₇.1 + t • (z₁.2 - z₇.2)‖
      · refine le_trans (measure_mono ?_) (le_trans
          (ActualIncomingHalfAxisGain.volume_angular_incoming_half_axis_le hd epsilon upsilon he
            heOne upsilonOne z₁ z₇ t omega R hR axis) ?_)
        · intro v member
          obtain ⟨_, _, speed, _, s, _, contact, _⟩ := member
          rw [hphase] at contact
          exact ⟨speed, s, contact⟩
        · apply ENNReal.ofReal_le_ofReal
          apply mul_le_mul_of_nonneg_left _ hgain
          have sum : R + ‖z₇.2‖ ≤ 2 * R := by linarith
          have power : (8 * (R + ‖z₇.2‖)) ^ (d - 1) ≤ (8 * (2 * R)) ^ (d - 1) := by gcongr
          calc
            2 * R * (8 * (R + ‖z₇.2‖)) ^ (d - 1) ≤ 2 * R * (8 * (2 * R)) ^ (d - 1) := by gcongr
            _ ≤ _ := le_add_of_nonneg_right (by positivity)
      · exact (partner_small_axis_fiber phase he heOne upsilon hupsilon T R hT z₁ z₇
          (by omega) hphase t omega (lt_of_not_ge axis) low).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (by positivity)) hgain))
    calc
      angularMeasure d (contactSupport phase epsilon upsilon T R z₁ z₇) ≤
          ENNReal.ofReal (2 * T) * (HardSphere.collisionSphereMeasure d Set.univ *
            ENNReal.ofReal (epsilon ^ upsilon *
              (2 * R * (8 * (2 * R)) ^ (d - 1) + (2 * (3 + T)) ^ d))) :=
        angularMeasure_le_of_slices hE T time _ fun t inside =>
          slice_le_of_fibers hE t _ (fiber t inside)
      _ = ENNReal.ofReal (epsilon ^ upsilon * lowPartnerCoefficient d T R) := by
        rw [collisionSphereMeasure_univ_eq, ← ENNReal.ofReal_mul hsigma,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold lowPartnerCoefficient
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hhigh) hgain)

/-! ## The C output bonds -/

private theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private theorem output_half_axis_slice {d : ℕ} (hd : 2 ≤ d) (i : Fin 2)
    (phase : AngularVariables d → PhasePoint d) {epsilon : ℝ} (he : 0 < epsilon)
    (heOne : epsilon ≤ 1) (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1)
    (T R : ℝ) (hR : 0 ≤ R) (z₁ z₇ : PhasePoint d)
    (hphase : ∀ theta, phase theta = definition73PhasePairAtSlot
      (definition73SerialOutput .C epsilon (theta.1, (z₁, chartPartner .minus epsilon z₁ theta))) i)
    (t : ℝ) (axis : epsilon ^ (1 - upsilon) / 2 ≤ ‖z₁.1 - z₇.1 + t • (z₁.2 - z₇.2)‖) :
    (HardSphere.collisionSphereMeasure d).prod volume
        (Prod.mk t ⁻¹' contactSupport phase epsilon upsilon T R z₁ z₇) ≤
      (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1) * ENNReal.ofReal (epsilon ^ upsilon *
        ((2 * R) ^ d + 16 * (1 + upsilon * |Real.log epsilon| / Real.log 2) * (R + ‖z₇.2‖) *
          (2 * R) ^ (d - 1))) := by
  rcases fin_two_cases i with rfl | rfl
  · refine le_trans (measure_mono ?_)
      (ActualCOutputHalfAxisGain.volume_C_first_output_half_axis_le hd epsilon upsilon he heOne
        hupsilon z₁ z₇ t R hR axis)
    intro w member
    obtain ⟨_, _, speed, phaseSpeed, s, _, contact, _⟩ := member
    rw [hphase, definition73PhasePairAtSlot_zero] at phaseSpeed contact
    exact ⟨speed, phaseSpeed, s, contact⟩
  · refine le_trans (measure_mono ?_)
      (ActualCOutputHalfAxisGain.volume_C_second_output_half_axis_le hd epsilon upsilon he heOne
        hupsilon z₁ z₇ t R hR axis)
    intro w member
    obtain ⟨_, _, speed, phaseSpeed, s, _, contact, _⟩ := member
    rw [hphase, definition73PhasePairAtSlot_one] at phaseSpeed contact
    exact ⟨speed, phaseSpeed, s, contact⟩

private theorem output_small_axis_fiber {d : ℕ} (hd : 2 ≤ d) (i : Fin 2)
    (phase : AngularVariables d → PhasePoint d) {epsilon : ℝ} (he : 0 < epsilon)
    (heOne : epsilon ≤ 1) (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (T R : ℝ) (hT : 0 ≤ T) (hR : 0 ≤ R) (z₁ z₇ : PhasePoint d)
    (hphase : ∀ theta, phase theta = definition73PhasePairAtSlot
      (definition73SerialOutput .C epsilon (theta.1, (z₁, chartPartner .minus epsilon z₁ theta))) i)
    (t : ℝ) (omega : HardSphere.CollisionNormal d)
    (small_axis : ‖z₁.1 - z₇.1 + t • (z₁.2 - z₇.2)‖ < epsilon ^ (1 - upsilon) / 2)
    (small_speed : 2 * max 1 T * ‖z₁.2 - z₇.2‖ < epsilon ^ (1 - upsilon)) :
    volume {v : Velocity d | (t, (omega, v)) ∈ contactSupport phase epsilon upsilon T R z₁ z₇} ≤
      ENNReal.ofReal (epsilon ^ upsilon *
        (2 * (3 + T) * (2 * R) ^ (d - 1) + 2 * R * (2 * (3 + T)) ^ (d - 1))) := by
  have hd0 : 0 < d := by omega
  have hdelta : 0 ≤ (3 + T) * epsilon ^ (1 - 2 * upsilon) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg he.le _)
  have hgain : 0 ≤ epsilon ^ upsilon := (Real.rpow_pos_of_pos he _).le
  have close : ∀ v, (t, (omega, v)) ∈ contactSupport phase epsilon upsilon T R z₁ z₇ →
      ‖v‖ ≤ R ∧ ‖(definition73PhasePairAtSlot (definition73SerialOutput .C epsilon
        (t, (z₁, (z₁.1 + t • (z₁.2 - v) - epsilon • (omega : Velocity d), v)))) i).2 - z₁.2‖ ≤
        (3 + T) * epsilon ^ (1 - 2 * upsilon) := by
    intro v member
    obtain ⟨_, time, speed, _, s, otherTime, contact, alternative⟩ := member
    rw [hphase] at contact
    refine ⟨speed, small_axis_velocity_proximity .C he heOne upsilon T hupsilon.1.le z₁ z₇ t s
      omega v _ ?_ time otherTime contact small_axis small_speed alternative⟩
    rcases fin_two_cases i with rfl | rfl
    · exact Or.inr (Or.inl (definition73PhasePairAtSlot_zero _))
    · exact Or.inr (Or.inr (definition73PhasePairAtSlot_one _))
  rcases fin_two_cases i with rfl | rfl
  · calc
      _ ≤ volume {v : Velocity d | ‖v‖ ≤ R ∧
          |⟪z₁.2 - v, (omega : Velocity d)⟫_ℝ - 0| ≤ (3 + T) * epsilon ^ (1 - 2 * upsilon)} := by
        apply measure_mono
        intro v member
        obtain ⟨speed, gap⟩ := close v member
        rw [definition73PhasePairAtSlot_zero, first_output_velocity_gap he.ne'] at gap
        exact ⟨speed, by rwa [sub_zero]⟩
      _ ≤ ENNReal.ofReal (2 * ((3 + T) * epsilon ^ (1 - 2 * upsilon))) *
          ENNReal.ofReal (2 * R) ^ (d - 1) :=
        HardSphere.TranslatedNormalSlabVolume.volume_shifted_normal_velocity_le hd0 omega z₁.2
          0 R _ hR hdelta
      _ = ENNReal.ofReal (2 * ((3 + T) * epsilon ^ (1 - 2 * upsilon)) * (2 * R) ^ (d - 1)) := by
        rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 * ((3 + T) * epsilon ^ (1 - 2 * upsilon)) by
          positivity), ENNReal.ofReal_pow (show (0 : ℝ) ≤ 2 * R by linarith)]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have radius : epsilon ^ (1 - 2 * upsilon) ≤ epsilon ^ upsilon :=
          Real.rpow_le_rpow_of_exponent_ge he heOne (by linarith [hupsilon.2])
        calc
          2 * ((3 + T) * epsilon ^ (1 - 2 * upsilon)) * (2 * R) ^ (d - 1) ≤
              2 * ((3 + T) * epsilon ^ upsilon) * (2 * R) ^ (d - 1) := by gcongr
          _ = epsilon ^ upsilon * (2 * (3 + T) * (2 * R) ^ (d - 1)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hgain
  · calc
      _ ≤ volume {v : Velocity d | ‖v‖ ≤ R ∧
          ‖(z₁.2 - v) - ⟪z₁.2 - v, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)‖ ≤
            (3 + T) * epsilon ^ (1 - 2 * upsilon)} := by
        apply measure_mono
        intro v member
        obtain ⟨speed, gap⟩ := close v member
        rw [definition73PhasePairAtSlot_one, second_output_velocity_gap he.ne'] at gap
        exact ⟨speed, gap⟩
      _ ≤ ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * ((3 + T) * epsilon ^ (1 - 2 * upsilon))) ^
          (d - 1) :=
        HardSphere.PerpendicularVelocityVolume.volume_perpendicular_velocity_le hd0 omega z₁.2
          R _ hR hdelta
      _ = ENNReal.ofReal (2 * R * (2 * ((3 + T) * epsilon ^ (1 - 2 * upsilon))) ^ (d - 1)) := by
        rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 * R by linarith), ENNReal.ofReal_pow
          (show (0 : ℝ) ≤ 2 * ((3 + T) * epsilon ^ (1 - 2 * upsilon)) by positivity)]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have gain := contact_radius_power_gain he heOne hupsilon (2 * (3 + T))
          (by positivity) (k := d - 1) (by omega)
        calc
          2 * R * (2 * ((3 + T) * epsilon ^ (1 - 2 * upsilon))) ^ (d - 1) =
              2 * R * (2 * (3 + T) * epsilon ^ (1 - 2 * upsilon)) ^ (d - 1) := by ring
          _ ≤ 2 * R * ((2 * (3 + T)) ^ (d - 1) * epsilon ^ upsilon) := by gcongr
          _ = epsilon ^ upsilon * (2 * R * (2 * (3 + T)) ^ (d - 1)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hgain

/-- C output bond at slot `i` (j = 3 for `i = 0`, j = 4 for `i = 1`). -/
theorem angularMeasure_output_support_le
    {d : ℕ} (hd : 2 ≤ d) (i : Fin 2) (phase : AngularVariables d → PhasePoint d)
    (continuous : Continuous phase) {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (T R : ℝ) (hT : 0 ≤ T) (hR : 0 ≤ R) (z₁ z₇ : PhasePoint d)
    (hphase : ∀ theta, phase theta = definition73PhasePairAtSlot
      (definition73SerialOutput .C epsilon (theta.1, (z₁, chartPartner .minus epsilon z₁ theta))) i) :
    angularMeasure d (contactSupport phase epsilon upsilon T R z₁ z₇) ≤
      ENNReal.ofReal (epsilon ^ upsilon *
        (highOutputCoefficient d T R (1 + |Real.log epsilon| / Real.log 2) +
          lowOutputCoefficient d T R (1 + |Real.log epsilon| / Real.log 2))) := by
  have hE := (isClosed_contactSupport continuous epsilon upsilon T R z₁ z₇).measurableSet
  have time : ∀ theta ∈ contactSupport phase epsilon upsilon T R z₁ z₇, |theta.1| ≤ T :=
    fun theta member => member.2.1
  have hgain : 0 ≤ epsilon ^ upsilon := (Real.rpow_pos_of_pos he _).le
  have hN : 0 ≤ 1 + |Real.log epsilon| / Real.log 2 := by positivity
  have hkappa : 0 < 2 * max 1 T := by positivity
  have hsigma := sphereMass_nonneg d
  have upsilonOne : 0 < upsilon ∧ upsilon < 1 := ⟨hupsilon.1, hupsilon.2.trans (by norm_num)⟩
  have hhigh : 0 ≤ highOutputCoefficient d T R (1 + |Real.log epsilon| / Real.log 2) := by
    unfold highOutputCoefficient
    positivity
  have hlow : 0 ≤ lowOutputCoefficient d T R (1 + |Real.log epsilon| / Real.log 2) := by
    unfold lowOutputCoefficient
    positivity
  by_cases hz : ‖z₇.2‖ ≤ R
  swap
  · have empty : contactSupport phase epsilon upsilon T R z₁ z₇ = ∅ :=
      Set.eq_empty_of_forall_notMem fun theta member => hz member.1
    rw [empty, measure_empty]
    exact zero_le
  by_cases high : epsilon ^ (1 - upsilon) ≤ 2 * max 1 T * ‖z₁.2 - z₇.2‖
  · calc
      angularMeasure d (contactSupport phase epsilon upsilon T R z₁ z₇) =
          ∫⁻ t in Set.Icc (-T) T, (HardSphere.collisionSphereMeasure d).prod volume
            (Prod.mk t ⁻¹' contactSupport phase epsilon upsilon T R z₁ z₇) :=
        angularMeasure_eq_slices hE T time
      _ ≤ ENNReal.ofReal (epsilon ^ upsilon) * ENNReal.ofReal
            (highOutputCoefficient d T R (1 + |Real.log epsilon| / Real.log 2)) := by
        refine le_trans (lintegral_mono fun t => measure_mono ?_)
          (le_trans (ActualCOutputScaledHighSpeedTimeVolume.lintegral_volume_C_output_contact_exists_le_power_log
            hd i epsilon upsilon (2 * max 1 T) he heOne upsilonOne hkappa z₁ z₇ (-T) T R hR high)
            (mul_le_mul_right (output_high_bracket_le hkappa.le hN hT hR hz) _))
        intro w member
        obtain ⟨_, _, speed, phaseSpeed, s, _, contact, _⟩ := member
        rw [hphase] at phaseSpeed contact
        exact ⟨speed, phaseSpeed, s, contact⟩
      _ = ENNReal.ofReal (epsilon ^ upsilon *
            highOutputCoefficient d T R (1 + |Real.log epsilon| / Real.log 2)) :=
        (ENNReal.ofReal_mul hgain).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hlow) hgain)
  · have low : 2 * max 1 T * ‖z₁.2 - z₇.2‖ < epsilon ^ (1 - upsilon) := lt_of_not_ge high
    have slice : ∀ t, |t| ≤ T →
        (HardSphere.collisionSphereMeasure d).prod volume
            (Prod.mk t ⁻¹' contactSupport phase epsilon upsilon T R z₁ z₇) ≤
          ENNReal.ofReal (epsilon ^ upsilon *
            ((d : ℝ) * 2 * 2 ^ (d - 1) *
                ((2 * R) ^ d + 16 * (1 + |Real.log epsilon| / Real.log 2) * (2 * R) *
                  (2 * R) ^ (d - 1)) +
              sphereMass d * (2 * (3 + T) * (2 * R) ^ (d - 1) +
                2 * R * (2 * (3 + T)) ^ (d - 1)))) := by
      intro t _
      by_cases axis : epsilon ^ (1 - upsilon) / 2 ≤ ‖z₁.1 - z₇.1 + t • (z₁.2 - z₇.2)‖
      · refine le_trans (output_half_axis_slice hd i phase he heOne upsilon upsilonOne T R hR
          z₁ z₇ hphase t axis) (le_trans (output_half_bracket_le he upsilonOne hR
            (norm_nonneg _) hz) (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_right (by positivity)) hgain)))
      · calc
          _ ≤ HardSphere.collisionSphereMeasure d Set.univ * ENNReal.ofReal (epsilon ^ upsilon *
                (2 * (3 + T) * (2 * R) ^ (d - 1) + 2 * R * (2 * (3 + T)) ^ (d - 1))) :=
            slice_le_of_fibers hE t _ fun omega =>
              output_small_axis_fiber hd i phase he heOne upsilon hupsilon T R hT hR z₁ z₇
                hphase t omega (lt_of_not_ge axis) low
          _ = ENNReal.ofReal (epsilon ^ upsilon * (sphereMass d *
                (2 * (3 + T) * (2 * R) ^ (d - 1) + 2 * R * (2 * (3 + T)) ^ (d - 1)))) := by
            rw [collisionSphereMeasure_univ_eq, ← ENNReal.ofReal_mul hsigma]
            congr 1
            ring
          _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (by positivity)) hgain)
    calc
      angularMeasure d (contactSupport phase epsilon upsilon T R z₁ z₇) ≤
          ENNReal.ofReal (2 * T) * ENNReal.ofReal (epsilon ^ upsilon *
            ((d : ℝ) * 2 * 2 ^ (d - 1) *
                ((2 * R) ^ d + 16 * (1 + |Real.log epsilon| / Real.log 2) * (2 * R) *
                  (2 * R) ^ (d - 1)) +
              sphereMass d * (2 * (3 + T) * (2 * R) ^ (d - 1) +
                2 * R * (2 * (3 + T)) ^ (d - 1)))) :=
        angularMeasure_le_of_slices hE T time _ slice
      _ = ENNReal.ofReal (epsilon ^ upsilon *
            lowOutputCoefficient d T R (1 + |Real.log epsilon| / Real.log 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold lowOutputCoefficient
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hhigh) hgain)

/-! ## The {33A} tube volume in every fold geometry -/

/-- The {33A} contact event has measure `O(ε^υ)` in every chart of the
fold's {3} step and for every legal bond. -/
theorem angularMeasure_contactEvent_le
    {d : ℕ} (hd : 2 ≤ d) (kind : AtomKind) (sign : ChartSign) (slot : BondSlot)
    (legal : slot.Legal kind) {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (T R : ℝ) (hT : 0 ≤ T) (hR : 0 ≤ R) (z₁ z₇ : PhasePoint d) :
    angularMeasure d (contactEvent kind sign slot epsilon upsilon T R z₁ z₇) ≤
      ENNReal.ofReal (epsilon ^ upsilon *
        tubeCoefficient d T R (1 + |Real.log epsilon| / Real.log 2)) := by
  have reduce : angularMeasure d (contactEvent kind sign slot epsilon upsilon T R z₁ z₇) =
      angularMeasure d (contactEvent kind .minus slot epsilon upsilon T R z₁ z₇) := by
    cases sign
    · rfl
    · exact angularMeasure_contactEvent_plus kind slot epsilon upsilon T R z₁ z₇
  rw [reduce]
  have hgain : 0 ≤ epsilon ^ upsilon := (Real.rpow_pos_of_pos he _).le
  have hN : 0 ≤ 1 + |Real.log epsilon| / Real.log 2 := by positivity
  have hsigma := sphereMass_nonneg d
  have h1 : 0 ≤ highPartnerCoefficient d T R (1 + |Real.log epsilon| / Real.log 2) := by
    unfold highPartnerCoefficient
    positivity
  have h2 : 0 ≤ lowPartnerCoefficient d T R := by
    unfold lowPartnerCoefficient
    positivity
  have h3 : 0 ≤ highOutputCoefficient d T R (1 + |Real.log epsilon| / Real.log 2) := by
    unfold highOutputCoefficient
    positivity
  have h4 : 0 ≤ lowOutputCoefficient d T R (1 + |Real.log epsilon| / Real.log 2) := by
    unfold lowOutputCoefficient
    positivity
  have partnerCase : ∀ phase : AngularVariables d → PhasePoint d, Continuous phase →
      (∀ theta, phase theta = chartPartner .minus epsilon z₁ theta) →
      angularMeasure d (contactSupport phase epsilon upsilon T R z₁ z₇) ≤
        ENNReal.ofReal (epsilon ^ upsilon *
          tubeCoefficient d T R (1 + |Real.log epsilon| / Real.log 2)) := by
    intro phase continuous hphase
    refine (angularMeasure_partner_support_le hd phase continuous he heOne upsilon hupsilon
      T R hT hR z₁ z₇ hphase).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left ?_ hgain))
    unfold tubeCoefficient
    linarith
  have outputCase : ∀ (i : Fin 2) (phase : AngularVariables d → PhasePoint d),
      Continuous phase → (∀ theta, phase theta = definition73PhasePairAtSlot
        (definition73SerialOutput .C epsilon
          (theta.1, (z₁, chartPartner .minus epsilon z₁ theta))) i) →
      angularMeasure d (contactSupport phase epsilon upsilon T R z₁ z₇) ≤
        ENNReal.ofReal (epsilon ^ upsilon *
          tubeCoefficient d T R (1 + |Real.log epsilon| / Real.log 2)) := by
    intro i phase continuous hphase
    refine (angularMeasure_output_support_le hd i phase continuous he heOne upsilon hupsilon
      T R hT hR z₁ z₇ hphase).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left ?_ hgain))
    unfold tubeCoefficient
    linarith
  cases slot with
  | partner =>
      exact partnerCase _ (continuous_bondPhase kind .minus .partner epsilon z₁) fun _ => rfl
  | serialFirst =>
      rcases legal with kindC | bad
      · subst kindC
        exact outputCase 0 _ (continuous_bondPhase .C .minus .serialFirst epsilon z₁)
          fun _ => (definition73PhasePairAtSlot_zero _).symm
      · exact absurd rfl bad
  | serialSecond =>
      cases kind with
      | C =>
          exact outputCase 1 _ (continuous_bondPhase .C .minus .serialSecond epsilon z₁)
            fun _ => (definition73PhasePairAtSlot_one _).symm
      | O =>
          exact partnerCase _ (continuous_bondPhase .O .minus .serialSecond epsilon z₁)
            fun _ => rfl

/-- Any nonnegative integrand bounded by `B` and supported in the {33A}
contact event, on the product chart measure. -/
theorem lintegral_le_of_support_subset_contactEvent
    {d : ℕ} (hd : 2 ≤ d) (kind : AtomKind) (sign : ChartSign) (slot : BondSlot)
    (legal : slot.Legal kind) {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (T R : ℝ) (hT : 0 ≤ T) (hR : 0 ≤ R) (z₁ z₇ : PhasePoint d)
    (F : AngularVariables d → ℝ≥0∞) (B : ℝ≥0∞) (bound : ∀ theta, F theta ≤ B)
    (support : ∀ theta, F theta ≠ 0 →
      theta ∈ contactEvent kind sign slot epsilon upsilon T R z₁ z₇) :
    (∫⁻ theta, F theta ∂angularMeasure d) ≤
      B * ENNReal.ofReal (epsilon ^ upsilon *
        tubeCoefficient d T R (1 + |Real.log epsilon| / Real.log 2)) := by
  have hE := measurableSet_contactEvent kind sign slot epsilon upsilon T R z₁ z₇
  have pointwise : ∀ theta, F theta ≤
      (contactEvent kind sign slot epsilon upsilon T R z₁ z₇).indicator (fun _ => B) theta := by
    intro theta
    by_cases member : theta ∈ contactEvent kind sign slot epsilon upsilon T R z₁ z₇
    · rw [Set.indicator_of_mem member]
      exact bound theta
    · have zero : F theta = 0 := by
        by_contra nonzero
        exact member (support theta nonzero)
      rw [zero]
      exact zero_le
  calc
    _ ≤ ∫⁻ theta, (contactEvent kind sign slot epsilon upsilon T R z₁ z₇).indicator
          (fun _ => B) theta ∂angularMeasure d := lintegral_mono pointwise
    _ = B * angularMeasure d (contactEvent kind sign slot epsilon upsilon T R z₁ z₇) :=
      lintegral_indicator_const hE B
    _ ≤ _ := mul_le_mul_right (angularMeasure_contactEvent_le hd kind sign slot legal he heOne
      upsilon hupsilon T R hT hR z₁ z₇) B

/-- The same bound on the iterated `∫ t ∫ ω ∫ v` form of the chart integral
used by the retained-bottom C step and both normal-three O steps. -/
theorem iterated_lintegral_le_of_support_subset_contactEvent
    {d : ℕ} (hd : 2 ≤ d) (kind : AtomKind) (sign : ChartSign) (slot : BondSlot)
    (legal : slot.Legal kind) {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (T R : ℝ) (hT : 0 ≤ T) (hR : 0 ≤ R) (z₁ z₇ : PhasePoint d)
    (F : AngularVariables d → ℝ≥0∞) (B : ℝ≥0∞) (bound : ∀ theta, F theta ≤ B)
    (support : ∀ theta, F theta ≠ 0 →
      theta ∈ contactEvent kind sign slot epsilon upsilon T R z₁ z₇) :
    (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        F (time, (omega, velocity)) ∂volume ∂HardSphere.collisionSphereMeasure d) ≤
      B * ENNReal.ofReal (epsilon ^ upsilon *
        tubeCoefficient d T R (1 + |Real.log epsilon| / Real.log 2)) := by
  have hE := measurableSet_contactEvent kind sign slot epsilon upsilon T R z₁ z₇
  let G : AngularVariables d → ℝ≥0∞ :=
    (contactEvent kind sign slot epsilon upsilon T R z₁ z₇).indicator (fun _ => B)
  have hG : Measurable G := measurable_const.indicator hE
  have pointwise : ∀ theta, F theta ≤ G theta := by
    intro theta
    by_cases member : theta ∈ contactEvent kind sign slot epsilon upsilon T R z₁ z₇
    · simp only [G, Set.indicator_of_mem member]
      exact bound theta
    · have zero : F theta = 0 := by
        by_contra nonzero
        exact member (support theta nonzero)
      rw [zero]
      exact zero_le
  have iterated : (∫⁻ theta, G theta ∂angularMeasure d) =
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        G (time, (omega, velocity)) ∂volume ∂HardSphere.collisionSphereMeasure d := by
    unfold ActualNormalThreeAngularChart.angularMeasure
    rw [lintegral_prod _ hG.aemeasurable]
    apply lintegral_congr
    intro time
    exact lintegral_prod _ (hG.comp (measurable_const.prodMk measurable_id)).aemeasurable
  calc
    _ ≤ ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
          G (time, (omega, velocity)) ∂volume ∂HardSphere.collisionSphereMeasure d :=
      lintegral_mono fun _ => lintegral_mono fun _ => lintegral_mono fun _ => pointwise _
    _ = ∫⁻ theta, G theta ∂angularMeasure d := iterated.symm
    _ ≤ _ := lintegral_le_of_support_subset_contactEvent hd kind sign slot legal he heOne
      upsilon hupsilon T R hT hR z₁ z₇ G B
      (fun theta => by
        by_cases member : theta ∈ contactEvent kind sign slot epsilon upsilon T R z₁ z₇
        · simp only [G, Set.indicator_of_mem member, le_refl]
        · simp only [G, Set.indicator_of_notMem member, zero_le])
      (fun theta nonzero => by
        by_contra outside
        exact nonzero (Set.indicator_of_notMem outside _))

/-- The literal chart integrand `1_(a,b)(t) · 1_E(θ) · exp(-γ‖v‖²)`. -/
theorem lintegral_window_contactEvent_gaussian_le
    {d : ℕ} (hd : 2 ≤ d) (kind : AtomKind) (sign : ChartSign) (slot : BondSlot)
    (legal : slot.Legal kind) {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (T R : ℝ) (hT : 0 ≤ T) (hR : 0 ≤ R) (z₁ z₇ : PhasePoint d)
    (a b gamma : ℝ) (hgamma : 0 ≤ gamma) :
    (∫⁻ theta, (Set.Ioo a b).indicator 1 theta.1 *
        (contactEvent kind sign slot epsilon upsilon T R z₁ z₇).indicator 1 theta *
        ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) ∂angularMeasure d) ≤
      ENNReal.ofReal (epsilon ^ upsilon *
        tubeCoefficient d T R (1 + |Real.log epsilon| / Real.log 2)) := by
  have bound : ∀ theta : AngularVariables d, (Set.Ioo a b).indicator 1 theta.1 *
      (contactEvent kind sign slot epsilon upsilon T R z₁ z₇).indicator 1 theta *
      ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) ≤ 1 := by
    intro theta
    have window : (Set.Ioo a b).indicator (1 : ℝ → ℝ≥0∞) theta.1 ≤ 1 := by
      by_cases inside : theta.1 ∈ Set.Ioo a b
      · rw [Set.indicator_of_mem inside, Pi.one_apply]
      · rw [Set.indicator_of_notMem inside]
        exact zero_le
    have event : (contactEvent kind sign slot epsilon upsilon T R z₁ z₇).indicator
        (1 : AngularVariables d → ℝ≥0∞) theta ≤ 1 := by
      by_cases inside : theta ∈ contactEvent kind sign slot epsilon upsilon T R z₁ z₇
      · rw [Set.indicator_of_mem inside, Pi.one_apply]
      · rw [Set.indicator_of_notMem inside]
        exact zero_le
    have gaussian : ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
        (by nlinarith [sq_nonneg ‖theta.2.2‖]))
    exact mul_le_one' (mul_le_one' window event) gaussian
  have support : ∀ theta : AngularVariables d, (Set.Ioo a b).indicator 1 theta.1 *
      (contactEvent kind sign slot epsilon upsilon T R z₁ z₇).indicator 1 theta *
      ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) ≠ 0 →
      theta ∈ contactEvent kind sign slot epsilon upsilon T R z₁ z₇ := by
    intro theta nonzero
    by_contra outside
    apply nonzero
    rw [Set.indicator_of_notMem outside, mul_zero, zero_mul]
  simpa only [one_mul] using lintegral_le_of_support_subset_contactEvent hd kind sign slot
    legal he heOne upsilon hupsilon T R hT hR z₁ z₇ _ 1 bound support

end

end Boltzmann.Estimates.Section92ActualThirtyThreeATubeVolume
