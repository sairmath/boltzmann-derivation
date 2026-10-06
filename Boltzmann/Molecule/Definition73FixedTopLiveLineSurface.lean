module

public import Boltzmann.Molecule.Definition73FixedTopContactSurface
public import Boltzmann.Molecule.Definition73LiveLineJointReversal

/-!
# Actual two-line reverse contact with a fixed top anchor and spectators

The two distinct ORIGINAL line identities determine the existing exact
two-line chart. The second top phase and EVERY literal complementary line
phase are retained pointwise. Only the first original top phase is integrated
against its native phase volume. The existing actual reverse live-line
kernel is proved equal to the independently constructed fixed-top contact-surface
law decoded into the full original bottom and top line configurations.

All readbacks below are literal coordinate identities, not supplied contact
or phase-alignment assumptions. The SAME nonnegative joint test retains
the signed time and both complete line configurations. Empty spectator
carriers cause no exception. No spectator source law, independent marginal,
null-fiber conditioning, Markov normalization, mixed prescribed bottom/top
kernel, or global Proposition 8.14 claim is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FixedTopLiveLineSurface

open Classical MeasureTheory ProbabilityTheory
open CollisionJointSurfaceReversal CollisionJointReversal LiveLineJointReversal
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

abbrev Spectators (d : ℕ) {M : RawIncidence} (first second : M.Line) :=
  {line : M.Line // ¬ (line = first ∨ line = second)} → PhasePoint d

abbrev LiveJoint (d : ℕ) (M : RawIncidence) :=
  ℝ × (Definition73LinePhaseConfiguration d M × Definition73LinePhaseConfiguration d M)

variable (first second : M.Line) (distinct : first ≠ second)

local notation "Pair" => PhasePoint d × PhasePoint d
local notation "Lines" => Definition73LinePhaseConfiguration d M
local notation "Rest" => Spectators d first second
local notation "chart" => definition73TwoLinePhaseMeasurableEquiv (d := d) first second distinct

private theorem chart_symm_first (pair : Pair) (spectators : Rest) :
    (chart).symm (pair, spectators) first = pair.1 := by
  have readback := (chart).apply_symm_apply (pair, spectators)
  rw [definition73TwoLinePhaseMeasurableEquiv_apply] at readback
  exact congrArg (fun coordinates => coordinates.1.1) readback

private theorem chart_symm_second (pair : Pair) (spectators : Rest) :
    (chart).symm (pair, spectators) second = pair.2 := by
  have readback := (chart).apply_symm_apply (pair, spectators)
  rw [definition73TwoLinePhaseMeasurableEquiv_apply] at readback
  exact congrArg (fun coordinates => coordinates.1.2) readback

private theorem chart_symm_spectator (pair : Pair) (spectators : Rest)
    (line : {line : M.Line // ¬ (line = first ∨ line = second)}) :
    (chart).symm (pair, spectators) line.1 = spectators line := by
  have readback := (chart).apply_symm_apply (pair, spectators)
  rw [definition73TwoLinePhaseMeasurableEquiv_apply] at readback
  exact congrFun (congrArg Prod.snd readback) line

/-- Actual original top state: first is variable, second is the fixed
anchor, and the literal complementary line tuple is fixed pointwise. -/
def topState (anchor : PhasePoint d) (spectators : Rest) (partner : PhasePoint d) : Lines :=
  (chart).symm ((partner, anchor), spectators)

theorem measurable_topState (anchor : PhasePoint d) (spectators : Rest) :
    Measurable (topState first second distinct anchor spectators) :=
  (chart).symm.measurable.comp
    ((measurable_id.prodMk measurable_const).prodMk measurable_const)

theorem topState_first (anchor : PhasePoint d) (spectators : Rest) (partner : PhasePoint d) :
    topState first second distinct anchor spectators partner first = partner :=
  chart_symm_first first second distinct _ _

theorem topState_second (anchor : PhasePoint d) (spectators : Rest) (partner : PhasePoint d) :
    topState first second distinct anchor spectators partner second = anchor :=
  chart_symm_second first second distinct _ _

theorem topState_spectator (anchor : PhasePoint d) (spectators : Rest) (partner : PhasePoint d)
    (line : {line : M.Line // ¬ (line = first ∨ line = second)}) :
    topState first second distinct anchor spectators partner line.1 = spectators line :=
  chart_symm_spectator first second distinct _ _ line

/-- The EXISTING actual two-line write is exactly the chart inverse with
the recovered bottom pair and the SAME original spectator tuple. -/
theorem topState_update_pair (anchor : PhasePoint d) (spectators : Rest)
    (partner : PhasePoint d) (bottom : Pair) :
    Function.update
      (Function.update (topState first second distinct anchor spectators partner)
        first bottom.1) second bottom.2 =
      (chart).symm (bottom, spectators) := by
  apply (chart).injective
  rw [definition73TwoLinePhaseMeasurableEquiv_update]
  simp only [topState, (chart).apply_symm_apply]

/-- Lift the local joint state to ALL original lines, preserving the same
time and spectator coordinates on both sides of the collision. -/
def liftJoint (spectators : Rest) (joint : FixedTopContactSurface.ContactJoint d) :
    LiveJoint d M :=
  (joint.1, ((chart).symm (joint.2.1, spectators),
    (chart).symm (joint.2.2, spectators)))

theorem measurable_liftJoint (spectators : Rest) :
    Measurable (liftJoint first second distinct spectators) :=
  measurable_fst.prodMk
    (((chart).symm.measurable.comp
      ((measurable_fst.comp measurable_snd).prodMk measurable_const)).prodMk
     ((chart).symm.measurable.comp
      ((measurable_snd.comp measurable_snd).prodMk measurable_const)))

/-- Independently decode the fixed-top chart's genuine surface parameters into the full
original bottom/top line states, not a new replacement live kernel. -/
def surfaceLiveDecoder (epsilon : ℝ) (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) : LiveJoint d M :=
  liftJoint first second distinct spectators
    (FixedTopContactSurface.surfaceDecoder epsilon anchor parameters)

theorem measurable_surfaceLiveDecoder (epsilon : ℝ) (anchor : PhasePoint d)
    (spectators : Rest) :
    Measurable (surfaceLiveDecoder first second distinct epsilon anchor spectators) :=
  (measurable_liftJoint first second distinct spectators).comp
    (FixedTopContactSurface.measurable_surfaceDecoder epsilon anchor)

theorem surfaceLiveDecoder_time (epsilon : ℝ) (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) :
    (surfaceLiveDecoder first second distinct epsilon anchor spectators parameters).1 =
      parameters.2.1 := rfl

theorem surfaceLiveDecoder_topSecond (epsilon : ℝ) (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) :
    (surfaceLiveDecoder first second distinct epsilon anchor spectators parameters).2.2 second =
      anchor :=
  chart_symm_second first second distinct _ _

theorem surfaceLiveDecoder_topFirst (epsilon : ℝ) (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) :
    (surfaceLiveDecoder first second distinct epsilon anchor spectators parameters).2.2 first =
      (surfacePhasePair parameters.2.2 parameters.2.1 (parameters.1, anchor.2) anchor.1).1 :=
  chart_symm_first first second distinct _ _

theorem surfaceLiveDecoder_bottomFirst (epsilon : ℝ) (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) :
    (surfaceLiveDecoder first second distinct epsilon anchor spectators parameters).2.1 first =
      (recoveredIncoming epsilon parameters.2.2 parameters.2.1
        (parameters.1, anchor.2) anchor.1).1 :=
  chart_symm_first first second distinct _ _

theorem surfaceLiveDecoder_bottomSecond (epsilon : ℝ) (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d) :
    (surfaceLiveDecoder first second distinct epsilon anchor spectators parameters).2.1 second =
      (recoveredIncoming epsilon parameters.2.2 parameters.2.1
        (parameters.1, anchor.2) anchor.1).2 :=
  chart_symm_second first second distinct _ _

theorem surfaceLiveDecoder_spectator (epsilon : ℝ) (anchor : PhasePoint d) (spectators : Rest)
    (parameters : FixedTopContactSurface.SurfaceParameters d)
    (line : {line : M.Line // ¬ (line = first ∨ line = second)}) :
    (surfaceLiveDecoder first second distinct epsilon anchor spectators parameters).2.1 line.1 =
        spectators line ∧
      (surfaceLiveDecoder first second distinct epsilon anchor spectators parameters).2.2 line.1 =
        spectators line :=
  ⟨chart_symm_spectator first second distinct _ _ line,
    chart_symm_spectator first second distinct _ _ line⟩

/-- The independent genuine surface source decoded to original all-line
coordinates. There is NO outer spectator measure in this definition. -/
def surfaceLiveMeasure (epsilon : ℝ) (anchor : PhasePoint d) (spectators : Rest) :
    Measure (LiveJoint d M) :=
  (FixedTopContactSurface.surfaceParameterMeasure epsilon anchor).map
    (surfaceLiveDecoder first second distinct epsilon anchor spectators)

/-- Native first-top phase volume followed by the EXISTING reverse live
kernel. The supplied second phase and every spectator stay pointwise fixed. -/
def reverseLiveMeasure (epsilon : ℝ) (anchor : PhasePoint d) (spectators : Rest) :
    Measure (LiveJoint d M) :=
  ((volume : Measure (PhasePoint d)) ⊗ₘ
    (reverseCollisionLiveLineKernel first second distinct epsilon).comap
      (topState first second distinct anchor spectators)
      (measurable_topState first second distinct anchor spectators)).map
    (fun point : PhasePoint d × (ℝ × Lines) =>
      (point.2.1, (point.2.2,
        topState first second distinct anchor spectators point.1)))

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

theorem lintegral_reverseLiveMeasure (epsilon : ℝ) (anchor : PhasePoint d) (spectators : Rest)
    {Q : LiveJoint d M → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ joint, Q joint ∂reverseLiveMeasure first second distinct epsilon anchor spectators =
      ∫⁻ partner : PhasePoint d, ∫⁻ output,
        Q (output.1, (output.2, topState first second distinct anchor spectators partner))
          ∂reverseCollisionLiveLineKernel first second distinct epsilon
            (topState first second distinct anchor spectators partner) := by
  letI := isSFiniteKernel_reverseCollisionLiveLineKernel (d := d) first second distinct epsilon
  have hreader : Measurable (fun point : PhasePoint d × (ℝ × Lines) =>
      (point.2.1, (point.2.2,
        topState first second distinct anchor spectators point.1))) :=
    (measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk
        ((measurable_topState first second distinct anchor spectators).comp measurable_fst))
  have htest : Measurable (fun point : PhasePoint d × (ℝ × Lines) =>
      Q (point.2.1, (point.2.2,
        topState first second distinct anchor spectators point.1))) := hQ.comp hreader
  rw [reverseLiveMeasure, lintegral_map hQ hreader,
    Measure.lintegral_compProd htest]
  rfl

/-- Pointwise identification with the actual local reverse pair kernel,
derived from its existing real all-line update and exact chart readbacks.
No contact support, positivity, or normalization premise is needed. -/
theorem lintegral_reverseLive_topState_eq_pair (epsilon : ℝ) (anchor : PhasePoint d)
    (spectators : Rest) (partner : PhasePoint d)
    {Q : LiveJoint d M → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ output,
      Q (output.1, (output.2, topState first second distinct anchor spectators partner))
        ∂reverseCollisionLiveLineKernel first second distinct epsilon
          (topState first second distinct anchor spectators partner)) =
      ∫⁻ output, Q (liftJoint first second distinct spectators
        (output.1, (output.2, (partner, anchor))))
          ∂reverseContactKernel d epsilon (partner, anchor) := by
  let top := topState first second distinct anchor spectators partner
  have htest : Measurable (fun output : ℝ × Lines => Q (output.1, (output.2, top))) :=
    hQ.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hreader : Measurable (fun output : ℝ × Pair =>
      (output.1, Function.update (Function.update top first output.2.1) second output.2.2)) := by
    fun_prop
  rw [reverseCollisionLiveLineKernel_apply,
    topState_first first second distinct, topState_second first second distinct,
    lintegral_map htest hreader]
  apply lintegral_congr
  intro output
  change Q (output.1,
      (Function.update (Function.update
        (topState first second distinct anchor spectators partner) first output.2.1)
          second output.2.2,
        topState first second distinct anchor spectators partner)) = _
  rw [topState_update_pair first second distinct]
  rfl

/-- EVERY supplied anchor and EVERY fixed original spectator tuple have
the independently constructed surface formula. Only the first top phase
is integrated; no actual singular source marginal is replaced by volume. -/
theorem lintegral_reverseLive_fixedSpectators_surface (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon) (anchor : PhasePoint d) (spectators : Rest)
    {Q : LiveJoint d M → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ partner : PhasePoint d, ∫⁻ output,
      Q (output.1, (output.2, topState first second distinct anchor spectators partner))
        ∂reverseCollisionLiveLineKernel first second distinct epsilon
          (topState first second distinct anchor spectators partner)) =
      ∫⁻ parameters,
        Q (surfaceLiveDecoder first second distinct epsilon anchor spectators parameters)
          ∂FixedTopContactSurface.surfaceParameterMeasure epsilon anchor := by
  have hlocal : Measurable (fun joint : FixedTopContactSurface.ContactJoint d =>
      Q (liftJoint first second distinct spectators joint)) :=
    hQ.comp (measurable_liftJoint first second distinct spectators)
  calc
    _ = ∫⁻ partner : PhasePoint d, ∫⁻ output,
        Q (liftJoint first second distinct spectators
          (output.1, (output.2, (partner, anchor))))
          ∂reverseContactKernel d epsilon (partner, anchor) :=
      lintegral_congr fun partner =>
        lintegral_reverseLive_topState_eq_pair first second distinct epsilon
          anchor spectators partner hQ
    _ = ∫⁻ joint, Q (liftJoint first second distinct spectators joint)
        ∂FixedTopContactSurface.anchoredReverseMeasure epsilon anchor :=
      (FixedTopContactSurface.lintegral_anchoredReverseMeasure epsilon anchor hlocal).symm
    _ = ∫⁻ joint, Q (liftJoint first second distinct spectators joint)
        ∂FixedTopContactSurface.anchoredSurfaceMeasure epsilon anchor := by
      rw [FixedTopContactSurface.anchoredReverseMeasure_eq_surface hd he anchor]
    _ = _ := by
      rw [FixedTopContactSurface.anchoredSurfaceMeasure,
        lintegral_map hlocal (FixedTopContactSurface.measurable_surfaceDecoder epsilon anchor)]
      rfl

/-- Full original all-line/time joint measure equality, not merely a live
phase marginal or a product-test formula. Zero/infinite mass is retained. -/
theorem reverseLiveMeasure_eq_surface (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon) (anchor : PhasePoint d) (spectators : Rest) :
    reverseLiveMeasure first second distinct epsilon anchor spectators =
      surfaceLiveMeasure first second distinct epsilon anchor spectators := by
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [lintegral_reverseLiveMeasure first second distinct epsilon anchor spectators hQ,
    surfaceLiveMeasure, lintegral_map hQ
      (measurable_surfaceLiveDecoder first second distinct epsilon anchor spectators)]
  exact lintegral_reverseLive_fixedSpectators_surface first second distinct hd he
    anchor spectators hQ

end

end Boltzmann.Molecule.FixedTopLiveLineSurface
