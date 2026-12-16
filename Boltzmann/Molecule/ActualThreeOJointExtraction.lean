module

public import Boltzmann.Molecule.Definition73BackwardPrefixFutureJoint
public import Boltzmann.Molecule.Definition73FixedTopLiveLineSurface
public import Boltzmann.Molecule.Definition93ActualReverseLivePairIntegral
public import Boltzmann.Molecule.Definition91FixedFirstPositionSurface

/-!
# One actual O contact extracted with its genuine past and future

Locked paper: Proposition 8.14 / Remark 8.15 and (9.65)--(9.66).
The original scheduled O step is expanded under its ACTUAL backward-prefix
and forward-suffix kernels. The original first owner is anchored, and the
second position is changed to the existing signed-time/sphere coordinates.
The SAME test retains both complete histories and every live spectator.

The whole-source consumer uses the proved actual prefix/future joint law,
not a claim that its live marginal is ordinary volume. All future killing
mass remains. There is one incoming flux and one epsilon^(d-1) factor;
O neither reverses time nor changes its serial phases. No source equality,
profile limit, independence, integrability or finite-mass premise is added.

This is an actual scheduled-source application. The specified cut terminal's
original atom/pair-label readback and the full cut-order composition are
separate, not inferred from the result. ROOT alone compiles/promotes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualThreeOJointExtraction

open Classical MeasureTheory ProbabilityTheory
open BackwardPrefixJoint BackwardPrefixSuccessor BackwardPrefixFutureJoint
open GrowingHistorySuffixFactorization ActualReverseLivePairIntegral
open FixedTopLiveLineSurface
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)

local notation "Lines" => Definition73LinePhaseConfiguration d M
local notation "Past" => Definition73GrowingHistoryPrefix d M index.val
local notation "Next" => Definition73GrowingHistoryPrefix d M (index.val + 1)
local notation "owners" => actualBottomOwnerPair schedule presentations index
local notation "distinct" => actualBottomOwnerPair_distinct schedule hpath presentations index
local notation "Rest" => Spectators d owners.2 owners.1
local notation "Top" => topState owners.2 owners.1 (Ne.symm distinct)

private theorem top_pair (anchor partner : PhasePoint d) (spectators : Rest) :
    actualTopOutputPair schedule presentations index (Top anchor spectators partner) =
      (anchor, partner) := by
  apply Prod.ext
  · exact topState_second owners.2 owners.1 (Ne.symm distinct) anchor spectators partner
  · exact topState_first owners.2 owners.1 (Ne.symm distinct) anchor spectators partner

private theorem top_update_same (anchor partner : PhasePoint d) (spectators : Rest) :
    Function.update (Function.update (Top anchor spectators partner) owners.1 anchor)
      owners.2 partner = Top anchor spectators partner := by
  have pair := top_pair schedule hpath presentations index anchor partner spectators
  have first : (Top anchor spectators partner) owners.1 = anchor := congrArg Prod.fst pair
  have second : (Top anchor spectators partner) owners.2 = partner := congrArg Prod.snd pair
  calc
    _ = Function.update
        (Function.update (Top anchor spectators partner) owners.1
          ((Top anchor spectators partner) owners.1))
        owners.2 ((Top anchor spectators partner) owners.2) := by rw [first, second]
    _ = _ := by simp only [Function.update_eq_self]

private theorem successor_position_sphere
    (kind : M.atomKind (schedule.atomAt index) = .O)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (anchor : PhasePoint d) (spectators : Rest) (velocity : Velocity d)
    {F : Lines × Next → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ position : Position d, ∫⁻ history,
      F (Top anchor spectators (position, velocity), history)
        ∂backwardPrefixKernel schedule hpath presentations epsilon (index.val + 1)
          (Nat.succ_le_of_lt index.isLt) (Top anchor spectators (position, velocity))) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          let partner : PhasePoint d :=
            (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
          ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
            ∫⁻ past : Past,
              F (Top anchor spectators partner,
                definition73GrowingHistoryAppend index.val (past, ((anchor, partner), time)))
              ∂backwardPrefixKernel schedule hpath presentations epsilon index.val
                (Nat.le_of_lt index.isLt) (Top anchor spectators partner)
          ∂HardSphere.collisionSphereMeasure d := by
  let previous := backwardPrefixKernel (d := d) schedule hpath presentations epsilon index.val
    (Nat.le_of_lt index.isLt)
  letI : IsSFiniteKernel previous := isSFiniteKernel_backwardPrefixKernel
    schedule hpath presentations epsilon index.val (Nat.le_of_lt index.isLt)
  let live : Position d → Lines := fun position => Top anchor spectators (position, velocity)
  have hlive : Measurable live :=
    (measurable_topState owners.2 owners.1 (Ne.symm distinct) anchor spectators).comp
      (measurable_id.prodMk measurable_const)
  let recovered : Position d × (ℝ × (PhasePoint d × PhasePoint d)) → Lines := fun point =>
    Function.update (Function.update (live point.1) owners.1 point.2.2.1)
      owners.2 point.2.2.2
  have hrecovered : Measurable recovered := by
    dsimp only [recovered]
    fun_prop
  let T : Position d × (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞ := fun point =>
    ∫⁻ past : Past,
      F (live point.1, definition73GrowingHistoryAppend index.val
        (past, ((anchor, (point.1, velocity)), point.2.1))) ∂previous (recovered point)
  have hT : Measurable T := by
    let K := previous.comap recovered hrecovered
    have hbody : Measurable (fun point :
        (Position d × (ℝ × (PhasePoint d × PhasePoint d))) × Past =>
      F (live point.1.1, definition73GrowingHistoryAppend index.val
        (point.2, ((anchor, (point.1.1, velocity)), point.1.2.1)))) := by
      apply hF.comp
      exact (hlive.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_definition73GrowingHistoryAppend index.val).comp
          (measurable_snd.prodMk
            ((measurable_const.prodMk
              ((measurable_fst.comp measurable_fst).prodMk measurable_const)).prodMk
                (measurable_fst.comp (measurable_snd.comp measurable_fst)))))
    simpa only [T, K, Kernel.comap_apply] using
      hbody.lintegral_kernel_prod_right' (κ := K)
  have expansion (position : Position d) :
      (∫⁻ history, F (live position, history)
        ∂backwardPrefixKernel schedule hpath presentations epsilon (index.val + 1)
          (Nat.succ_le_of_lt index.isLt) (live position)) =
        ∫⁻ output, T (position, output)
          ∂definition73RegularContactKernel d .O (epsilon, (anchor, (position, velocity))) := by
    rw [backwardPrefixKernel_succ]
    have first := lintegral_backwardPrefixSuccessor schedule hpath presentations index epsilon
      previous (live position) hF
    have hinner : Measurable (fun step : ℝ × Lines =>
        ∫⁻ past : Past,
          F (live position, definition73GrowingHistoryAppend index.val
            (past, (actualTopOutputPair schedule presentations index (live position), step.1)))
            ∂previous step.2) := by
      have hbody : Measurable (fun point : (ℝ × Lines) × Past =>
          F (live position, definition73GrowingHistoryAppend index.val
            (point.2, (actualTopOutputPair schedule presentations index (live position), point.1.1)))) :=
        hF.comp (measurable_const.prodMk
          ((measurable_definition73GrowingHistoryAppend index.val).comp
            (measurable_snd.prodMk (measurable_const.prodMk
              (measurable_fst.comp measurable_fst)))))
      simpa only [Kernel.comap_apply] using
        hbody.lintegral_kernel_prod_right' (κ := previous.comap Prod.snd measurable_snd)
    have second := lintegral_actualReverseLiveKernel_pair schedule hpath presentations index
      epsilon (live position) hinner
    exact first.trans (by
      simpa only [kind, Kernel.comap_apply, live,
        top_pair schedule hpath presentations index, T, recovered] using second)
  calc
    _ = ∫⁻ position : Position d, ∫⁻ output, T (position, output)
        ∂definition73RegularContactKernel d .O (epsilon, (anchor, (position, velocity))) :=
      lintegral_congr expansion
    _ = ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
            T (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d),
              (time, definition73SerialOutput .O epsilon
                (time, (anchor,
                  (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)))))
          ∂HardSphere.collisionSphereMeasure d :=
      FixedFirstPositionSurface.lintegral_regularContact_fixedFirst_position_sphere
        hd he .O anchor.1 anchor.2 velocity hT
    _ = _ := by
      apply congrArg (fun integral : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * integral)
      apply lintegral_congr
      intro time
      apply lintegral_congr
      intro omega
      simp only [T, recovered, live, definition73SerialOutput,
        top_update_same schedule hpath presentations index, previous]

/-- The actual past/future fiber, with one ORIGINAL O contact replaced by
its exact angular variables. No terminal/source alignment is assumed.
Every drawn past and actual suffix remains in the SAME joint Q. -/
theorem lintegral_actualOPrefixFuture_position_sphere
    (kind : M.atomKind (schedule.atomAt index) = .O)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (remaining : ℕ) (bound : (index.val + 1) + remaining ≤ M.atomCount)
    (anchor : PhasePoint d) (spectators : Rest) (velocity : Velocity d)
    {Q : Lines × (Next × Definition73GrowingHistoryPrefix d M ((index.val + 1) + remaining)) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ position : Position d, ∫⁻ pair,
      Q (Top anchor spectators (position, velocity), pair)
        ∂backwardPrefixFutureKernel schedule hpath presentations epsilon
          (index.val + 1) remaining bound (Top anchor spectators (position, velocity))) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          let partner : PhasePoint d :=
            (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
          ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
            ∫⁻ past : Past,
              let history := definition73GrowingHistoryAppend index.val (past, ((anchor, partner), time))
              ∫⁻ future, Q (Top anchor spectators partner, (history, future))
                ∂growingHistorySuffixKernel schedule hpath presentations epsilon
                  (index.val + 1) remaining bound history
              ∂backwardPrefixKernel schedule hpath presentations epsilon index.val
                (Nat.le_of_lt index.isLt) (Top anchor spectators partner)
          ∂HardSphere.collisionSphereMeasure d := by
  let suffix := growingHistorySuffixKernel (d := d) schedule hpath presentations epsilon
    (index.val + 1) remaining bound
  letI : IsSFiniteKernel suffix := isSFiniteKernel_growingHistorySuffixKernel
    schedule hpath presentations epsilon (index.val + 1) remaining bound
  let F : Lines × Next → ℝ≥0∞ := fun point =>
    ∫⁻ future, Q (point.1, (point.2, future)) ∂suffix point.2
  have hF : Measurable F := by
    have hbody : Measurable (fun point : (Lines × Next) ×
        Definition73GrowingHistoryPrefix d M ((index.val + 1) + remaining) =>
        Q (point.1.1, (point.1.2, point.2))) := by
      apply hQ.comp
      fun_prop
    simpa only [F, Kernel.comap_apply] using
      hbody.lintegral_kernel_prod_right' (κ := suffix.comap Prod.snd measurable_snd)
  have expansion (position : Position d) :
      (∫⁻ pair, Q (Top anchor spectators (position, velocity), pair)
        ∂backwardPrefixFutureKernel schedule hpath presentations epsilon
          (index.val + 1) remaining bound (Top anchor spectators (position, velocity))) =
        ∫⁻ history, F (Top anchor spectators (position, velocity), history)
          ∂backwardPrefixKernel schedule hpath presentations epsilon (index.val + 1)
            (Nat.succ_le_of_lt index.isLt) (Top anchor spectators (position, velocity)) := by
    exact lintegral_backwardPrefixFutureKernel schedule hpath presentations epsilon
      (index.val + 1) remaining bound (Top anchor spectators (position, velocity))
      (hQ.comp (measurable_const.prodMk measurable_id))
  exact (lintegral_congr expansion).trans
    (successor_position_sphere schedule hpath presentations index kind hd he anchor spectators velocity hF)

/-- Direct SAME-Q consumer of the EXISTING actual past/future JOINT source.
The exact two-line volume chart is applied only AFTER that source theorem.
All original fixed/bottom labels, histories and suffix masses remain in Q;
the partner velocity and every complementary line are still integrated. -/
theorem lintegral_actualPrefixFutureJoint_O_angular
    (kind : M.atomKind (schedule.atomAt index) = .O)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (remaining : ℕ) (bound : (index.val + 1) + remaining ≤ M.atomCount)
    {Q : Lines × (Next × Definition73GrowingHistoryPrefix d M ((index.val + 1) + remaining)) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ pair, Q
      (schedule.definition73GrowingLivePhaseReader hpath presentations (index.val + 1)
        (Nat.succ_le_of_lt index.isLt) pair.1, pair)
        ∂actualPrefixFutureJoint schedule hpath presentations epsilon
          (index.val + 1) remaining bound) =
      ∫⁻ spectators : Rest, ∫⁻ anchor : PhasePoint d, ∫⁻ velocity : Velocity d,
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
            let partner : PhasePoint d :=
              (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
            ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
              ∫⁻ past : Past,
                let history := definition73GrowingHistoryAppend index.val (past, ((anchor, partner), time))
                ∫⁻ future, Q (Top anchor spectators partner, (history, future))
                  ∂growingHistorySuffixKernel schedule hpath presentations epsilon
                    (index.val + 1) remaining bound history
                ∂backwardPrefixKernel schedule hpath presentations epsilon index.val
                  (Nat.le_of_lt index.isLt) (Top anchor spectators partner)
            ∂HardSphere.collisionSphereMeasure d := by
  let K := backwardPrefixFutureKernel (d := d) schedule hpath presentations epsilon
    (index.val + 1) remaining bound
  letI : IsSFiniteKernel K := isSFiniteKernel_backwardPrefixFutureKernel
    schedule hpath presentations epsilon (index.val + 1) remaining bound
  let I : Lines → ℝ≥0∞ := fun live => ∫⁻ pair, Q (live, pair) ∂K live
  have hI : Measurable I := hQ.lintegral_kernel_prod_right' (κ := K)
  let chart := definition73TwoLinePhaseMeasurableEquiv (d := d) owners.2 owners.1 (Ne.symm distinct)
  have preserving := measurePreserving_definition73TwoLinePhaseMeasurableEquiv
    (d := d) owners.2 owners.1 (Ne.symm distinct)
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure Rest) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have hchart : Measurable (fun point : (PhasePoint d × PhasePoint d) × Rest =>
      I (chart.symm point)) := hI.comp chart.symm.measurable
  calc
    _ = ∫⁻ live : Lines, I live :=
      lintegral_actualPrefixFutureJoint_eq_backwardPrefixFutureKernel
        schedule hpath presentations hd he (index.val + 1) remaining bound hQ
    _ = ∫⁻ point : (PhasePoint d × PhasePoint d) × Rest, I (chart.symm point)
        ∂(volume : Measure (PhasePoint d × PhasePoint d)).prod (volume : Measure Rest) := by
      exact MeasurePreserving.lintegral_map_equiv I chart.symm (preserving.symm chart)
    _ = ∫⁻ spectators : Rest, ∫⁻ pair : PhasePoint d × PhasePoint d,
        I (chart.symm (pair, spectators)) := lintegral_prod_symm _ hchart.aemeasurable
    _ = ∫⁻ spectators : Rest, ∫⁻ anchor : PhasePoint d, ∫⁻ partner : PhasePoint d,
        I (Top anchor spectators partner) := by
      apply lintegral_congr
      intro spectators
      exact lintegral_prod_symm _
        ((hI.comp chart.symm.measurable).comp (measurable_id.prodMk measurable_const)).aemeasurable
    _ = ∫⁻ spectators : Rest, ∫⁻ anchor : PhasePoint d, ∫⁻ velocity : Velocity d,
        ∫⁻ position : Position d, I (Top anchor spectators (position, velocity)) := by
      apply lintegral_congr
      intro spectators
      apply lintegral_congr
      intro anchor
      exact lintegral_prod_symm _
        (hI.comp (measurable_topState owners.2 owners.1 (Ne.symm distinct) anchor spectators)).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro spectators
      apply lintegral_congr
      intro anchor
      apply lintegral_congr
      intro velocity
      exact lintegral_actualOPrefixFuture_position_sphere schedule hpath presentations index
        kind hd he remaining bound anchor spectators velocity hQ

end

end Boltzmann.Molecule.ActualThreeOJointExtraction
