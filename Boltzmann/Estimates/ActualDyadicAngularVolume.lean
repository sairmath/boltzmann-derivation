module

public import Boltzmann.Estimates.ActualDyadicAngularSupremum

/-!
# Actual dyadic angular volume times complete-continuation supremum

Apply the elementary nonnegative volume bound to the literal angular
continuation from C2132. The two outer native integrals are retained;
the complete backward/future kernels stay INSIDE the supremum. No kernel
mass is normalized, and no finite remaining-operator norm is assumed.

The original projected signed-clock domain is used, with its proved
measurability. V's measurability is already an output of C2132. Scalar
extraction uses the finite ofReal B, so it is valid even for nonmeasurable
tests and infinite lower integrals; no extra measurability premise is
needed. All possibly zero/infinite factors stay in ENNReal.

This is the single angular volume-sup step toward (9.74), not an estimate
of the remaining complete continuation or full P9.9/P6.2 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDyadicAngularVolume

open Classical MeasureTheory ProbabilityTheory Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualCutTreeRegularContact ActualSingletonProjectedClock
open ActualDyadicAngularSupremum
open RegularJointBackwardAssembly IntermediateRegularSource FixedTopLiveLineSurface
open BackwardPrefixJoint BackwardPrefixSuccessor GrowingHistorySuffixFactorization
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem angular_volume_bound (d : ℕ) (e b : ℝ≥0∞)
    (V : Set (Velocity d)) (T : Set ℝ)
    (hV : MeasurableSet V) (hT : MeasurableSet T)
    (F : Velocity d → ℝ → HardSphere.CollisionNormal d → ℝ≥0∞) :
    (∫⁻ velocity : Velocity d in V,
      e * ∫⁻ time : ℝ in T, ∫⁻ omega : HardSphere.CollisionNormal d,
        b * F velocity time omega ∂HardSphere.collisionSphereMeasure d) ≤
      e * b * volume V * volume T * HardSphere.collisionSphereMeasure d univ *
        ⨆ velocity ∈ V, ⨆ time ∈ T, ⨆ omega, F velocity time omega := by
  let S : ℝ≥0∞ := ⨆ velocity ∈ V, ⨆ time ∈ T, ⨆ omega, F velocity time omega
  have each (velocity : Velocity d) (hv : velocity ∈ V)
      (time : ℝ) (ht : time ∈ T) (omega : HardSphere.CollisionNormal d) :
      F velocity time omega ≤ S :=
    le_iSup_of_le velocity (le_iSup_of_le hv
      (le_iSup_of_le time (le_iSup_of_le ht (le_iSup _ omega))))
  have atTime (velocity : Velocity d) (hv : velocity ∈ V)
      (time : ℝ) (ht : time ∈ T) :
      (∫⁻ omega : HardSphere.CollisionNormal d, b * F velocity time omega
        ∂HardSphere.collisionSphereMeasure d) ≤
        (b * S) * HardSphere.collisionSphereMeasure d univ := by
    calc
      _ ≤ ∫⁻ _omega : HardSphere.CollisionNormal d, b * S
          ∂HardSphere.collisionSphereMeasure d :=
        lintegral_mono (fun omega => mul_le_mul' le_rfl (each velocity hv time ht omega))
      _ = _ := lintegral_const _
  have atVelocity (velocity : Velocity d) (hv : velocity ∈ V) :
      (∫⁻ time : ℝ in T, ∫⁻ omega : HardSphere.CollisionNormal d,
        b * F velocity time omega ∂HardSphere.collisionSphereMeasure d) ≤
        ((b * S) * HardSphere.collisionSphereMeasure d univ) * volume T := by
    calc
      _ ≤ ∫⁻ _time : ℝ in T, (b * S) * HardSphere.collisionSphereMeasure d univ :=
        setLIntegral_mono' hT (fun time ht => atTime velocity hv time ht)
      _ = _ := setLIntegral_const T _
  calc
    _ ≤ ∫⁻ _velocity : Velocity d in V,
        e * (((b * S) * HardSphere.collisionSphereMeasure d univ) * volume T) :=
      setLIntegral_mono' hV (fun velocity hv =>
        mul_le_mul' le_rfl (atVelocity velocity hv))
    _ = (e * (((b * S) * HardSphere.collisionSphereMeasure d univ) * volume T)) *
        volume V := setLIntegral_const V _
    _ = _ := by change _ = e * b * volume V * volume T *
        HardSphere.collisionSphereMeasure d univ * S; ac_rfl

/-- The actual angular continuation is bounded using the exact V, original
projected-clock domain and collision-sphere volume. The remaining test is
the literal full backward/future continuation; no assumed factor law or
normalization replaces it. The possibly nonmeasurable supremum is left
under the two outer lower integrals, so no invalid extraction is used. -/
theorem dyadicAngularContinuation_le_volume_sup
    {data : MoleculeData} {wf : data.WellFormed}
    (d : ℕ) (tree : CutTree data wf)
    (schedule : data.incidence.Definition73AtomLinearization)
    (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom)
    (chosen : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (V : Set (Velocity d)) (B : ℝ)
    (n : ↥data.incidence.endEdges → ℕ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hV : MeasurableSet V) :
    let Qn := ({source : Definition73AllEdgeRealAssociatedVariables d data.incidence |
      ∀ edge : ↥data.incidence.endEdges, ‖(source.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge}).indicator Q
    let original := terminalAtomSigmaEquiv tree (Sigma.mk terminal atom)
    let T := singletonProjectedDomain data.layers tau original
    let index := schedule.indexOf original
    let count := Fin.val index
    let start := count + 1
    let hstart := Nat.succ_le_of_lt (Fin.isLt index)
    let remaining := data.incidence.atomCount - start
    let owners := actualBottomOwnerPair schedule chosen index
    let distinct := actualBottomOwnerPair_distinct schedule wf.linePathWellFormed chosen index
    let D := (terminalSuffixHistoryEquiv (d := d) (M := data.incidence) start hstart).trans
      (terminalStateMeasurableEquiv schedule wf.linePathWellFormed chosen)
    dyadicAngularContinuation d tree schedule terminal atom chosen epsilon tau V B n Q ≤
      ∫⁻ spectators : Spectators d (Prod.snd owners) (Prod.fst owners),
        ∫⁻ anchor : PhasePoint d,
          ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal B * volume V * volume T *
            HardSphere.collisionSphereMeasure d univ *
            ⨆ velocity ∈ V, ⨆ time ∈ T, ⨆ omega : HardSphere.CollisionNormal d,
              let partner : PhasePoint d :=
                (anchor.1 + time • (anchor.2 - velocity) -
                  epsilon • (omega : Velocity d), velocity)
              ∫⁻ past : Definition73GrowingHistoryPrefix d data.incidence count,
                ∫⁻ future : Definition73GrowingHistoryPrefix d data.incidence (start + remaining),
                  Qn (D future)
                  ∂growingHistorySuffixKernel schedule wf.linePathWellFormed chosen epsilon
                    start remaining (by have := Fin.isLt index; omega)
                    (definition73GrowingHistoryAppend count (past, ((anchor, partner), time)))
                ∂backwardPrefixKernel schedule wf.linePathWellFormed chosen epsilon count
                  (Nat.le_of_lt (Fin.isLt index))
                  (topState (Prod.snd owners) (Prod.fst owners) (Ne.symm distinct)
                    anchor spectators partner) := by
  let Qn := ({source : Definition73AllEdgeRealAssociatedVariables d data.incidence |
    ∀ edge : ↥data.incidence.endEdges, ‖(source.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge}).indicator Q
  let original := terminalAtomSigmaEquiv tree (Sigma.mk terminal atom)
  let T := singletonProjectedDomain data.layers tau original
  let index := schedule.indexOf original
  let count := Fin.val index
  let start := count + 1
  let hstart := Nat.succ_le_of_lt (Fin.isLt index)
  let remaining := data.incidence.atomCount - start
  let owners := actualBottomOwnerPair schedule chosen index
  let distinct := actualBottomOwnerPair_distinct schedule wf.linePathWellFormed chosen index
  let D := (terminalSuffixHistoryEquiv (d := d) (M := data.incidence) start hstart).trans
    (terminalStateMeasurableEquiv schedule wf.linePathWellFormed chosen)
  let rest (spectators : Spectators d (Prod.snd owners) (Prod.fst owners))
      (anchor : PhasePoint d) (velocity : Velocity d) (time : ℝ)
      (omega : HardSphere.CollisionNormal d) : ℝ≥0∞ :=
    let partner : PhasePoint d :=
      (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
    ∫⁻ past : Definition73GrowingHistoryPrefix d data.incidence count,
      ∫⁻ future : Definition73GrowingHistoryPrefix d data.incidence (start + remaining),
        Qn (D future)
        ∂growingHistorySuffixKernel schedule wf.linePathWellFormed chosen epsilon
          start remaining (by have := Fin.isLt index; omega)
          (definition73GrowingHistoryAppend count (past, ((anchor, partner), time)))
      ∂backwardPrefixKernel schedule wf.linePathWellFormed chosen epsilon count
        (Nat.le_of_lt (Fin.isLt index))
        (topState (Prod.snd owners) (Prod.fst owners) (Ne.symm distinct)
          anchor spectators partner)
  have hT : MeasurableSet T := measurableSet_singletonProjectedDomain data.layers tau original
  change dyadicAngularContinuation d tree schedule terminal atom chosen epsilon tau V B n Q ≤
    ∫⁻ spectators : Spectators d (Prod.snd owners) (Prod.fst owners),
      ∫⁻ anchor : PhasePoint d,
        ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal B * volume V * volume T *
          HardSphere.collisionSphereMeasure d univ *
          ⨆ velocity ∈ V, ⨆ time ∈ T, ⨆ omega, rest spectators anchor velocity time omega
  unfold dyadicAngularContinuation
  apply lintegral_mono
  intro spectators
  apply lintegral_mono
  intro anchor
  calc
    _ = ∫⁻ velocity : Velocity d in V,
        ENNReal.ofReal (epsilon ^ (d - 1)) * ∫⁻ time : ℝ in T,
          ∫⁻ omega : HardSphere.CollisionNormal d,
            ENNReal.ofReal B * rest spectators anchor velocity time omega
            ∂HardSphere.collisionSphereMeasure d := by
      apply lintegral_congr
      intro velocity
      apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
      apply lintegral_congr
      intro time
      apply lintegral_congr
      intro omega
      dsimp only [rest]
      simp_rw [lintegral_const_mul' (ENNReal.ofReal B) _ ENNReal.ofReal_ne_top]
      rfl
    _ ≤ _ := angular_volume_bound d (ENNReal.ofReal (epsilon ^ (d - 1)))
      (ENNReal.ofReal B) V T hV hT (rest spectators anchor)

end

end Boltzmann.Molecule.ActualDyadicAngularVolume
