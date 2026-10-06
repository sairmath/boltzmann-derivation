module

public import Boltzmann.Molecule.ActualNormalCNativeAngular
public import Boltzmann.Molecule.ActualNormalCCopiedAnchor
public import Boltzmann.Molecule.Definition91ActualOneFixedBottomAngular

/-!
# Actual bottom-C source factors through its native retained-bottom kernel

The original complete raw source from C2268 is paired with the independently
defined retainedFixedBottomKernel at the actual copied boundary. C2267's
OWN-free-source contact readback aligns the copied-first and raw anchors
only on its proved AE event; no pointwise or ambient transfer is assumed.

The existing native one-fixed-bottom angular formula and its exact radius
normalization cancel the displayed surface factor by ordinary ENNReal
multiplication. Both original and free clocks, every actual empty free
coordinate, the full recovered original Q, and the actual copied tuple
remain unchanged. This is not a mass-one argument or a new kernel definition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCNativeSource

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open GeneralCutRawStateRecovery RetainedFixedBottomDisintegration
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualNormalCFreeRawAngular
open ActualNormalCWeightedSupport ActualNormalCNativeState ActualNormalCNativeAngular
open ActualNormalCCopiedAnchor ActualNormalThreeAngularChart
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Only unpack the EXISTING angular product measure into its native
time/sphere/velocity integral. -/
private theorem angular_lintegral {d : ℕ}
    (F : AngularVariables d → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ theta, F theta ∂angularMeasure d) =
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
        ∫⁻ velocity : Velocity d, F (time, (omega, velocity))
          ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume := by
  unfold angularMeasure
  rw [lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr
  intro time
  exact lintegral_prod _ (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "fixedWF" => generalCutOutputData_wellFormed source wf S false
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed fixedWF

/-- A canonical lawful schedule of the ACTUAL fixed child. This changes
neither its single atom identity nor any physical time variable. -/
def nativeSchedule : (Fixed).Definition73AtomLinearization :=
  (fixedWF).parentAcyclic.definition73AtomLinearization

/-- The actual atom used by the existing native local angular formula. -/
def nativeAtom (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) : (Fixed).Atom :=
  (nativeSchedule source wf site).atomAt
    (Fin.cast (fixed_one source wf site shape).symm (0 : Fin 1))

/-- True actual bottom-C raw source factorization through the independently
defined native retained-bottom kernel. The complete original test is read
by the existing actual cut-pair recovery map, at the SAME free raw state and
the SAME actual copied fixed tuple. Original source construction choices
are arbitrary; the actual free schedule/family remain those of C2252/C2256.
No reader, chart, source, anchor, or normalization equation is a premise. -/
theorem lintegral_original_eq_free_retained
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (originalSchedule : (M).Definition73AtomLinearization)
    (originalPresentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ original, Q original
      ∂originalSchedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon) =
      ∫⁻ state, ∫⁻ next,
        Q (recoverOriginalCutPair source wf S d (state, next))
        ∂retainedFixedBottomKernel (nativeSchedule source wf site)
          (nativePresentations source wf site full kind shape presentations) epsilon
          (copiedBottom source wf site full state)
        ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
          (freePresentations source wf site
            (chosenPresentations source wf site full kind shape presentations)) epsilon := by
  let P := chosenPresentations source wf site full kind shape presentations
  let pB := nativePresentations source wf site full kind shape presentations
  let scheduleB := nativeSchedule source wf site
  let one := fixed_one source wf site shape
  let atom := nativeAtom source wf site shape
  let mu := (freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
    (d := d) (freePresentations source wf site P) epsilon
  letI : SFinite mu :=
    (freeSchedule source wf site schedule).sFinite_definition73ScheduledRegularJointMeasure
      (freePresentations source wf site P) epsilon
  let C : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ (d - 1))
  let E : ℝ≥0∞ := ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed) epsilon)
  let N := nativeState source wf site full kind shape (d := d)
    schedule last presentations epsilon atom
  let F : AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free) → ℝ≥0∞ :=
    fun pair => angularFlux source wf site full kind shape pair *
      Q (recoverOriginalCutPair source wf S d (pair.2, N pair))
  let G : Definition73AllEdgeRealAssociatedVariables d (Free) → ℝ≥0∞ :=
    fun state => ∫⁻ next, Q (recoverOriginalCutPair source wf S d (state, next))
      ∂retainedFixedBottomKernel scheduleB pB epsilon (copiedBottom source wf site full state)
  have hN : Measurable N :=
    measurable_nativeState source wf site full kind shape schedule last presentations epsilon atom
  have hF : Measurable F :=
    (measurable_angularFlux source wf site full kind shape).mul
      (hQ.comp ((measurable_recoverOriginalCutPair source wf S d).comp
        (measurable_snd.prodMk hN)))
  have normalized : E * C = 1 :=
    ActualOneFixedBottomNormalization.ofReal_associatedEpsilonFactor_mul_surfaceScalar
      scheduleB pB one fixedPath
      (bottomShape source wf site full kind shape presentations atom)
      (fixedShape source wf site full kind shape schedule last presentations atom) he
  have angular_eq :
      (fun state => ∫⁻ theta, F (theta, state) ∂angularMeasure d) =ᵐ[mu]
        (fun state => E * G state) := by
    filter_upwards [ae_freeSource_copied_first_anchor source wf site full kind shape
      schedule last presentations epsilon] with state anchors
    let first := firstFixedBottom source wf site full kind shape schedule last presentations atom
    have hQstate : Measurable
        (fun next : Definition73AllEdgeRealAssociatedVariables d (Fixed) =>
          Q (recoverOriginalCutPair source wf S d (state, next))) :=
      hQ.comp ((measurable_recoverOriginalCutPair source wf S d).comp
        (measurable_const.prodMk measurable_id))
    have localLaw :=
      ActualOneFixedBottomAngular.lintegral_retainedFixedBottomKernel_normalized_angular
        hd scheduleB fixedPath pB one
        (bottomShape source wf site full kind shape presentations atom)
        (fixedShape source wf site full kind shape schedule last presentations atom)
        he (copiedBottom source wf site full state) hQstate
    change E * G state =
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        ENNReal.ofReal (-min
          (⟪(copiedBottom source wf site full state first).2 - velocity,
            (omega : Velocity d)⟫_ℝ) 0) *
          Q (recoverOriginalCutPair source wf S d
            (state, N ((time, (omega, velocity)), state)))
          ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume at localLaw
    have fluxRead (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
        ENNReal.ofReal (-min
          (⟪(copiedBottom source wf site full state first).2 - velocity,
            (omega : Velocity d)⟫_ℝ) 0) =
          angularFlux source wf site full kind shape ((time, (omega, velocity)), state) := by
      rw [anchors atom]
      rfl
    have converted : E * G state =
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
          F ((time, (omega, velocity)), state)
          ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume := by
      apply localLaw.trans
      apply lintegral_congr
      intro time
      apply lintegral_congr
      intro omega
      apply lintegral_congr
      intro velocity
      exact congrArg (fun coefficient : ℝ≥0∞ => coefficient *
        Q (recoverOriginalCutPair source wf S d
          (state, N ((time, (omega, velocity)), state)))) (fluxRead time omega velocity)
    have hFstate : Measurable (fun theta : AngularVariables d => F (theta, state)) :=
      hF.comp (f := fun theta : AngularVariables d => (theta, state))
        (measurable_id.prodMk measurable_const)
    exact (angular_lintegral (fun theta => F (theta, state)) hFstate).trans converted.symm
  calc
    _ = C * ∫⁻ theta : AngularVariables d, ∫⁻ state, F (theta, state) ∂mu
        ∂angularMeasure d :=
      lintegral_original_eq_angular_native source wf site full kind shape schedule last
        presentations originalSchedule originalPresentations hd he atom hQ
    _ = C * ∫⁻ state, ∫⁻ theta : AngularVariables d, F (theta, state)
        ∂angularMeasure d ∂mu :=
      congrArg (fun value : ℝ≥0∞ => C * value) (lintegral_lintegral_swap hF.aemeasurable)
    _ = C * ∫⁻ state, E * G state ∂mu :=
      congrArg (fun value : ℝ≥0∞ => C * value) (lintegral_congr_ae angular_eq)
    _ = C * (E * ∫⁻ state, G state ∂mu) :=
      congrArg (fun value : ℝ≥0∞ => C * value)
        (lintegral_const_mul' E G ENNReal.ofReal_ne_top)
    _ = _ := by
      rw [← mul_assoc, mul_comm C E, normalized, one_mul]

end

end Boltzmann.Molecule.ActualNormalCNativeSource
