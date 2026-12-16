module

public import Boltzmann.Molecule.ActualCStepOriginalFlux
public import Boltzmann.Molecule.ActualNormalCJointReadback
public import Boltzmann.Molecule.ActualNativeKeptFreeReadback

/-!
# Actual selected C: joint original-state and physical-flux observation

The finite mixed selected-word proof needs both the current complete free
state and the original physical flux, not a supplied scalar trace. The
existing TOP/FIRST and BOTTOM/LAST joint source producers retain the free
reader under their OWN flux-weighted law. The pointwise original C flux
readback then identifies the head factor without changing the measure.
The surface factor occurs once; no weighted AE claim is deweighted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCFluxJointSource

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNativeFreeSpine ActualNativeKeptFreeReadback ActualMixedNormalAngularPrefix
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualNormalThreeAngularChart
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
  (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
  (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
    Finset.univ Finset.univ) (geometry : CGeometry source site)

local notation "A" => generalCutOutputData source wf (Finset.univ.erase site) true
local notation "awf" => generalCutOutputData_wellFormed source wf (Finset.univ.erase site) true

/-- Dispatch the existing genuine joint law to the SAME geometry, actual
canonical free source, complete restoration and single angular flux. -/
theorem lintegral_original_joint_eq_angular_free
    (schedule : source.incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {F : Definition73AllEdgeRealAssociatedVariables d (A).incidence ×
      Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ original, F (freeReader source wf (Finset.univ.erase site) d original, original)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ENNReal.ofReal (epsilon ^ (d - 1)) * ∫⁻ theta, ∫⁻ state,
        ActualNormalCStepAngular.flux source wf site full kind shape geometry state theta *
          F (state, ActualNormalCStepAngular.restore source wf site full kind shape
            geometry epsilon state theta)
        ∂actualSource A awf d epsilon ∂angularMeasure d := by
  cases geometry with
  | inl first =>
      have law := ActualNormalCJointReadback.lintegral_original_eq_top_angular_joint
        source wf site full kind shape first.val first.property (canonicalFamily wf)
        schedule presentations hd he hF
      rw [(freeSchedule source wf site first.val).definition73ScheduledRegularJointMeasure_eq_of_choices
        (canonicalSchedule awf) (awf).linePathWellFormed
        (freePresentations source wf site
          (chosenPresentations source wf site full kind shape (canonicalFamily wf)))
        (canonicalFamily awf) epsilon] at law
      exact law
  | inr last =>
      have law := ActualNormalCJointReadback.lintegral_original_eq_bottom_angular_joint
        source wf site full kind shape last.val last.property (canonicalFamily wf)
        schedule presentations hd he hF
      rw [(freeSchedule source wf site last.val).definition73ScheduledRegularJointMeasure_eq_of_choices
        (canonicalSchedule awf) (awf).linePathWellFormed
        (freePresentations source wf site
          (chosenPresentations source wf site full kind shape (canonicalFamily wf)))
        (canonicalFamily awf) epsilon] at law
      exact law

private theorem measurable_currentFlux {d : ℕ} (epsilon : ℝ) :
    Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d source.incidence =>
      definition73IncomingFlux epsilon
        (state.2 site, (canonicalFamily wf site).incomingPhasePair state.1)) := by
  have measurableFlux : Measurable (definition73IncomingFlux (d := d) epsilon) := by
    unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
    fun_prop
  exact measurableFlux.comp
    (((measurable_pi_apply site).comp measurable_snd).prodMk
      ((canonicalFamily wf site).measurable_incomingPhasePair.comp measurable_fst))

/-- The physical original head flux is retained with BOTH free and original
states through the actual selected-C source, with no supplied trace-matching
premise. This is the local input for the mixed finite flux-observation induction. -/
theorem lintegral_original_flux_joint_eq_angular_free
    (schedule : source.incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {W : Definition73AllEdgeRealAssociatedVariables d (A).incidence ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.incidence) → ℝ≥0∞}
    (hW : Measurable W) :
    (∫⁻ original, W (freeReader source wf (Finset.univ.erase site) d original,
        (definition73IncomingFlux epsilon
          (original.2 site, (canonicalFamily wf site).incomingPhasePair original.1), original))
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ENNReal.ofReal (epsilon ^ (d - 1)) * ∫⁻ theta, ∫⁻ state,
        ActualNormalCStepAngular.flux source wf site full kind shape geometry state theta *
          W (state, (ActualNormalCStepAngular.flux source wf site full kind shape geometry state theta,
            ActualNormalCStepAngular.restore source wf site full kind shape
              geometry epsilon state theta))
        ∂actualSource A awf d epsilon ∂angularMeasure d := by
  have law := lintegral_original_joint_eq_angular_free source wf site full kind shape geometry
    schedule presentations hd he
    (hW.comp (measurable_fst.prodMk
      (((measurable_currentFlux source wf site epsilon).comp measurable_snd).prodMk measurable_snd)))
  simpa only [Function.comp_def,
    ActualCStepOriginalFlux.incomingFlux_restore source wf site full kind shape geometry he]
    using law

end

end Boltzmann.Molecule.ActualCFluxJointSource
