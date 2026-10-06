module

public import Boltzmann.Molecule.ActualNormalCRecoveredStep
public import Boltzmann.Molecule.ActualNormalCStepAngular

/-!
# Dependent selected C/O integration on an existing actual cut tree

Selection records only actual co-singleton geometry on the EXISTING CutTree.
Both C branches retain their actual top-FIRST or bottom-LAST geometric choice;
only selected C/O branches acquire independent angular variables. Kept C/O
steps integrate their actual recovered-state kernels at the CURRENT free
state, with their own fixed-child epsilon factors. Selected steps contribute
one flux and the full restored test INSIDE the remaining dependent pairing.

Joint parameter/angle measurability and independent-parameter Tonelli follow
the same recursion. No state-dependent kernel is permuted, no later flux is
frozen before a kept step samples its state, and no source law is a field or
premise. Source equality is the separate actual-producer induction, not a
conclusion of this analytic layer. General fixed-subtree/P8.18 coverage and
the Section 9 support and quantitative estimates are not asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedSelectedSpine

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualNormalThreeAngularChart
open scoped ENNReal

noncomputable section

/-- Geometric selection on the existing literal tree; no analytic fields. -/
inductive Selection : {data : MoleculeData} → {wf : data.WellFormed} →
    CutTree data wf → Type
  | leaf (data : MoleculeData) (wf : data.WellFormed) : Selection (.leaf data wf)
  | normalKeep {source target : MoleculeData} (deletion : ODeletion source target)
      (shape : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
          Finset.univ Finset.univ)
      (free : CutTree
        (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true)
        (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true))
      (next : Selection free) :
      Selection (CutTree.cut (data := source) (wellFormed := deletion.sourceWellFormed)
        (Finset.univ.erase deletion.site.atom) free
        (.leaf _ (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) false)))
  | normalSelect {source target : MoleculeData} (deletion : ODeletion source target)
      (shape : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
          Finset.univ Finset.univ)
      (free : CutTree
        (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true)
        (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true))
      (next : Selection free) :
      Selection (CutTree.cut (data := source) (wellFormed := deletion.sourceWellFormed)
        (Finset.univ.erase deletion.site.atom) free
        (.leaf _ (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) false)))
  | sameSideTwo {source target : MoleculeData} (deletion : ODeletion source target)
      (shape : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsTwo
          Finset.univ Finset.univ)
      (sameSide :
        (∀ edge : (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) false).incidence.Edge,
          edge ∈ (generalCutOutputData source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges ↔
          (generalCutOutputData source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence.IsBottomEnd edge) ∨
        (∀ edge : (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) false).incidence.Edge,
          edge ∈ (generalCutOutputData source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges ↔
          (generalCutOutputData source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence.IsTopEnd edge))
      (free : CutTree
        (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true)
        (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true))
      (next : Selection free) :
      Selection (CutTree.cut (data := source) (wellFormed := deletion.sourceWellFormed)
        (Finset.univ.erase deletion.site.atom) free
        (.leaf _ (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) false)))
  | mixedTwo {source target : MoleculeData} (deletion : ODeletion source target)
      (shape : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsTwo
          Finset.univ Finset.univ)
      (upper lower : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.Port)
      (upperSide : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.portSide upper = .top)
      (lowerSide : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.portSide lower = .bottom)
      (upperFixed : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.edgeForm
          ((generalCutOutputData source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence.portEdge upper) =
              .nonemptyEnd .fixed)
      (lowerFixed : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.edgeForm
          ((generalCutOutputData source deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence.portEdge lower) =
              .nonemptyEnd .fixed)
      (free : CutTree
        (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true)
        (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true))
      (next : Selection free) :
      Selection (CutTree.cut (data := source) (wellFormed := deletion.sourceWellFormed)
        (Finset.univ.erase deletion.site.atom) free
        (.leaf _ (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) false)))
  | collisionKeep {source : MoleculeData} (wf : source.WellFormed)
      (site : source.incidence.Atom) (kind : source.incidence.atomKind site = .C)
      (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
        Finset.univ Finset.univ)
      (free : CutTree (generalCutOutputData source wf (Finset.univ.erase site) true)
        (generalCutOutputData_wellFormed source wf (Finset.univ.erase site) true))
      (next : Selection free) :
      Selection (CutTree.cut (data := source) (wellFormed := wf) (Finset.univ.erase site) free
        (.leaf _ (generalCutOutputData_wellFormed source wf (Finset.univ.erase site) false)))
  | collisionSelect {source : MoleculeData} (wf : source.WellFormed)
      (site : source.incidence.Atom) (kind : source.incidence.atomKind site = .C)
      (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
        Finset.univ Finset.univ)
      (free : CutTree (generalCutOutputData source wf (Finset.univ.erase site) true)
        (generalCutOutputData_wellFormed source wf (Finset.univ.erase site) true))
      (next : Selection free) :
      Selection (CutTree.cut (data := source) (wellFormed := wf) (Finset.univ.erase site) free
        (.leaf _ (generalCutOutputData_wellFormed source wf (Finset.univ.erase site) false)))

def selectedCount {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) : ℕ :=
  match selection with
  | .leaf _ _ => 0
  | .normalKeep _ _ _ next => selectedCount next
  | .normalSelect _ _ _ next => selectedCount next + 1
  | .sameSideTwo _ _ _ _ next => selectedCount next
  | .mixedTwo _ _ _ _ _ _ _ _ _ next => selectedCount next
  | .collisionKeep _ _ _ _ _ next => selectedCount next
  | .collisionSelect _ _ _ _ _ next => selectedCount next + 1

/-- Both C branches keep the actual side/schedule choice. Only selected O
nodes add an old free edge; no choice stores an analytic equality. -/
def Choices {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) : Type :=
  match selection with
  | .leaf _ _ => PUnit
  | .normalKeep _ _ _ next => Choices next
  | .normalSelect deletion _ _ next =>
      (generalCutOutputData _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true).incidence.Edge × Choices next
  | .sameSideTwo _ _ _ _ next => Choices next
  | .mixedTwo _ _ _ _ _ _ _ _ _ next => Choices next
  | @Selection.collisionKeep source _ site _ _ _ next =>
      ActualMixedNormalAngularPrefix.CGeometry source site × Choices next
  | @Selection.collisionSelect source _ site _ _ _ next =>
      ActualMixedNormalAngularPrefix.CGeometry source site × Choices next

@[reducible] def Angles {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) (d : ℕ) : Type :=
  match selection with
  | .leaf _ _ => PUnit
  | .normalKeep _ _ _ next => Angles next d
  | .normalSelect _ _ _ next => AngularVariables d × Angles next d
  | .sameSideTwo _ _ _ _ next => Angles next d
  | .mixedTwo _ _ _ _ _ _ _ _ _ next => Angles next d
  | .collisionKeep _ _ _ _ _ next => Angles next d
  | .collisionSelect _ _ _ _ _ next => AngularVariables d × Angles next d

@[reducible] private def angleSpace {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) (d : ℕ) :
    MeasurableSpace (Angles selection d) :=
  match selection with
  | .leaf _ _ => inferInstanceAs (MeasurableSpace PUnit)
  | .normalKeep _ _ _ next => angleSpace next d
  | .normalSelect _ _ _ next =>
      MeasurableSpace.prod (inferInstanceAs (MeasurableSpace (AngularVariables d))) (angleSpace next d)
  | .sameSideTwo _ _ _ _ next => angleSpace next d
  | .mixedTwo _ _ _ _ _ _ _ _ _ next => angleSpace next d
  | .collisionKeep _ _ _ _ _ next => angleSpace next d
  | .collisionSelect _ _ _ _ _ next =>
      MeasurableSpace.prod (inferInstanceAs (MeasurableSpace (AngularVariables d))) (angleSpace next d)

@[reducible] instance measurableSpaceAngles {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) (d : ℕ) :
    MeasurableSpace (Angles selection d) := angleSpace selection d

/-- Only selected C/O nodes contribute independent angular measures. -/
def selectedAngleMeasure {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) (d : ℕ) : Measure (Angles selection d) :=
  match selection with
  | .leaf _ _ => Measure.dirac PUnit.unit
  | .normalKeep _ _ _ next => selectedAngleMeasure next d
  | .normalSelect _ _ _ next => (angularMeasure d).prod (selectedAngleMeasure next d)
  | .sameSideTwo _ _ _ _ next => selectedAngleMeasure next d
  | .mixedTwo _ _ _ _ _ _ _ _ _ next => selectedAngleMeasure next d
  | .collisionKeep _ _ _ _ _ next => selectedAngleMeasure next d
  | .collisionSelect _ _ _ _ _ next => (angularMeasure d).prod (selectedAngleMeasure next d)

instance sFinite_selectedAngleMeasure {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) (d : ℕ) :
    SFinite (selectedAngleMeasure selection d) := by
  induction selection with
  | leaf _ _ => change SFinite (Measure.dirac PUnit.unit); infer_instance
  | normalKeep _ _ _ next ih => exact ih
  | normalSelect deletion shape free next ih =>
      letI := ih
      change SFinite ((angularMeasure d).prod (selectedAngleMeasure next d))
      infer_instance
  | sameSideTwo _ _ _ _ next ih => exact ih
  | mixedTwo _ _ _ _ _ _ _ _ _ next ih => exact ih
  | collisionKeep _ _ _ _ _ next ih => exact ih
  | collisionSelect path site kind shape free next ih =>
      letI := ih
      change SFinite ((angularMeasure d).prod (selectedAngleMeasure next d))
      infer_instance

/-- The dependent kept-kernel word and selected flux/restoration word share
the SAME full current state. Every leaf/kept normalization stays in place. -/
def normalizedPairing {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree)
    (choices : Choices selection) (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (theta : Angles selection d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) : ℝ≥0∞ :=
  match selection with
  | .leaf data wf =>
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ state, Q state ∂actualSource data wf d epsilon
  | .normalKeep deletion shape _free next =>
      normalizedPairing next choices
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta
        (fun state => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
          ∫⁻ output, Q output ∂normalStepKernel deletion full shape d epsilon state)
  | .normalSelect deletion _shape _free next =>
      normalizedPairing next choices.2
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta.2
        (fun state => flux deletion choices.1 state theta.1 *
          Q (restore deletion choices.1 epsilon state theta.1))
  | .sameSideTwo deletion shape sameSide _free next =>
      normalizedPairing next choices
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta
        (fun state => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
          ∫⁻ output, Q output ∂sameSideStepKernel deletion full shape sameSide d epsilon state)
  | .mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed _free next =>
      normalizedPairing next choices
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta
        (fun state => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) false).incidence epsilon) *
          ∫⁻ output, Q output ∂mixedStepKernel deletion full shape upper lower
            upperSide lowerSide upperFixed lowerFixed d epsilon state)
  | .collisionKeep path site kind shape _free next =>
      normalizedPairing next choices.2
        (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) d epsilon theta
        (fun state => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData _ path (Finset.univ.erase site) false).incidence epsilon) *
          ∫⁻ output, Q output
            ∂ActualNormalCRecoveredStep.stepKernel _ path site full kind shape choices.1
              d epsilon state)
  | .collisionSelect path site kind shape _free next =>
      normalizedPairing next choices.2
        (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) d epsilon theta.2
        (fun state => ActualNormalCStepAngular.flux _ path site full kind shape choices.1
            state theta.1 *
          Q (ActualNormalCStepAngular.restore _ path site full kind shape choices.1
            epsilon state theta.1))

private instance sFinite_actualSource (data : MoleculeData) (wf : data.WellFormed)
    (d : ℕ) (epsilon : ℝ) : SFinite (actualSource data wf d epsilon) :=
  (canonicalSchedule wf).sFinite_definition73ScheduledRegularJointMeasure
    (canonicalFamily wf) epsilon

private theorem measurable_weighted_step_parameter
    {X Y Theta : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Theta]
    (c : ℝ≥0∞) (K : Kernel X Y) [IsSFiniteKernel K]
    {H : Theta × Y → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun input : Theta × X =>
      c * ∫⁻ output, H (input.1, output) ∂K input.2) := by
  let lifted : Kernel (Theta × X) Y := K.comap Prod.snd measurable_snd
  letI : IsSFiniteKernel lifted := by dsimp only [lifted]; infer_instance
  have hBody : Measurable (fun point : (Theta × X) × Y => H (point.1.1, point.2)) :=
    hH.comp (measurable_fst.fst.prodMk measurable_snd)
  have hIntegral : Measurable (fun input : Theta × X =>
      ∫⁻ output, H (input.1, output) ∂K input.2) := by
    simpa only [lifted, Kernel.comap_apply] using
      (hBody.lintegral_kernel_prod_right' (κ := lifted))
  exact measurable_const.mul hIntegral

private theorem weighted_step_lintegral
    {X Y Theta : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Theta]
    (c : ℝ≥0∞) (hc : c ≠ ∞) (K : Kernel X Y) [IsSFiniteKernel K]
    (nu : Measure Theta) [SFinite nu]
    {H : Theta × Y → ℝ≥0∞} (hH : Measurable H) (state : X) :
    c * (∫⁻ output, ∫⁻ theta, H (theta, output) ∂nu ∂K state) =
      ∫⁻ theta, c * ∫⁻ output, H (theta, output) ∂K state ∂nu := by
  rw [lintegral_lintegral_swap (f := fun output theta => H (theta, output))
    (hH.comp measurable_swap).aemeasurable]
  exact (lintegral_const_mul' c _ hc).symm

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-- Joint external-parameter and selected-C/O-angle measurability, through
the SAME dependent kept kernels and selected full-state continuations. -/
theorem measurable_normalizedPairing_parameter
    (selection : Selection tree) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices selection)
      {Theta : Type*} [MeasurableSpace Theta]
      {H : Theta × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞},
      Measurable H →
      Measurable (fun input : Theta × Angles selection d =>
        normalizedPairing selection choices full d epsilon input.2
          (fun state => H (input.1, state))) := by
  induction selection with
  | @leaf data wf =>
      intro full choices Theta _ H hH
      exact measurable_const.mul
        ((hH.lintegral_prod_right' (ν := actualSource data wf d epsilon)).comp measurable_fst)
  | normalKeep deletion shape free next ih =>
      intro full choices Theta _ H hH
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices
        (measurable_weighted_step_parameter _ (normalStepKernel deletion full shape d epsilon) hH)
  | @normalSelect source target deletion shape free next ih =>
      intro full choices Theta _ H hH
      let A := generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let freeFull := generalCutOutput_free_isFull source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      let body : (Theta × AngularVariables d) ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence → ℝ≥0∞ :=
        fun point => flux deletion choices.1 point.2 point.1.2 *
          H (point.1.1, restore deletion choices.1 epsilon point.2 point.1.2)
      have inputMeas : Measurable (fun point : (Theta × AngularVariables d) ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (point.2, point.1.2)) := measurable_snd.prodMk measurable_fst.snd
      have hRead := (measurable_restore deletion choices.1 epsilon).comp
        (f := fun point : (Theta × AngularVariables d) ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (point.2, point.1.2)) inputMeas
      have hFlux := (measurable_flux deletion choices.1).comp
        (f := fun point : (Theta × AngularVariables d) ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (point.2, point.1.2)) inputMeas
      have hBody : Measurable body := hFlux.mul (hH.comp (measurable_fst.fst.prodMk hRead))
      have tailMeas := ih freeFull choices.2 hBody
      exact tailMeas.comp
        (f := fun input : Theta × (AngularVariables d × Angles next d) =>
          ((input.1, input.2.1), input.2.2))
        ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  | sameSideTwo deletion shape sameSide free next ih =>
      intro full choices Theta _ H hH
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices
        (measurable_weighted_step_parameter _
          (sameSideStepKernel deletion full shape sameSide d epsilon) hH)
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next ih =>
      intro full choices Theta _ H hH
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices
        (measurable_weighted_step_parameter _
          (mixedStepKernel deletion full shape upper lower upperSide lowerSide
            upperFixed lowerFixed d epsilon) hH)
  | collisionKeep path site kind shape free next ih =>
      intro full choices Theta _ H hH
      exact ih (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) choices.2
        (measurable_weighted_step_parameter _
          (ActualNormalCRecoveredStep.stepKernel _ path site full kind shape choices.1 d epsilon) hH)
  | @collisionSelect source path site kind shape free next ih =>
      intro full choices Theta _ H hH
      let A := generalCutOutputData source path (Finset.univ.erase site) true
      let freeFull := generalCutOutput_free_isFull source path (Finset.univ.erase site) full
      let body : (Theta × AngularVariables d) ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence → ℝ≥0∞ :=
        fun point => ActualNormalCStepAngular.flux source path site full kind shape choices.1
            point.2 point.1.2 *
          H (point.1.1, ActualNormalCStepAngular.restore source path site full kind shape choices.1
            epsilon point.2 point.1.2)
      have inputMeas : Measurable (fun point : (Theta × AngularVariables d) ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (point.2, point.1.2)) := measurable_snd.prodMk measurable_fst.snd
      have hRead :=
        (ActualNormalCStepAngular.measurable_restore source path site full kind shape choices.1 epsilon).comp
          (f := fun point : (Theta × AngularVariables d) ×
            Definition73AllEdgeRealAssociatedVariables d A.incidence =>
            (point.2, point.1.2)) inputMeas
      have hFlux :=
        (ActualNormalCStepAngular.measurable_flux source path site full kind shape choices.1).comp
          (f := fun point : (Theta × AngularVariables d) ×
            Definition73AllEdgeRealAssociatedVariables d A.incidence =>
            (point.2, point.1.2)) inputMeas
      have hBody : Measurable body := hFlux.mul (hH.comp (measurable_fst.fst.prodMk hRead))
      have tailMeas := ih freeFull choices.2 hBody
      exact tailMeas.comp
        (f := fun input : Theta × (AngularVariables d × Angles next d) =>
          ((input.1, input.2.1), input.2.2))
        ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

/-- At every supplied selected-angle tuple, commute ONLY an independent
s-finite parameter integral with the SAME dependent normalized word. -/
theorem normalizedPairing_lintegral
    (selection : Selection tree) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices selection) (theta : Angles selection d)
      {Theta : Type*} [MeasurableSpace Theta] (nu : Measure Theta) [SFinite nu]
      {H : Theta × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞},
      Measurable H →
      normalizedPairing selection choices full d epsilon theta
          (fun state => ∫⁻ parameter, H (parameter, state) ∂nu) =
        ∫⁻ parameter, normalizedPairing selection choices full d epsilon theta
          (fun state => H (parameter, state)) ∂nu := by
  induction selection with
  | @leaf data wf =>
      intro full choices theta Theta _ nu _ H hH
      dsimp only [normalizedPairing]
      rw [lintegral_lintegral_swap (f := fun output parameter => H (parameter, output))
        (hH.comp measurable_swap).aemeasurable]
      exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  | normalKeep deletion shape free next ih =>
      intro full choices theta Theta _ nu _ H hH
      dsimp only [normalizedPairing]
      simp_rw [weighted_step_lintegral _ ENNReal.ofReal_ne_top
        (normalStepKernel deletion full shape d epsilon) nu hH]
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices theta nu
        (measurable_weighted_step_parameter _ (normalStepKernel deletion full shape d epsilon) hH)
  | @normalSelect source target deletion shape free next ih =>
      intro full choices theta Theta _ nu _ H hH
      dsimp only [normalizedPairing]
      let A := generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let body : Theta × Definition73AllEdgeRealAssociatedVariables d A.incidence → ℝ≥0∞ :=
        fun point => flux deletion choices.1 point.2 theta.1 *
          H (point.1, restore deletion choices.1 epsilon point.2 theta.1)
      have inputMeas : Measurable (fun point : Theta ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (point.2, theta.1)) := measurable_snd.prodMk measurable_const
      have hRead := (measurable_restore deletion choices.1 epsilon).comp
        (f := fun point : Theta × Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (point.2, theta.1)) inputMeas
      have hFlux := (measurable_flux deletion choices.1).comp
        (f := fun point : Theta × Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (point.2, theta.1)) inputMeas
      have hBody : Measurable body := hFlux.mul (hH.comp (measurable_fst.prodMk hRead))
      have same :
          (fun state : Definition73AllEdgeRealAssociatedVariables d A.incidence =>
            flux deletion choices.1 state theta.1 *
              ∫⁻ parameter, H (parameter, restore deletion choices.1 epsilon state theta.1) ∂nu) =
          (fun state => ∫⁻ parameter, body (parameter, state) ∂nu) := by
        funext state
        exact (lintegral_const_mul' (flux deletion choices.1 state theta.1) _
          (by exact ENNReal.ofReal_ne_top)).symm
      rw [same]
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 theta.2 nu hBody
  | sameSideTwo deletion shape sameSide free next ih =>
      intro full choices theta Theta _ nu _ H hH
      dsimp only [normalizedPairing]
      simp_rw [weighted_step_lintegral _ ENNReal.ofReal_ne_top
        (sameSideStepKernel deletion full shape sameSide d epsilon) nu hH]
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices theta nu
        (measurable_weighted_step_parameter _
          (sameSideStepKernel deletion full shape sameSide d epsilon) hH)
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next ih =>
      intro full choices theta Theta _ nu _ H hH
      dsimp only [normalizedPairing]
      simp_rw [weighted_step_lintegral _ ENNReal.ofReal_ne_top
        (mixedStepKernel deletion full shape upper lower upperSide lowerSide
          upperFixed lowerFixed d epsilon) nu hH]
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices theta nu
        (measurable_weighted_step_parameter _
          (mixedStepKernel deletion full shape upper lower upperSide lowerSide
            upperFixed lowerFixed d epsilon) hH)
  | collisionKeep path site kind shape free next ih =>
      intro full choices theta Theta _ nu _ H hH
      dsimp only [normalizedPairing]
      simp_rw [weighted_step_lintegral _ ENNReal.ofReal_ne_top
        (ActualNormalCRecoveredStep.stepKernel _ path site full kind shape choices.1 d epsilon) nu hH]
      exact ih (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) choices.2 theta nu
        (measurable_weighted_step_parameter _
          (ActualNormalCRecoveredStep.stepKernel _ path site full kind shape choices.1 d epsilon) hH)
  | @collisionSelect source path site kind shape free next ih =>
      intro full choices theta Theta _ nu _ H hH
      dsimp only [normalizedPairing]
      let A := generalCutOutputData source path (Finset.univ.erase site) true
      let body : Theta × Definition73AllEdgeRealAssociatedVariables d A.incidence → ℝ≥0∞ :=
        fun point => ActualNormalCStepAngular.flux source path site full kind shape choices.1
            point.2 theta.1 *
          H (point.1, ActualNormalCStepAngular.restore source path site full kind shape choices.1
            epsilon point.2 theta.1)
      have inputMeas : Measurable (fun point : Theta ×
          Definition73AllEdgeRealAssociatedVariables d A.incidence =>
          (point.2, theta.1)) := measurable_snd.prodMk measurable_const
      have hRead :=
        (ActualNormalCStepAngular.measurable_restore source path site full kind shape choices.1 epsilon).comp
          (f := fun point : Theta × Definition73AllEdgeRealAssociatedVariables d A.incidence =>
            (point.2, theta.1)) inputMeas
      have hFlux :=
        (ActualNormalCStepAngular.measurable_flux source path site full kind shape choices.1).comp
          (f := fun point : Theta × Definition73AllEdgeRealAssociatedVariables d A.incidence =>
            (point.2, theta.1)) inputMeas
      have hBody : Measurable body := hFlux.mul (hH.comp (measurable_fst.prodMk hRead))
      have same :
          (fun state : Definition73AllEdgeRealAssociatedVariables d A.incidence =>
            ActualNormalCStepAngular.flux source path site full kind shape choices.1 state theta.1 *
              ∫⁻ parameter, H (parameter,
                ActualNormalCStepAngular.restore source path site full kind shape choices.1
                  epsilon state theta.1) ∂nu) =
          (fun state => ∫⁻ parameter, body (parameter, state) ∂nu) := by
        funext state
        exact (lintegral_const_mul'
          (ActualNormalCStepAngular.flux source path site full kind shape choices.1 state theta.1) _
          (ActualNormalCStepAngular.flux_ne_top source path site full kind shape choices.1
            state theta.1)).symm
      rw [same]
      exact ih (generalCutOutput_free_isFull source path (Finset.univ.erase site) full)
        choices.2 theta.2 nu hBody

end

end Boltzmann.Molecule.ActualMixedSelectedSpine
