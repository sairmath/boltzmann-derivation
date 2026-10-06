module

public import Boltzmann.Molecule.ActualNormalThreeAngularChart
public import Boltzmann.Molecule.ActualNativeFreeSpine

/-!
# Finite actual normal-O angular prefixes

A chain follows only genuine normalThree constructors of the EXISTING
FreeSpine. It may stop before any remaining subtree. Its angular variables
form a finite product, its final source is the actual remaining molecule's
scheduled regular source, and its complete restoration and flux product are
defined independently. Every anchor is chosen before dimension, epsilon or Q.
The current anchor is read only AFTER the remaining state is reconstructed.

The proof uses the actual one-cut source law and s-finite Tonelli, retaining
all empty components and signed clocks. There is no source/independence/L1
premise, probability normalization, or shrinking-limit interchange. This is
not arbitrary C/mixed-node coverage or the complete statement of (9.66).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalThreeAngularPrefix

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualNormalThreeAngularChart
open scoped ENNReal

noncomputable section

/-- Pure geometry on an existing actual spine; no analytic law is a field. -/
inductive NormalPrefix : {data : MoleculeData} → {wf : data.WellFormed} →
    {tree : CutTree data wf} → FreeSpine tree → Type
  | stop {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
      (spine : FreeSpine tree) : NormalPrefix spine
  | step {source target : MoleculeData} (deletion : ODeletion source target)
      (shape : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
          Finset.univ Finset.univ)
      (free : CutTree
        (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true)
        (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true))
      (rest : FreeSpine free) (next : NormalPrefix rest) :
      NormalPrefix (FreeSpine.normalThree deletion shape free rest)

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
  {spine : FreeSpine tree}

def length {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    {spine : FreeSpine tree} (chain : NormalPrefix spine) : ℕ :=
  match chain with
  | .stop _ => 0
  | .step _ _ _ _ next => length next + 1

/-- The exact remaining actual free output, not a replacement carrier. -/
def remainderData {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    {spine : FreeSpine tree} (chain : NormalPrefix spine) : MoleculeData :=
  match chain with
  | .stop _ => data
  | .step _ _ _ _ next => remainderData next

theorem remainderWellFormed {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree}
    (chain : NormalPrefix spine) : (remainderData chain).WellFormed :=
  match chain with
  | .stop _ => wf
  | .step _ _ _ _ next => remainderWellFormed next

/-- One actual old-edge label per extracted node; no analytic parameters. -/
def Anchors {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    {spine : FreeSpine tree} (chain : NormalPrefix spine) : Type :=
  match chain with
  | .stop _ => PUnit
  | .step deletion _ _ _ next =>
      (generalCutOutputData _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true).incidence.Edge × Anchors next

/-- Root angular variable first; the zero-length product has one point. -/
@[reducible] def Angles {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree}
    (chain : NormalPrefix spine) (d : ℕ) : Type :=
  match chain with
  | .stop _ => PUnit
  | .step _ _ _ _ next => AngularVariables d × Angles next d

@[reducible] private def angleSpace {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (chain : NormalPrefix spine) (d : ℕ) :
    MeasurableSpace (Angles chain d) :=
  match chain with
  | .stop _ => inferInstanceAs (MeasurableSpace PUnit)
  | .step _ _ _ _ next =>
      MeasurableSpace.prod (inferInstanceAs (MeasurableSpace (AngularVariables d)))
        (angleSpace next d)

@[reducible] instance measurableSpaceAngles (chain : NormalPrefix spine) (d : ℕ) :
    MeasurableSpace (Angles chain d) := angleSpace chain d

/-- Only existing finite product measures; no flux or Jacobian is hidden here. -/
def prefixAngularMeasure {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (chain : NormalPrefix spine) (d : ℕ) :
    Measure (Angles chain d) :=
  match chain with
  | .stop _ => Measure.dirac PUnit.unit
  | .step _ _ _ _ next => (angularMeasure d).prod (prefixAngularMeasure next d)

instance sFinite_prefixAngularMeasure (chain : NormalPrefix spine) (d : ℕ) :
    SFinite (prefixAngularMeasure chain d) := by
  induction chain with
  | stop _ => change SFinite (Measure.dirac PUnit.unit); infer_instance
  | step deletion shape free rest next ih =>
      letI := ih
      change SFinite ((angularMeasure d).prod (prefixAngularMeasure next d))
      infer_instance

private def regularSource (M : MoleculeData) (path : M.WellFormed)
    (d : ℕ) (epsilon : ℝ) :
    Measure (Definition73AllEdgeRealAssociatedVariables d M.incidence) :=
  (path.parentAcyclic.definition73AtomLinearization).definition73ScheduledRegularJointMeasure
    path.definition73AtomBranchPresentationFamily epsilon

/-- The independently defined original scheduled source of the remainder. -/
def remainingSource (chain : NormalPrefix spine) (d : ℕ) (epsilon : ℝ) :
    Measure (Definition73AllEdgeRealAssociatedVariables d (remainderData chain).incidence) :=
  regularSource (remainderData chain) (remainderWellFormed chain) d epsilon

private instance remainingSource_sfinite (chain : NormalPrefix spine) (d : ℕ)
    (epsilon : ℝ) : SFinite (remainingSource chain d epsilon) :=
  (remainderWellFormed chain).parentAcyclic.definition73AtomLinearization.sFinite_definition73ScheduledRegularJointMeasure
      (remainderWellFormed chain).definition73AtomBranchPresentationFamily epsilon

/-- Reconstruct later cuts first, then the current complete original state. -/
def restorePrefix {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (chain : NormalPrefix spine) (d : ℕ) :
    Anchors chain → ℝ →
      Definition73AllEdgeRealAssociatedVariables d (remainderData chain).incidence →
        Angles chain d → Definition73AllEdgeRealAssociatedVariables d data.incidence :=
  match chain with
  | .stop _ => fun _ _ state _ => state
  | .step deletion _ _ _ next => fun anchors epsilon state theta =>
      restore deletion anchors.1 epsilon
        (restorePrefix next d anchors.2 epsilon state theta.2) theta.1

/-- Each actual incoming flux occurs once, at its current restored anchor. -/
def fluxProduct {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (chain : NormalPrefix spine) (d : ℕ) :
    Anchors chain → ℝ →
      Definition73AllEdgeRealAssociatedVariables d (remainderData chain).incidence →
        Angles chain d → ℝ≥0∞ :=
  match chain with
  | .stop _ => fun _ _ _ _ => 1
  | .step deletion _ _ _ next => fun anchors epsilon state theta =>
      fluxProduct next d anchors.2 epsilon state theta.2 *
        flux deletion anchors.1
          (restorePrefix next d anchors.2 epsilon state theta.2) theta.1

theorem measurable_restorePrefix (chain : NormalPrefix spine) (d : ℕ) (epsilon : ℝ) :
    ∀ anchors : Anchors chain, Measurable (fun input :
      Definition73AllEdgeRealAssociatedVariables d (remainderData chain).incidence ×
        Angles chain d => restorePrefix chain d anchors epsilon input.1 input.2) := by
  induction chain with
  | stop _ => intro anchors; exact measurable_fst
  | step deletion shape free rest next ih =>
      rintro ⟨old, remainingAnchors⟩
      have dropMeas : Measurable (fun input :
          Definition73AllEdgeRealAssociatedVariables d (remainderData next).incidence ×
            (AngularVariables d × Angles next d) => (input.1, input.2.2)) :=
        measurable_fst.prodMk measurable_snd.snd
      have tailRead := (ih remainingAnchors).comp dropMeas
      exact (measurable_restore deletion (d := d) old epsilon).comp
        (f := fun input :
          Definition73AllEdgeRealAssociatedVariables d (remainderData next).incidence ×
            (AngularVariables d × Angles next d) =>
          (restorePrefix next d remainingAnchors epsilon input.1 input.2.2, input.2.1))
        (tailRead.prodMk measurable_snd.fst)

theorem measurable_fluxProduct (chain : NormalPrefix spine) (d : ℕ) (epsilon : ℝ) :
    ∀ anchors : Anchors chain, Measurable (fun input :
      Definition73AllEdgeRealAssociatedVariables d (remainderData chain).incidence ×
        Angles chain d => fluxProduct chain d anchors epsilon input.1 input.2) := by
  induction chain with
  | stop _ => intro anchors; exact measurable_const
  | step deletion shape free rest next ih =>
      rintro ⟨old, remainingAnchors⟩
      have dropMeas : Measurable (fun input :
          Definition73AllEdgeRealAssociatedVariables d (remainderData next).incidence ×
            (AngularVariables d × Angles next d) => (input.1, input.2.2)) :=
        measurable_fst.prodMk measurable_snd.snd
      have tailFlux := (ih remainingAnchors).comp dropMeas
      have tailRead := (measurable_restorePrefix next d epsilon remainingAnchors).comp
        dropMeas
      exact tailFlux.mul ((measurable_flux deletion (d := d) old).comp
        (f := fun input :
          Definition73AllEdgeRealAssociatedVariables d (remainderData next).incidence ×
            (AngularVariables d × Angles next d) =>
          (restorePrefix next d remainingAnchors epsilon input.1 input.2.2, input.2.1))
        (tailRead.prodMk measurable_snd.fst))

/-- Literal full angular product outside the actual complete remaining source. -/
def angularPairing (chain : NormalPrefix spine) (anchors : Anchors chain)
    (d : ℕ) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ theta, ∫⁻ state,
    fluxProduct chain d anchors epsilon state theta *
      Q (restorePrefix chain d anchors epsilon state theta)
      ∂remainingSource chain d epsilon ∂prefixAngularMeasure chain d

private theorem measurable_weighted (chain : NormalPrefix spine) (anchors : Anchors chain)
    (d : ℕ) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hQ : Measurable Q) : Measurable (fun input :
      Definition73AllEdgeRealAssociatedVariables d (remainderData chain).incidence ×
        Angles chain d => fluxProduct chain d anchors epsilon input.1 input.2 *
          Q (restorePrefix chain d anchors epsilon input.1 input.2)) :=
  (measurable_fluxProduct chain d epsilon anchors).mul
    (hQ.comp (measurable_restorePrefix chain d epsilon anchors))

private theorem angularPairing_step
    {source target : MoleculeData} (deletion : ODeletion source target)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
        Finset.univ Finset.univ)
    (free : CutTree
      (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true)
      (generalCutOutputData_wellFormed source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true))
    (rest : FreeSpine free) (next : NormalPrefix rest)
    (old : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence.Edge)
    (anchors : Anchors next) (d : ℕ) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    angularPairing (.step deletion shape free rest next) (old, anchors) d epsilon Q =
      ∫⁻ theta, angularPairing next anchors d epsilon
        (fun state => flux deletion old state theta *
          Q (restore deletion old epsilon state theta)) ∂angularMeasure d := by
  let chain : NormalPrefix (FreeSpine.normalThree deletion shape free rest) :=
    NormalPrefix.step deletion shape free rest next
  have inner : Measurable (fun theta : AngularVariables d × Angles next d => ∫⁻ state,
      fluxProduct chain d (old, anchors) epsilon state theta *
        Q (restorePrefix chain d (old, anchors) epsilon state theta)
          ∂remainingSource next d epsilon) :=
    ((measurable_weighted chain (old, anchors) d epsilon Q hQ).comp
      (f := fun input : (AngularVariables d × Angles next d) ×
        Definition73AllEdgeRealAssociatedVariables d (remainderData next).incidence =>
          (input.2, input.1))
      measurable_swap).lintegral_prod_right' (ν := remainingSource next d epsilon)
  unfold angularPairing
  change (∫⁻ theta, ∫⁻ state,
    (fluxProduct next d anchors epsilon state theta.2 *
      flux deletion old (restorePrefix next d anchors epsilon state theta.2) theta.1) *
      Q (restore deletion old epsilon
        (restorePrefix next d anchors epsilon state theta.2) theta.1)
    ∂remainingSource next d epsilon
    ∂(angularMeasure d).prod (prefixAngularMeasure next d)) = _
  dsimp only [chain, fluxProduct, restorePrefix] at inner
  rw [lintegral_prod _ inner.aemeasurable]
  apply lintegral_congr
  intro theta
  apply lintegral_congr
  intro remainingTheta
  apply lintegral_congr
  intro state
  exact mul_assoc _ _ _

private theorem exists_canonical_pairing (chain : NormalPrefix spine) :
    ∃ anchors : Anchors chain, ∀ (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable Q →
      (∫⁻ state, Q state ∂regularSource data wf d epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) ^ length chain *
          angularPairing chain anchors d epsilon Q := by
  induction chain with
  | @stop data wf tree spine =>
      refine ⟨PUnit.unit, ?_⟩
      intro d _ epsilon _ Q _
      change (∫⁻ state, Q state ∂regularSource data wf d epsilon) =
        (1 : ℝ≥0∞) * ∫⁻ _theta : PUnit,
          ∫⁻ state, (1 : ℝ≥0∞) * Q state
            ∂regularSource data wf d epsilon ∂Measure.dirac PUnit.unit
      simp only [one_mul, lintegral_dirac]
  | @step source target deletion shape free rest next ih =>
      let freeWF := generalCutOutputData_wellFormed source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      obtain ⟨old, oneStep⟩ := exists_lintegral_original_eq_angular_product deletion shape
        deletion.sourceWellFormed.parentAcyclic.definition73AtomLinearization
        deletion.targetWellFormed.parentAcyclic.definition73AtomLinearization
        freeWF.parentAcyclic.definition73AtomLinearization
        deletion.sourceWellFormed.definition73AtomBranchPresentationFamily
        deletion.targetWellFormed.definition73AtomBranchPresentationFamily
        freeWF.definition73AtomBranchPresentationFamily
      obtain ⟨anchors, tailLaw⟩ := ih
      refine ⟨(old, anchors), ?_⟩
      intro d hd epsilon he Q hQ
      let c : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ (d - 1))
      let A := generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let mu := regularSource A freeWF d epsilon
      letI : SFinite mu := freeWF.parentAcyclic.definition73AtomLinearization.sFinite_definition73ScheduledRegularJointMeasure
          freeWF.definition73AtomBranchPresentationFamily epsilon
      let G := fun (state : Definition73AllEdgeRealAssociatedVariables d A.incidence)
          (theta : AngularVariables d) =>
        flux deletion old state theta * Q (restore deletion old epsilon state theta)
      have hG : Measurable (fun input :
          Definition73AllEdgeRealAssociatedVariables d A.incidence × AngularVariables d =>
          G input.1 input.2) :=
        (measurable_flux deletion old).mul
          (hQ.comp (measurable_restore deletion old epsilon))
      have finite : c ^ length next ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      have tailIntegral (theta : AngularVariables d) :
          (∫⁻ state, G state theta ∂mu) = c ^ length next *
            angularPairing next anchors d epsilon (fun state => G state theta) :=
        tailLaw d hd epsilon he (fun state => G state theta)
          (hG.comp (f := fun state : Definition73AllEdgeRealAssociatedVariables d A.incidence =>
            (state, theta)) (measurable_id.prodMk measurable_const))
      calc
        _ = c * ∫⁻ state, ∫⁻ theta, G state theta ∂angularMeasure d ∂mu :=
          oneStep d hd epsilon he Q hQ
        _ = c * ∫⁻ theta, ∫⁻ state, G state theta ∂mu ∂angularMeasure d :=
          congrArg (fun value : ℝ≥0∞ => c * value)
            (lintegral_lintegral_swap hG.aemeasurable)
        _ = c * ∫⁻ theta, c ^ length next *
            angularPairing next anchors d epsilon (fun state => G state theta)
              ∂angularMeasure d := by
          exact congrArg (fun value : ℝ≥0∞ => c * value) (lintegral_congr tailIntegral)
        _ = c * (c ^ length next * ∫⁻ theta,
            angularPairing next anchors d epsilon (fun state => G state theta)
              ∂angularMeasure d) := by
          rw [lintegral_const_mul' _ _ finite]
        _ = c ^ (length next + 1) *
            angularPairing (.step deletion shape free rest next) (old, anchors) d epsilon Q := by
          rw [angularPairing_step deletion shape free rest next old anchors d epsilon Q hQ]
          rw [pow_succ, mul_assoc]
          exact mul_left_comm c _ _

/-- All actual old-edge choices precede d, epsilon and the arbitrary complete
test. The remaining actual source is inside EVERY extracted angular variable.
The empty chain is the original source itself. Supplied original choices are
retained by the proved schedule/presentation independence, not an input law. -/
theorem exists_lintegral_original_eq_prefix_angular
    (chain : NormalPrefix spine)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ anchors : Anchors chain, ∀ (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable Q →
      (∫⁻ state, Q state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) ^ length chain *
          angularPairing chain anchors d epsilon Q := by
  obtain ⟨anchors, law⟩ := exists_canonical_pairing chain
  refine ⟨anchors, ?_⟩
  intro d hd epsilon he Q hQ
  rw [schedule.definition73ScheduledRegularJointMeasure_eq_of_choices
    wf.parentAcyclic.definition73AtomLinearization wf.linePathWellFormed
    presentations wf.definition73AtomBranchPresentationFamily epsilon]
  exact law d hd epsilon he Q hQ

end

end Boltzmann.Molecule.ActualNormalThreeAngularPrefix
