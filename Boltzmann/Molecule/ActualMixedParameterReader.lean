module

public import Boltzmann.Molecule.ActualCSelectedParameterReadback
public import Boltzmann.Molecule.ActualMixedSelectedSource
public import Boltzmann.Molecule.ActualNativeKeptFreeReadback

/-!
# Literal mixed selected clock, partner and normal-vector readers

The carrier follows the existing seven-constructor Selection. Each selected
head records (clock, (partner velocity, normal vector)); O uses zero for the
irrelevant normal and C uses its SAME supplied normal. The original-state
reader uses the actual chosen C presentation and FIRST/TOP or LAST/BOTTOM
geometry, with the corresponding negative or positive contact-normal sign.
It is a vector-valued reader on ALL raw states, not a unit-normal subtype.

Every descent uses the actual complete freeReader. Pointwise restoration
identifies only the selected head; the tail is explicitly left at the free
reader of the restored state. No full angular graph, source-AE, measure
identity, terminal-factory alignment or arbitrary-tree coverage is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedParameterReader

open Classical MeasureTheory
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualMixedSelectedSpine ActualMixedSelectedSource
open ActualNativeKeptFreeReadback ActualNormalThreeAngularChart
open ActualMixedNormalAngularPrefix (CGeometry)
open ActualNormalCBottomAngular (chosenPresentations)
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents

noncomputable section

/-- The existing nested selection order, without cardinality-chosen names. -/
@[reducible] def Parameters {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) (d : ℕ) : Type :=
  match selection with
  | .leaf _ _ => PUnit
  | .normalKeep _ _ _ next => Parameters next d
  | .normalSelect _ _ _ next => (ℝ × (Velocity d × Velocity d)) × Parameters next d
  | .sameSideTwo _ _ _ _ next => Parameters next d
  | .mixedTwo _ _ _ _ _ _ _ _ _ next => Parameters next d
  | .collisionKeep _ _ _ _ _ next => Parameters next d
  | .collisionSelect _ _ _ _ _ next => (ℝ × (Velocity d × Velocity d)) × Parameters next d

@[reducible] private def parameterSpace {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) (d : ℕ) :
    MeasurableSpace (Parameters selection d) :=
  match selection with
  | .leaf _ _ => inferInstanceAs (MeasurableSpace PUnit)
  | .normalKeep _ _ _ next => parameterSpace next d
  | .normalSelect _ _ _ next =>
      MeasurableSpace.prod (inferInstanceAs (MeasurableSpace (ℝ × (Velocity d × Velocity d))))
        (parameterSpace next d)
  | .sameSideTwo _ _ _ _ next => parameterSpace next d
  | .mixedTwo _ _ _ _ _ _ _ _ _ next => parameterSpace next d
  | .collisionKeep _ _ _ _ _ next => parameterSpace next d
  | .collisionSelect _ _ _ _ _ next =>
      MeasurableSpace.prod (inferInstanceAs (MeasurableSpace (ℝ × (Velocity d × Velocity d))))
        (parameterSpace next d)

@[reducible] instance measurableSpaceParameters
    {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) (d : ℕ) :
    MeasurableSpace (Parameters selection d) := parameterSpace selection d

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

private theorem measurableEq_prepend (next : Selection tree) (d : ℕ)
    (tailEq : MeasurableEq (Parameters next d)) :
    MeasurableEq ((ℝ × (Velocity d × Velocity d)) × Parameters next d) := by
  letI := tailEq
  constructor
  have head := measurableSet_eq_fun
    (measurable_fst.fst : Measurable (fun point :
      ((ℝ × (Velocity d × Velocity d)) × Parameters next d) ×
        ((ℝ × (Velocity d × Velocity d)) × Parameters next d) => point.1.1))
    measurable_snd.fst
  have tail := measurableSet_eq_fun
    (measurable_fst.snd : Measurable (fun point :
      ((ℝ × (Velocity d × Velocity d)) × Parameters next d) ×
        ((ℝ × (Velocity d × Velocity d)) × Parameters next d) => point.1.2))
    measurable_snd.snd
  simpa only [Set.diagonal, Prod.ext_iff, Set.ofPred_and] using head.inter tail

/-- Literal equality of complete parameter tuples is a measurable event. -/
instance measurableEqParameters (selection : Selection tree) (d : ℕ) :
    MeasurableEq (Parameters selection d) := by
  induction selection with
  | leaf _ _ => change MeasurableEq PUnit; infer_instance
  | normalKeep _ _ _ next ih => exact ih
  | normalSelect _ _ _ next ih => exact measurableEq_prepend next d ih
  | sameSideTwo _ _ _ _ next ih => exact ih
  | mixedTwo _ _ _ _ _ _ _ _ _ next ih => exact ih
  | collisionKeep _ _ _ _ _ next ih => exact ih
  | collisionSelect _ _ _ _ _ next ih => exact measurableEq_prepend next d ih

/-- Selected O forgets its normal; selected C retains the SAME normal vector. -/
def parameterProjection {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) (d : ℕ)
    (theta : Angles selection d) : Parameters selection d :=
  match selection with
  | .leaf _ _ => PUnit.unit
  | .normalKeep _ _ _ next => parameterProjection next d theta
  | .normalSelect _ _ _ next =>
      ((theta.1.1, (theta.1.2.2, 0)), parameterProjection next d theta.2)
  | .sameSideTwo _ _ _ _ next => parameterProjection next d theta
  | .mixedTwo _ _ _ _ _ _ _ _ _ next => parameterProjection next d theta
  | .collisionKeep _ _ _ _ _ next => parameterProjection next d theta
  | .collisionSelect _ _ _ _ _ next =>
      ((theta.1.1, (theta.1.2.2, (theta.1.2.1 : Velocity d))),
        parameterProjection next d theta.2)

theorem measurable_parameterProjection (selection : Selection tree) (d : ℕ) :
    Measurable (parameterProjection selection d) := by
  induction selection with
  | leaf _ _ => exact measurable_const
  | normalKeep _ _ _ next ih => exact ih
  | normalSelect _ _ _ next ih =>
      exact (measurable_fst.fst.prodMk
        (measurable_fst.snd.snd.prodMk measurable_const)).prodMk (ih.comp measurable_snd)
  | sameSideTwo _ _ _ _ next ih => exact ih
  | mixedTwo _ _ _ _ _ _ _ _ _ next ih => exact ih
  | collisionKeep _ _ _ _ _ next ih => exact ih
  | collisionSelect _ _ _ _ _ next ih =>
      exact (measurable_fst.fst.prodMk (measurable_fst.snd.snd.prodMk
        (measurable_subtype_coe.comp measurable_fst.snd.fst))).prodMk
        (ih.comp measurable_snd)

/-- The canonical incoming PARTNER selected by the SAME O orientation. -/
def oHeadParameterReader (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom) (swapped : Bool) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    ℝ × (Velocity d × Velocity d) :=
  let incoming := (canonicalFamily wf site).incomingPhasePair state.1
  (state.2 site, ((if swapped then incoming.1 else incoming.2).2, 0))

theorem measurable_oHeadParameterReader (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom) (swapped : Bool) (d : ℕ) :
    Measurable (oHeadParameterReader data wf site swapped d) := by
  have clock : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      state.2 site) := (measurable_pi_apply site).comp measurable_snd
  have incoming : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      (canonicalFamily wf site).incomingPhasePair state.1) :=
    (canonicalFamily wf site).measurable_incomingPhasePair.comp measurable_fst
  cases swapped with
  | false => exact clock.prodMk (incoming.snd.snd.prodMk measurable_const)
  | true => exact clock.prodMk (incoming.fst.snd.prodMk measurable_const)

/-- Geometry-side C partner and signed normal, defined on arbitrary raw states. -/
def cHeadParameterReader (source : MoleculeData) (wf : source.WellFormed)
    (site : source.incidence.Atom) (full : source.IsFull)
    (kind : source.incidence.atomKind site = .C)
    (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (geometry : CGeometry source site) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    ℝ × (Velocity d × Velocity d) :=
  let P := chosenPresentations source wf site full kind shape (canonicalFamily wf)
  match geometry with
  | .inl _ =>
      let outgoing := (P site).outgoingPhasePair state.1
      (state.2 site, (outgoing.2.2, -definition73ContactNormal epsilon (state.2 site, outgoing)))
  | .inr _ =>
      let incoming := (P site).incomingPhasePair state.1
      (state.2 site, (incoming.2.2, definition73ContactNormal epsilon (state.2 site, incoming)))

theorem measurable_cHeadParameterReader (source : MoleculeData) (wf : source.WellFormed)
    (site : source.incidence.Atom) (full : source.IsFull)
    (kind : source.incidence.atomKind site = .C)
    (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (geometry : CGeometry source site) (d : ℕ) (epsilon : ℝ) :
    Measurable (cHeadParameterReader source wf site full kind shape geometry d epsilon) := by
  let P := chosenPresentations source wf site full kind shape (canonicalFamily wf)
  have clock : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d source.incidence =>
      state.2 site) := (measurable_pi_apply site).comp measurable_snd
  cases geometry with
  | inl first =>
      have pair : Measurable (fun state :
          Definition73AllEdgeRealAssociatedVariables d source.incidence =>
          (P site).outgoingPhasePair state.1) :=
        (P site).measurable_outgoingPhasePair.comp measurable_fst
      exact clock.prodMk (pair.snd.snd.prodMk
        (((continuous_definition73ContactNormal epsilon).measurable.comp
          (clock.prodMk pair)).neg))
  | inr last =>
      have pair : Measurable (fun state :
          Definition73AllEdgeRealAssociatedVariables d source.incidence =>
          (P site).incomingPhasePair state.1) :=
        (P site).measurable_incomingPhasePair.comp measurable_fst
      exact clock.prodMk (pair.snd.snd.prodMk
        ((continuous_definition73ContactNormal epsilon).measurable.comp (clock.prodMk pair)))

/-- Every tail uses the actual current cut free reader, including kept C. -/
def parameterReader {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree)
    (choices : Choices selection) (orientations : Orientations selection)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) : Parameters selection d :=
  match selection with
  | .leaf _ _ => PUnit.unit
  | .normalKeep deletion _ _ next =>
      parameterReader next choices orientations
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon
        (freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d state)
  | .normalSelect deletion _ _ next =>
      (oHeadParameterReader _ deletion.sourceWellFormed deletion.site.atom orientations.1 d state,
        parameterReader next choices.2 orientations.2
          (generalCutOutput_free_isFull _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) full) d epsilon
          (freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d state))
  | .sameSideTwo deletion _ _ _ next =>
      parameterReader next choices orientations
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon
        (freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d state)
  | .mixedTwo deletion _ _ _ _ _ _ _ _ next =>
      parameterReader next choices orientations
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon
        (freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d state)
  | .collisionKeep path site _ _ _ next =>
      parameterReader next choices.2 orientations
        (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) d epsilon
        (freeReader _ path (Finset.univ.erase site) d state)
  | .collisionSelect path site kind shape _ next =>
      (cHeadParameterReader _ path site full kind shape choices.1 d epsilon state,
        parameterReader next choices.2 orientations
          (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) d epsilon
          (freeReader _ path (Finset.univ.erase site) d state))

theorem measurable_parameterReader (selection : Selection tree) (d : ℕ) :
    ∀ (choices : Choices selection) (orientations : Orientations selection)
      (full : data.IsFull) (epsilon : ℝ),
      Measurable (parameterReader selection choices orientations full d epsilon) := by
  induction selection with
  | leaf _ _ => intro choices orientations full epsilon; exact measurable_const
  | normalKeep deletion shape free next ih =>
      intro choices orientations full epsilon
      exact (ih choices orientations (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) epsilon).comp
        (measurable_freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d)
  | normalSelect deletion shape free next ih =>
      intro choices orientations full epsilon
      exact (measurable_oHeadParameterReader _ deletion.sourceWellFormed
        deletion.site.atom orientations.1 d).prodMk
        ((ih choices.2 orientations.2 (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) epsilon).comp
          (measurable_freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d))
  | sameSideTwo deletion shape sameSide free next ih =>
      intro choices orientations full epsilon
      exact (ih choices orientations (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) epsilon).comp
        (measurable_freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d)
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next ih =>
      intro choices orientations full epsilon
      exact (ih choices orientations (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) epsilon).comp
        (measurable_freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d)
  | collisionKeep path site kind shape free next ih =>
      intro choices orientations full epsilon
      exact (ih choices.2 orientations
        (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) epsilon).comp
        (measurable_freeReader _ path (Finset.univ.erase site) d)
  | collisionSelect path site kind shape free next ih =>
      intro choices orientations full epsilon
      exact (measurable_cHeadParameterReader _ path site full kind shape choices.1 d epsilon).prodMk
        ((ih choices.2 orientations
          (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) epsilon).comp
          (measurable_freeReader _ path (Finset.univ.erase site) d))

/-- Measurability only: no unweighted or fixed-angle full-mass assertion. -/
theorem measurableSet_parameterGraph (selection : Selection tree)
    (choices : Choices selection) (orientations : Orientations selection)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ) :
    MeasurableSet {point : Angles selection d ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence |
      parameterReader selection choices orientations full d epsilon point.2 =
        parameterProjection selection d point.1} :=
  measurableSet_eq_fun
    ((measurable_parameterReader selection d choices orientations full epsilon).comp measurable_snd)
    ((measurable_parameterProjection selection d).comp measurable_fst)

section SelectedO

variable {source target : MoleculeData} (deletion : ODeletion source target)
  (shape : (generalCutOutputData source deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree Finset.univ Finset.univ)
  (free : CutTree
    (generalCutOutputData source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true)
    (generalCutOutputData_wellFormed source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true))
  (next : Selection free)

/-- SAME O witness reads the supplied head partner, with zero normal. -/
theorem oHeadParameterReader_restore
    (choices : Choices (.normalSelect deletion shape free next))
    (orientations : Orientations (.normalSelect deletion shape free next))
    (witness : IncomingWitness (.normalSelect deletion shape free next) choices orientations)
    (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true).incidence)
    (theta : AngularVariables d) :
    oHeadParameterReader source deletion.sourceWellFormed deletion.site.atom orientations.1 d
      (restore deletion choices.1 epsilon state theta) = (theta.1, (theta.2.2, 0)) := by
  let phase : PhasePoint d :=
    ((state.1 choices.1).1 + theta.1 • ((state.1 choices.1).2 - theta.2.2) -
      epsilon • (theta.2.1 : Velocity d), theta.2.2)
  have incoming := witness.1 d epsilon state theta
  change (canonicalFamily deletion.sourceWellFormed deletion.site.atom).incomingPhasePair
      (restore deletion choices.1 epsilon state theta).1 =
      (if orientations.1 then (phase, state.1 choices.1) else (state.1 choices.1, phase)) at incoming
  apply Prod.ext
  · simp only [oHeadParameterReader, restore, Function.update_self]
  · apply Prod.ext
    · change (if orientations.1 then
          ((canonicalFamily deletion.sourceWellFormed deletion.site.atom).incomingPhasePair
            (restore deletion choices.1 epsilon state theta).1).1 else
          ((canonicalFamily deletion.sourceWellFormed deletion.site.atom).incomingPhasePair
            (restore deletion choices.1 epsilon state theta).1).2).2 = theta.2.2
      rw [incoming]
      cases orientations.1 <;> simp [phase]
    · rfl

/-- Only the selected O head is simplified; the complete actual tail remains. -/
theorem parameterReader_normalSelect_restore
    (choices : Choices (.normalSelect deletion shape free next))
    (orientations : Orientations (.normalSelect deletion shape free next))
    (witness : IncomingWitness (.normalSelect deletion shape free next) choices orientations)
    (full : source.IsFull) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true).incidence)
    (theta : AngularVariables d) :
    parameterReader (.normalSelect deletion shape free next) choices orientations full d epsilon
      (restore deletion choices.1 epsilon state theta) =
      ((theta.1, (theta.2.2, 0)), parameterReader next choices.2 orientations.2
        (generalCutOutput_free_isFull source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon
        (freeReader source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d
          (restore deletion choices.1 epsilon state theta))) := by
  change (oHeadParameterReader source deletion.sourceWellFormed deletion.site.atom orientations.1 d
    (restore deletion choices.1 epsilon state theta), _) = _
  rw [oHeadParameterReader_restore deletion shape free next choices orientations witness d epsilon
    state theta]

end SelectedO

section SelectedC

variable (source : MoleculeData) (path : source.WellFormed) (site : source.incidence.Atom)
  (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
  (shape : (generalCutOutputData source path (Finset.univ.erase site) false).incidence.PieceIsThree
    Finset.univ Finset.univ)

/-- Signed geometry-side contact readback returns the SAME supplied C normal. -/
theorem cHeadParameterReader_restore (geometry : CGeometry source site) (d : ℕ)
    {epsilon : ℝ} (he : epsilon ≠ 0)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source path (Finset.univ.erase site) true).incidence)
    (theta : AngularVariables d) :
    cHeadParameterReader source path site full kind shape geometry d epsilon
      (ActualNormalCStepAngular.restore source path site full kind shape geometry epsilon state theta) =
        (theta.1, (theta.2.2, (theta.2.1 : Velocity d))) := by
  have read := ActualCSelectedParameterReadback.restore_parameter_readback
    source path site full kind shape geometry he state theta
  cases geometry with
  | inl first =>
      dsimp only at read
      change (_, (_, -definition73ContactNormal epsilon (_, _))) = _
      rw [read.1, read.2.1, read.2.2.1, neg_neg]
  | inr last =>
      dsimp only at read
      change (_, (_, definition73ContactNormal epsilon (_, _))) = _
      rw [read.1, read.2.1, read.2.2.1]

/-- Only the selected C head is simplified, with no pointwise tail cancellation. -/
theorem parameterReader_collisionSelect_restore
    (free : CutTree (generalCutOutputData source path (Finset.univ.erase site) true)
      (generalCutOutputData_wellFormed source path (Finset.univ.erase site) true))
    (next : Selection free)
    (choices : Choices (.collisionSelect path site kind shape free next))
    (orientations : Orientations (.collisionSelect path site kind shape free next))
    (d : ℕ) {epsilon : ℝ} (he : epsilon ≠ 0)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source path (Finset.univ.erase site) true).incidence)
    (theta : AngularVariables d) :
    parameterReader (.collisionSelect path site kind shape free next) choices orientations full d epsilon
      (ActualNormalCStepAngular.restore source path site full kind shape choices.1 epsilon state theta) =
      ((theta.1, (theta.2.2, (theta.2.1 : Velocity d))),
        parameterReader next choices.2 orientations
          (generalCutOutput_free_isFull source path (Finset.univ.erase site) full) d epsilon
          (freeReader source path (Finset.univ.erase site) d
            (ActualNormalCStepAngular.restore source path site full kind shape choices.1 epsilon state theta))) := by
  change (cHeadParameterReader source path site full kind shape choices.1 d epsilon
    (ActualNormalCStepAngular.restore source path site full kind shape choices.1 epsilon state theta), _) = _
  rw [cHeadParameterReader_restore source path site full kind shape choices.1 d he state theta]

end SelectedC

end

end Boltzmann.Molecule.ActualMixedParameterReader
