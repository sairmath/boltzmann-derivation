module

public import Boltzmann.Estimates.Section92ActualCoveredWordGaussianAmplitudeB
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# The parameter readback graph on the extended co-spine

The `{33B}`-carrying analog of the selected-parameter machinery of
`MixedFixedRootCompositionReorderStatement` and the word readback graph of
`MixedFixedRootCompositionReorderWordStatement`/`...Algebra`. `ParametersB`,
`parameterProjectionB` and `parameterReaderB` mirror their Stage-A
counterparts on `CoSpineB`; a `thirtyThreeB` node adds no selected
parameter, exactly as the angular spine skips it (its leaves integrate
through the Case-3 kernel, not through the angular selection). The source
parameter graph `wordReadbackGraphB` keeps original regular contact and
the literal parameter readback through the actual deletion transport, and
is measurable. No `NoThirtyThreeB` is assumed; no integral identity or
rate is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualWordReadbackB

open Classical MeasureTheory Boltzmann.Molecule
open HardSphere.Proposition97Qualified
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB
open ActualProfileCutTree ActualNativeKeptFreeReadback ActualGeneralFreeFullness
open ActualMixedParameterReader ActualNormalThreeAngularChart
open scoped ENNReal BigOperators

noncomputable section

/-- One (clock, partner velocity, normal vector) slot per selected leaf, in
the nested extended co-spine order; a `{33B}` node adds no slot. -/
@[reducible] def ParametersB {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree) (d : ℕ) : Type :=
  match spine with
  | .leaf _ _ => PUnit
  | .kept _ _ _ next => ParametersB next d
  | .thirtyThreeB _ _ _ next => ParametersB next d
  | .normalSelect _ _ _ next => (ℝ × (Velocity d × Velocity d)) × ParametersB next d
  | .collisionSelect _ _ _ _ _ next => (ℝ × (Velocity d × Velocity d)) × ParametersB next d

@[reducible] private def parameterSpaceB {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree) (d : ℕ) :
    MeasurableSpace (ParametersB spine d) :=
  match spine with
  | .leaf _ _ => inferInstanceAs (MeasurableSpace PUnit)
  | .kept _ _ _ next => parameterSpaceB next d
  | .thirtyThreeB _ _ _ next => parameterSpaceB next d
  | .normalSelect _ _ _ next =>
      MeasurableSpace.prod (inferInstanceAs (MeasurableSpace (ℝ × (Velocity d × Velocity d))))
        (parameterSpaceB next d)
  | .collisionSelect _ _ _ _ _ next =>
      MeasurableSpace.prod (inferInstanceAs (MeasurableSpace (ℝ × (Velocity d × Velocity d))))
        (parameterSpaceB next d)

@[reducible] instance measurableSpaceParametersB {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree) (d : ℕ) :
    MeasurableSpace (ParametersB spine d) := parameterSpaceB spine d

private theorem measurableEq_prependB {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (next : CoSpineB tree) (d : ℕ)
    (tailEq : MeasurableEq (ParametersB next d)) :
    MeasurableEq ((ℝ × (Velocity d × Velocity d)) × ParametersB next d) := by
  letI := tailEq
  constructor
  have head := measurableSet_eq_fun
    (measurable_fst.fst : Measurable (fun point :
      ((ℝ × (Velocity d × Velocity d)) × ParametersB next d) ×
        ((ℝ × (Velocity d × Velocity d)) × ParametersB next d) => point.1.1))
    measurable_snd.fst
  have tail := measurableSet_eq_fun
    (measurable_fst.snd : Measurable (fun point :
      ((ℝ × (Velocity d × Velocity d)) × ParametersB next d) ×
        ((ℝ × (Velocity d × Velocity d)) × ParametersB next d) => point.1.2))
    measurable_snd.snd
  simpa only [Set.diagonal, Prod.ext_iff, Set.ofPred_and] using head.inter tail

/-- Equality of complete extended parameter tuples is a measurable event. -/
instance measurableEqParametersB {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree) (d : ℕ) :
    MeasurableEq (ParametersB spine d) := by
  induction spine with
  | leaf _ _ => change MeasurableEq PUnit; infer_instance
  | kept _ _ _ next ih => exact ih
  | thirtyThreeB _ _ _ next ih => exact ih
  | normalSelect _ _ _ next ih => exact measurableEq_prependB next d ih
  | collisionSelect _ _ _ _ _ next ih => exact measurableEq_prependB next d ih

/-- The selected parameters of an extended angle tuple: clock, partner
velocity and, for a selected C leaf, its normal vector (zero for a
selected O leaf); a `{33B}` node contributes nothing. -/
def parameterProjectionB {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree) (d : ℕ)
    (theta : AnglesB spine d) : ParametersB spine d :=
  match spine with
  | .leaf _ _ => PUnit.unit
  | .kept _ _ _ next => parameterProjectionB next d theta
  | .thirtyThreeB _ _ _ next => parameterProjectionB next d theta
  | .normalSelect _ _ _ next =>
      ((theta.1.1, (theta.1.2.2, 0)), parameterProjectionB next d theta.2)
  | .collisionSelect _ _ _ _ _ next =>
      ((theta.1.1, (theta.1.2.2, (theta.1.2.1 : Velocity d))),
        parameterProjectionB next d theta.2)

theorem measurable_parameterProjectionB {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree) (d : ℕ) :
    Measurable (parameterProjectionB spine d) := by
  induction spine with
  | leaf _ _ => exact measurable_const
  | kept _ _ _ next ih => exact ih
  | thirtyThreeB _ _ _ next ih => exact ih
  | normalSelect _ _ _ next ih =>
      exact (measurable_fst.fst.prodMk
        (measurable_fst.snd.snd.prodMk measurable_const)).prodMk (ih.comp measurable_snd)
  | collisionSelect _ _ _ _ _ next ih =>
      exact (measurable_fst.fst.prodMk (measurable_fst.snd.snd.prodMk
        (measurable_subtype_coe.comp measurable_fst.snd.fst))).prodMk
        (ih.comp measurable_snd)

/-- The same parameters read on a complete original state: each selected
head uses the existing literal O or C head reader, and every tail reads
the actual free-output state of its cut — kept, `{33B}`, or selected. -/
def parameterReaderB {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree)
    (choices : ChoicesB spine) (orientations : OrientationsB spine)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    ParametersB spine d :=
  match spine with
  | .leaf _ _ => PUnit.unit
  | .kept selection _ _ next =>
      parameterReaderB next choices orientations
        (generalCutOutput_free_isFull _ wf selection full) d epsilon
        (freeReader _ wf selection d state)
  | .thirtyThreeB selection _ _ next =>
      parameterReaderB next choices orientations
        (generalCutOutput_free_isFull _ wf selection full) d epsilon
        (freeReader _ wf selection d state)
  | .normalSelect deletion _ _ next =>
      (ActualMixedParameterReader.oHeadParameterReader _ deletion.sourceWellFormed
          deletion.site.atom orientations.1 d state,
        parameterReaderB next choices.2 orientations.2
          (generalCutOutput_free_isFull _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) full) d epsilon
          (freeReader _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d state))
  | .collisionSelect path site kind shape _ next =>
      (ActualMixedParameterReader.cHeadParameterReader _ path site full kind shape choices.1
          d epsilon state,
        parameterReaderB next choices.2 orientations
          (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) d epsilon
          (freeReader _ path (Finset.univ.erase site) d state))

theorem measurable_parameterReaderB {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree) (d : ℕ) :
    ∀ (choices : ChoicesB spine) (orientations : OrientationsB spine)
      (full : data.IsFull) (epsilon : ℝ),
      Measurable (parameterReaderB spine choices orientations full d epsilon) := by
  induction spine with
  | leaf _ _ => intro choices orientations full epsilon; exact measurable_const
  | @kept data wf selection step free next ih =>
      intro choices orientations full epsilon
      exact (ih choices orientations (generalCutOutput_free_isFull _ wf selection full)
        epsilon).comp (measurable_freeReader _ wf selection d)
  | @thirtyThreeB data wf selection leaf free next ih =>
      intro choices orientations full epsilon
      exact (ih choices orientations (generalCutOutput_free_isFull _ wf selection full)
        epsilon).comp (measurable_freeReader _ wf selection d)
  | normalSelect deletion shape free next ih =>
      intro choices orientations full epsilon
      exact (ActualMixedParameterReader.measurable_oHeadParameterReader _
        deletion.sourceWellFormed deletion.site.atom orientations.1 d).prodMk
        ((ih choices.2 orientations.2 (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) epsilon).comp
          (measurable_freeReader _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) d))
  | collisionSelect path site kind shape free next ih =>
      intro choices orientations full epsilon
      exact (ActualMixedParameterReader.measurable_cHeadParameterReader _
        path site full kind shape choices.1 d epsilon).prodMk
        ((ih choices.2 orientations (generalCutOutput_free_isFull _ path
          (Finset.univ.erase site) full) epsilon).comp
          (measurable_freeReader _ path (Finset.univ.erase site) d))

/-! ## The source parameter graph of a word leaf on the extended co-spine -/

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- Original regular contact of every SOURCE atom and the literal parameter
readback through the actual deletion transport, on the extended co-spine. -/
def wordReadbackGraphB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (sourcePresentations :
      source.molecule.data.incidence.Definition73AtomBranchPresentationFamily) :
    Set (ParametersB (outputCoSpineBCore output leaf select noTwo).2 d ×
      Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  {point | (∀ atom : source.molecule.data.incidence.Atom, point.2 ∈
      (sourcePresentations atom).definition73RegularContactStateSet epsilon) ∧
    point.1 = parameterReaderB (outputCoSpineBCore output leaf select noTwo).2 choices orientations
      (targetFullCore output leaf) d epsilon ((output.word.trace leaf.1).stateTransport point.2)}

/-- The source parameter graph of a word leaf is measurable on the extended
co-spine. -/
theorem measurableSet_wordReadbackGraphB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (sourcePresentations :
      source.molecule.data.incidence.Definition73AtomBranchPresentationFamily) :
    MeasurableSet (wordReadbackGraphB output leaf select noTwo choices orientations
      sourcePresentations) := by
  have regular : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
        ∀ atom : source.molecule.data.incidence.Atom, state ∈
          (sourcePresentations atom).definition73RegularContactStateSet epsilon} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom =>
      (sourcePresentations atom).measurableSet_definition73RegularContactStateSet epsilon
  exact (regular.preimage measurable_snd).inter
    (measurableSet_eq_fun measurable_fst
      ((measurable_parameterReaderB (outputCoSpineBCore output leaf select noTwo).2 d choices
        orientations (targetFullCore output leaf) epsilon).comp
        ((ODeletionPrefix.measurable_stateTransport (output.word.trace leaf.1)).comp
          measurable_snd)))

end

end Boltzmann.Estimates.Section92ActualWordReadbackB
