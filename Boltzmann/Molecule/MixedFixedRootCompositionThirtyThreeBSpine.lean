module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBSerialLaw
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBNonserialKernel
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBReadback

/-!
# The co-spine with `{33B}` leaves, in kernel form

Locked arXiv:2408.07818v3, Definitions 8.3, 8.11 and 8.12, Propositions 8.14
and 8.18 (printed pp. 68–74), and Proposition 9.3(2) with all its cases
(pp. 78–82).

A `{33B}` leaf of a co-spine is a two-atom C–C fixed output with one fixed
TOP end (at the higher atom) and one fixed BOTTOM end (at the lower atom).
`TwoSidedLeaf` records its geometry: one of the three serial cases
(`Geometry`) or the printed Case 3 (`NonserialGeometry`). Each carries an
explicit s-finite kernel from the ordered boundary pair to the leaf state
(`TwoSidedLeaf.kernel`), and the `{33B}` node is integrated, exactly as a
kept leaf, by the step kernel `TwoSidedLeaf.stepKernel`: that kernel at the
Definition 8.12 copied boundary of the CURRENT free state, with the complete
parent state recovered (`twoSidedStepKernel`).

`CoSpineB` is the Stage A co-spine with one more node kind, `thirtyThreeB`;
`CoSpine.toB` embeds the Stage A co-spines, preserving the choices, the
orientations, the incoming witnesses, the angles with their measure, and the
co-spine integral (`coSpineIntegralB_toB`, `lintegral_coSpineIntegralB_toB`).

## The Case 3 restriction

The Case 3 leaf law holds only for tests supported in the (9.23) separated
set (`NonserialGeometry.Separated`) and for `ε ≤ nonserialThreshold d`
(fixed from `d` alone, before everything else). A Case 3 node therefore
integrates the leaf kernel RESTRICTED to the separated set
(`TwoSidedLeaf.kernel`), and its one-step law carries, on the parent side,
the indicator of the separated set read on the parent's own fixed output
(`TwoSidedLeaf.separationFactor` at `leafReader`). Along a co-spine these
indicators multiply into `restrictionB`, each read through the actual
free-output readers of the outer cuts; it is identically one when there is
no Case 3 leaf (`restrictionB_of_serialOnly`). The epsilon threshold is the
per-leaf condition `SmallB` (only at Case 3 leaves).

The restriction is discharged by (9.23) on the leaf cell: on the regular
states where the Case 3 atoms are separated in the sense of (9.23), every
factor equals one. Intended producer of that hypothesis (not available in
this file): GAIN's export "no weak degeneracy on the lower carrier" for the
`{33B}` leaves of the word (printed p. 169: the `{33B}` pieces lie in `M_D`,
which has no weakly degenerate atom or atom pair) → HUB's
`Section92ThirtyThreeBAnalysisDispatch.lower_thirtyThreeB_all_incident_gaps`
→ (9.23) on the leaf cell.

## Nonclaims

This file contains definitions and the definitional embedding of Stage A
co-spines only; the composition law is proved in a separate file. No
estimate and no signed statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualNormalThreeAngularChart GeneralCutRawStateRecovery
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

/-! ## The `{33B}` leaf -/

/-- The geometry of a `{33B}` leaf: a serial case of Proposition 9.3(2), or
its printed Case 3. Only geometry is recorded. -/
inductive TwoSidedLeaf (L : MoleculeData) (lwf : L.WellFormed) : Type
  /-- Cases 1, 2 and reflected 2. -/
  | serial (g : Geometry L lwf)
  /-- Printed Case 3. -/
  | nonserial (g : NonserialGeometry L lwf)

namespace TwoSidedLeaf

variable {L : MoleculeData} {lwf : L.WellFormed}

/-- The fixed top end (at the higher atom). -/
def topEdge : TwoSidedLeaf L lwf → L.incidence.Edge
  | .serial g => g.topEdge
  | .nonserial g => g.topEdge

/-- The fixed bottom end (at the lower atom). -/
def bottomEdge : TwoSidedLeaf L lwf → L.incidence.BottomEnd
  | .serial g => g.bottomEdge
  | .nonserial g => g.bottomEdge

theorem topEdge_fixed (leaf : TwoSidedLeaf L lwf) : leaf.topEdge ∈ L.incidence.fixedEndEdges := by
  cases leaf with
  | serial g => exact g.topEdge_fixed
  | nonserial g => exact g.topEdge_fixed

theorem bottomEdge_fixed (leaf : TwoSidedLeaf L lwf) :
    leaf.bottomEdge.1 ∈ L.incidence.fixedEndEdges := by
  cases leaf with
  | serial g => exact g.bottomEdge_fixed
  | nonserial g => exact g.bottomEdge_fixed

/-- The leaf's fixed ends are exactly its fixed top and fixed bottom. -/
theorem fixed_cases (leaf : TwoSidedLeaf L lwf) (edge : L.incidence.Edge)
    (fixed : edge ∈ L.incidence.fixedEndEdges) :
    edge = leaf.topEdge ∨ edge = leaf.bottomEdge.1 := by
  cases leaf with
  | serial g => exact g.fixed_cases edge fixed
  | nonserial g => exact g.fixed_cases edge fixed

/-- The explicit leaf kernel from the ordered boundary pair; in Case 3,
restricted to the (9.23) separated set. -/
def kernel : TwoSidedLeaf L lwf → (d : ℕ) → ℝ →
    Kernel (PhasePoint d × PhasePoint d) (Definition73AllEdgeRealAssociatedVariables d L.incidence)
  | .serial g, d, epsilon => g.leafKernel d epsilon
  | .nonserial g, d, epsilon => (g.kernel d epsilon).restrict (g.measurableSet_separated d epsilon)

/-- The (9.23) restriction of the leaf: one for a serial leaf, the indicator
of the separated set in Case 3. -/
def separationFactor : TwoSidedLeaf L lwf → (d : ℕ) → ℝ →
    Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞
  | .serial _, _, _ => fun _ => 1
  | .nonserial g, d, epsilon => (g.Separated d epsilon).indicator 1

theorem measurable_separationFactor (leaf : TwoSidedLeaf L lwf) (d : ℕ) (epsilon : ℝ) :
    Measurable (leaf.separationFactor d epsilon) := by
  cases leaf with
  | serial g => exact measurable_const
  | nonserial g => exact measurable_one.indicator (g.measurableSet_separated d epsilon)

/-- The per-leaf epsilon threshold: none for a serial leaf. -/
def Small : TwoSidedLeaf L lwf → (d : ℕ) → ℝ → Prop
  | .serial _, _, _ => True
  | .nonserial _, d, epsilon => epsilon ≤ nonserialThreshold d

instance isSFiniteKernel_kernel (leaf : TwoSidedLeaf L lwf) (d : ℕ) (epsilon : ℝ) :
    IsSFiniteKernel (leaf.kernel d epsilon) := by
  cases leaf with
  | serial g => change IsSFiniteKernel (g.leafKernel d epsilon); infer_instance
  | nonserial g =>
      change IsSFiniteKernel ((g.kernel d epsilon).restrict (g.measurableSet_separated d epsilon))
      infer_instance

end TwoSidedLeaf

section Node

variable {data : MoleculeData} {wf : data.WellFormed} {selection : Finset data.incidence.Atom}

/-- **The `{33B}` step kernel**: the leaf kernel at the copied boundary of the
current free state, with the complete parent state recovered. -/
def TwoSidedLeaf.stepKernel
    (leaf : TwoSidedLeaf (Out data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false))
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ) :
    Kernel (Definition73AllEdgeRealAssociatedVariables d (Out data wf selection true).incidence)
      (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  twoSidedStepKernel full leaf.topEdge_fixed leaf.bottomEdge_fixed (leaf.kernel d epsilon)

instance TwoSidedLeaf.isSFiniteKernel_stepKernel
    (leaf : TwoSidedLeaf (Out data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false))
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ) :
    IsSFiniteKernel (leaf.stepKernel full d epsilon) := by
  unfold TwoSidedLeaf.stepKernel
  infer_instance

end Node

/-! ## The co-spine with `{33B}` leaves -/

/-- The Stage A co-spine with one more node kind: a `{33B}` leaf integrated by
its step kernel. Only geometry is recorded. -/
inductive CoSpineB : {data : MoleculeData} → {wf : data.WellFormed} →
    CutTree data wf → Type
  | leaf (data : MoleculeData) (wf : data.WellFormed) : CoSpineB (.leaf data wf)
  | kept {data : MoleculeData} {wf : data.WellFormed}
      (selection : Finset data.incidence.Atom) (step : KeptStep data wf selection)
      (free : CutTree (Out data wf selection true)
        (generalCutOutputData_wellFormed data wf selection true))
      (next : CoSpineB free) :
      CoSpineB (CutTree.cut (data := data) (wellFormed := wf) selection free
        (.leaf _ (generalCutOutputData_wellFormed data wf selection false)))
  | thirtyThreeB {data : MoleculeData} {wf : data.WellFormed}
      (selection : Finset data.incidence.Atom)
      (leaf : TwoSidedLeaf (Out data wf selection false)
        (generalCutOutputData_wellFormed data wf selection false))
      (free : CutTree (Out data wf selection true)
        (generalCutOutputData_wellFormed data wf selection true))
      (next : CoSpineB free) :
      CoSpineB (CutTree.cut (data := data) (wellFormed := wf) selection free
        (.leaf _ (generalCutOutputData_wellFormed data wf selection false)))
  | normalSelect {source target : MoleculeData} (deletion : ODeletion source target)
      (shape : (Out source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom)
        false).incidence.PieceIsThree Finset.univ Finset.univ)
      (free : CutTree
        (Out source deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true)
        (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true))
      (next : CoSpineB free) :
      CoSpineB (CutTree.cut (data := source) (wellFormed := deletion.sourceWellFormed)
        (Finset.univ.erase deletion.site.atom) free
        (.leaf _ (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) false)))
  | collisionSelect {source : MoleculeData} (wf : source.WellFormed)
      (site : source.incidence.Atom) (kind : source.incidence.atomKind site = .C)
      (shape : (Out source wf (Finset.univ.erase site) false).incidence.PieceIsThree
        Finset.univ Finset.univ)
      (free : CutTree (Out source wf (Finset.univ.erase site) true)
        (generalCutOutputData_wellFormed source wf (Finset.univ.erase site) true))
      (next : CoSpineB free) :
      CoSpineB (CutTree.cut (data := source) (wellFormed := wf) (Finset.univ.erase site) free
        (.leaf _ (generalCutOutputData_wellFormed source wf (Finset.univ.erase site) false)))

/-- Selected O nodes record one old free edge; selected C nodes record their
geometry. Kept and `{33B}` nodes add no choice. -/
def ChoicesB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) : Type :=
  match spine with
  | .leaf _ _ => PUnit
  | .kept _ _ _ next => ChoicesB next
  | .thirtyThreeB _ _ _ next => ChoicesB next
  | .normalSelect deletion _ _ next =>
      (Out _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true).incidence.Edge ×
        ChoicesB next
  | @CoSpineB.collisionSelect source _ site _ _ _ next =>
      ActualMixedNormalAngularPrefix.CGeometry source site × ChoicesB next

/-- O incoming orientations of the selected O nodes. -/
def OrientationsB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) : Type :=
  match spine with
  | .leaf _ _ => PUnit
  | .kept _ _ _ next => OrientationsB next
  | .thirtyThreeB _ _ _ next => OrientationsB next
  | .normalSelect _ _ _ next => Bool × OrientationsB next
  | .collisionSelect _ _ _ _ _ next => OrientationsB next

/-- Literal incoming-pair readback at the selected O nodes (geometry only). -/
def IncomingWitnessB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) (choices : ChoicesB spine) (orientations : OrientationsB spine) :
    Prop :=
  match spine with
  | .leaf _ _ => True
  | .kept _ _ _ next => IncomingWitnessB next choices orientations
  | .thirtyThreeB _ _ _ next => IncomingWitnessB next choices orientations
  | .normalSelect deletion _ _ next =>
      (∀ (d : ℕ) (epsilon : ℝ)
        (state : Definition73AllEdgeRealAssociatedVariables d
          (Out _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true).incidence)
        (theta : AngularVariables d),
        let phase : PhasePoint d :=
          ((state.1 choices.1).1 + theta.1 • ((state.1 choices.1).2 - theta.2.2) -
            epsilon • (theta.2.1 : Velocity d), theta.2.2)
        (canonicalFamily deletion.sourceWellFormed deletion.site.atom).incomingPhasePair
          (restore deletion choices.1 epsilon state theta).1 =
          if orientations.1 then (phase, state.1 choices.1) else (state.1 choices.1, phase)) ∧
        IncomingWitnessB next choices.2 orientations.2
  | .collisionSelect _ _ _ _ _ next => IncomingWitnessB next choices.2 orientations

/-- Independent angular variables of the selected nodes. -/
@[reducible] def AnglesB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) (d : ℕ) : Type :=
  match spine with
  | .leaf _ _ => PUnit
  | .kept _ _ _ next => AnglesB next d
  | .thirtyThreeB _ _ _ next => AnglesB next d
  | .normalSelect _ _ _ next => AngularVariables d × AnglesB next d
  | .collisionSelect _ _ _ _ _ next => AngularVariables d × AnglesB next d

@[reducible] def angleSpaceB {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree) (d : ℕ) :
    MeasurableSpace (AnglesB spine d) :=
  match spine with
  | .leaf _ _ => inferInstanceAs (MeasurableSpace PUnit)
  | .kept _ _ _ next => angleSpaceB next d
  | .thirtyThreeB _ _ _ next => angleSpaceB next d
  | .normalSelect _ _ _ next =>
      MeasurableSpace.prod (inferInstanceAs (MeasurableSpace (AngularVariables d)))
        (angleSpaceB next d)
  | .collisionSelect _ _ _ _ _ next =>
      MeasurableSpace.prod (inferInstanceAs (MeasurableSpace (AngularVariables d)))
        (angleSpaceB next d)

@[reducible] instance measurableSpaceAnglesB {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree) (d : ℕ) :
    MeasurableSpace (AnglesB spine d) := angleSpaceB spine d

/-- Only selected nodes contribute an independent angular measure. -/
def selectedAngleMeasureB {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree) (d : ℕ) : Measure (AnglesB spine d) :=
  match spine with
  | .leaf _ _ => Measure.dirac PUnit.unit
  | .kept _ _ _ next => selectedAngleMeasureB next d
  | .thirtyThreeB _ _ _ next => selectedAngleMeasureB next d
  | .normalSelect _ _ _ next => (angularMeasure d).prod (selectedAngleMeasureB next d)
  | .collisionSelect _ _ _ _ _ next => (angularMeasure d).prod (selectedAngleMeasureB next d)

instance sFinite_selectedAngleMeasureB {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree) (d : ℕ) :
    SFinite (selectedAngleMeasureB spine d) := by
  induction spine with
  | leaf _ _ => change SFinite (Measure.dirac PUnit.unit); infer_instance
  | kept _ _ _ next ih => exact ih
  | thirtyThreeB _ _ _ next ih => exact ih
  | normalSelect deletion shape free next ih =>
      letI := ih
      change SFinite ((angularMeasure d).prod (selectedAngleMeasureB next d))
      infer_instance
  | collisionSelect path site kind shape free next ih =>
      letI := ih
      change SFinite ((angularMeasure d).prod (selectedAngleMeasureB next d))
      infer_instance

/-- **The extended co-spine integral**: as in Stage A, and every `{33B}` leaf
integrated by its step kernel at the CURRENT free state, with the leaf's own
epsilon factor (exactly as a kept leaf). -/
def coSpineIntegralB {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree)
    (choices : ChoicesB spine) (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (theta : AnglesB spine d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) : ℝ≥0∞ :=
  match spine with
  | .leaf data wf =>
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ state, Q state ∂actualSource data wf d epsilon
  | .kept selection step _free next =>
      coSpineIntegralB next choices (generalCutOutput_free_isFull _ wf selection full)
        d epsilon theta
        (fun state => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (Out _ wf selection false).incidence epsilon) *
          ∫⁻ output, Q output ∂step.kernel full d epsilon state)
  | .thirtyThreeB selection leaf _free next =>
      coSpineIntegralB next choices (generalCutOutput_free_isFull _ wf selection full)
        d epsilon theta
        (fun state => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (Out _ wf selection false).incidence epsilon) *
          ∫⁻ output, Q output ∂leaf.stepKernel full d epsilon state)
  | .normalSelect deletion _shape _free next =>
      coSpineIntegralB next choices.2
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta.2
        (fun state => flux deletion choices.1 state theta.1 *
          Q (restore deletion choices.1 epsilon state theta.1))
  | .collisionSelect path site kind shape _free next =>
      coSpineIntegralB next choices.2
        (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full) d epsilon theta.2
        (fun state => ActualNormalCStepAngular.flux _ path site full kind shape choices.1
            state theta.1 *
          Q (ActualNormalCStepAngular.restore _ path site full kind shape choices.1
            epsilon state theta.1))

/-- **The per-leaf epsilon threshold along a co-spine**: `ε ≤ nonserialThreshold d`
at every Case 3 `{33B}` leaf; no condition at any other node. -/
def SmallB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) (d : ℕ) (epsilon : ℝ) : Prop :=
  match spine with
  | .leaf _ _ => True
  | .kept _ _ _ next => SmallB next d epsilon
  | .thirtyThreeB _ leaf _ next => leaf.Small d epsilon ∧ SmallB next d epsilon
  | .normalSelect _ _ _ next => SmallB next d epsilon
  | .collisionSelect _ _ _ _ _ next => SmallB next d epsilon

/-- **The (9.23) restriction factor of a co-spine**, on the original states:
the product, over the Case 3 `{33B}` leaves, of the indicator of the leaf's
separated set, each read through the actual free-output readers of the outer
cuts and the leaf's own fixed-output reader. One without Case 3 leaves. -/
def restrictionB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) (d : ℕ) (epsilon : ℝ) :
    Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ :=
  match spine with
  | .leaf _ _ => fun _ => 1
  | .kept selection _ _ next => fun state =>
      restrictionB next d epsilon (ActualNativeKeptFreeReadback.freeReader _ wf selection d state)
  | .thirtyThreeB selection leaf _ next => fun state =>
      leaf.separationFactor d epsilon (leafReader _ wf selection d state) *
        restrictionB next d epsilon
          (ActualNativeKeptFreeReadback.freeReader _ wf selection d state)
  | .normalSelect deletion _ _ next => fun state =>
      restrictionB next d epsilon (ActualNativeKeptFreeReadback.freeReader _
        deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d state)
  | .collisionSelect path site _ _ _ next => fun state =>
      restrictionB next d epsilon (ActualNativeKeptFreeReadback.freeReader _ path
        (Finset.univ.erase site) d state)

theorem measurable_restrictionB {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree) (d : ℕ) (epsilon : ℝ) :
    Measurable (restrictionB spine d epsilon) := by
  induction spine with
  | leaf _ _ => exact measurable_const
  | @kept data wf selection step free next ih =>
      exact ih.comp (ActualNativeKeptFreeReadback.measurable_freeReader _ wf selection d)
  | @thirtyThreeB data wf selection leaf free next ih =>
      exact ((leaf.measurable_separationFactor d epsilon).comp
        (measurable_leafReader _ wf selection d)).mul
        (ih.comp (ActualNativeKeptFreeReadback.measurable_freeReader _ wf selection d))
  | @normalSelect source target deletion shape free next ih =>
      exact ih.comp (ActualNativeKeptFreeReadback.measurable_freeReader _
        deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d)
  | @collisionSelect source path site kind shape free next ih =>
      exact ih.comp (ActualNativeKeptFreeReadback.measurable_freeReader _ path
        (Finset.univ.erase site) d)

/-- A co-spine without Case 3 leaves. -/
def SerialOnly {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) : Prop :=
  match spine with
  | .leaf _ _ => True
  | .kept _ _ _ next => SerialOnly next
  | .thirtyThreeB _ leaf _ next =>
      (match leaf with
        | .serial _ => True
        | .nonserial _ => False) ∧ SerialOnly next
  | .normalSelect _ _ _ next => SerialOnly next
  | .collisionSelect _ _ _ _ _ next => SerialOnly next

/-- Without Case 3 leaves the restriction factor is identically one. -/
theorem restrictionB_of_serialOnly {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree) (serialOnly : SerialOnly spine)
    (d : ℕ) (epsilon : ℝ) :
    ∀ state, restrictionB spine d epsilon state = 1 := by
  induction spine with
  | leaf _ _ => intro state; rfl
  | @kept data wf selection step free next ih =>
      intro state
      exact ih serialOnly _
  | @thirtyThreeB data wf selection leaf free next ih =>
      intro state
      obtain ⟨isSerial, rest⟩ := serialOnly
      cases leaf with
      | serial g =>
          change 1 * restrictionB next d epsilon _ = 1
          rw [ih rest, one_mul]
      | nonserial g => exact isSerial.elim
  | normalSelect deletion shape free next ih =>
      intro state
      exact ih serialOnly _
  | collisionSelect path site kind shape free next ih =>
      intro state
      exact ih serialOnly _

/-- Without Case 3 leaves there is no epsilon threshold. -/
theorem smallB_of_serialOnly {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree) (serialOnly : SerialOnly spine)
    (d : ℕ) (epsilon : ℝ) : SmallB spine d epsilon := by
  induction spine with
  | leaf _ _ => trivial
  | kept selection step free next ih => exact ih serialOnly
  | thirtyThreeB selection leaf free next ih =>
      obtain ⟨isSerial, rest⟩ := serialOnly
      refine ⟨?_, ih rest⟩
      cases leaf with
      | serial g => trivial
      | nonserial g => exact isSerial.elim
  | normalSelect deletion shape free next ih => exact ih serialOnly
  | collisionSelect path site kind shape free next ih => exact ih serialOnly

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

/-! ## The embedding of Stage A co-spines -/

namespace Boltzmann.Molecule.MixedFixedRootComposition.CoSpine

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualNativeFreeSpine ActualNormalThreeAngularChart
open Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
open scoped ENNReal

noncomputable section


/-- Every Stage A co-spine is an extended co-spine without `{33B}` leaves. -/
def toB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf} :
    CoSpine tree → CoSpineB tree
  | .leaf data wf => .leaf data wf
  | .kept selection step free next => .kept selection step free next.toB
  | .normalSelect deletion shape free next => .normalSelect deletion shape free next.toB
  | .collisionSelect wf site kind shape free next =>
      .collisionSelect wf site kind shape free next.toB

theorem serialOnly_toB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpine tree) : SerialOnly spine.toB := by
  induction spine with
  | leaf _ _ => trivial
  | kept selection step free next ih => exact ih
  | normalSelect deletion shape free next ih => exact ih
  | collisionSelect path site kind shape free next ih => exact ih

/-- The same choices. -/
def choicesToB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf} :
    (spine : CoSpine tree) → Choices spine → ChoicesB spine.toB
  | .leaf _ _, choices => choices
  | .kept _ _ _ next, choices => next.choicesToB choices
  | .normalSelect _ _ _ next, choices => (choices.1, next.choicesToB choices.2)
  | .collisionSelect _ _ _ _ _ next, choices => (choices.1, next.choicesToB choices.2)

/-- The same orientations. -/
def orientationsToB {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} :
    (spine : CoSpine tree) → Orientations spine → OrientationsB spine.toB
  | .leaf _ _, orientations => orientations
  | .kept _ _ _ next, orientations => next.orientationsToB orientations
  | .normalSelect _ _ _ next, orientations =>
      (orientations.1, next.orientationsToB orientations.2)
  | .collisionSelect _ _ _ _ _ next, orientations => next.orientationsToB orientations

/-- The same incoming witnesses. -/
theorem incomingWitnessB_toB {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpine tree) :
    ∀ (choices : Choices spine) (orientations : Orientations spine),
      IncomingWitness spine choices orientations →
      IncomingWitnessB spine.toB (spine.choicesToB choices) (spine.orientationsToB orientations) := by
  induction spine with
  | leaf _ _ => intros; trivial
  | kept selection step free next ih =>
      intro choices orientations witness
      exact ih choices orientations witness
  | normalSelect deletion shape free next ih =>
      intro choices orientations witness
      exact ⟨witness.1, ih choices.2 orientations.2 witness.2⟩
  | collisionSelect path site kind shape free next ih =>
      intro choices orientations witness
      exact ih choices.2 orientations witness

/-- The same angles, as a measurable equivalence. -/
def anglesToB {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (d : ℕ) : (spine : CoSpine tree) → Angles spine d ≃ᵐ AnglesB spine.toB d
  | .leaf _ _ => MeasurableEquiv.refl PUnit
  | .kept _ _ _ next => next.anglesToB d
  | .normalSelect _ _ _ next =>
      MeasurableEquiv.prodCongr (MeasurableEquiv.refl (AngularVariables d)) (next.anglesToB d)
  | .collisionSelect _ _ _ _ _ next =>
      MeasurableEquiv.prodCongr (MeasurableEquiv.refl (AngularVariables d)) (next.anglesToB d)

/-- The angle equivalence carries the selected angular measure. -/
theorem measurePreserving_anglesToB {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (d : ℕ) (spine : CoSpine tree) :
    MeasurePreserving (spine.anglesToB d) (selectedAngleMeasure spine d)
      (selectedAngleMeasureB spine.toB d) := by
  induction spine with
  | leaf _ _ =>
      exact MeasurePreserving.id (Measure.dirac PUnit.unit)
  | kept selection step free next ih => exact ih
  | normalSelect deletion shape free next ih =>
      exact (MeasurePreserving.id (angularMeasure d)).prod ih
  | collisionSelect path site kind shape free next ih =>
      exact (MeasurePreserving.id (angularMeasure d)).prod ih

/-- **The same co-spine integral.** -/
theorem coSpineIntegralB_toB {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpine tree) :
    ∀ (choices : Choices spine) (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
      (theta : Angles spine d)
      (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      coSpineIntegralB spine.toB (spine.choicesToB choices) full d epsilon
          (spine.anglesToB d theta) Q =
        coSpineIntegral spine choices full d epsilon theta Q := by
  induction spine with
  | leaf _ _ => intros; rfl
  | kept selection step free next ih =>
      intro choices full d epsilon theta Q
      exact ih choices _ d epsilon theta _
  | normalSelect deletion shape free next ih =>
      intro choices full d epsilon theta Q
      exact ih choices.2 _ d epsilon theta.2 _
  | collisionSelect path site kind shape free next ih =>
      intro choices full d epsilon theta Q
      exact ih choices.2 _ d epsilon theta.2 _

/-- **The same angular integral of the co-spine integral.** -/
theorem lintegral_coSpineIntegralB_toB {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpine tree) (choices : Choices spine)
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) :
    ∫⁻ theta, coSpineIntegralB spine.toB (spine.choicesToB choices) full d epsilon theta Q
        ∂selectedAngleMeasureB spine.toB d =
      ∫⁻ theta, coSpineIntegral spine choices full d epsilon theta Q
        ∂selectedAngleMeasure spine d := by
  rw [← (spine.measurePreserving_anglesToB d).lintegral_comp_emb
    (spine.anglesToB d).measurableEmbedding]
  exact lintegral_congr fun theta => spine.coSpineIntegralB_toB choices full d epsilon theta Q

end

end Boltzmann.Molecule.MixedFixedRootComposition.CoSpine
