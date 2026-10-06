module

public import Boltzmann.Molecule.ActualNativeFreeSpine
public import Boltzmann.Molecule.ActualNormalThreeAngularChart

/-!
# Actual selected normal-three extraction through kept native spine nodes

A mask is indexed by the EXISTING actual FreeSpine. Selected normal-three
nodes use their genuine complete-source angular identity. Every kept node
still integrates its independently defined native kernel at the SAME
dependent copied tuple and recovers the complete parent raw state.

The induction moves only independent angular variables outside. It never
commutes native operators, freezes their anchors, discards a continuation,
or promotes an integrated source law to equality of fixed-theta fibers.
The radius factor counts ONLY selected nodes; kept epsilon factors are not
telescoped away. Empty components and signed clocks remain in the same Q.

This is arbitrary separated selection on the existing O free spine, not a
new mixed normal prefix, general C/fixed-subtree coverage, or full (9.66).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedFreeSpineAngular

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualNormalThreeAngularChart
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

/-- Selection evidence on the existing spine, with no analytic fields. -/
inductive Mask : {data : MoleculeData} → {wf : data.WellFormed} →
    {tree : CutTree data wf} → FreeSpine tree → Type
  | leaf (data : MoleculeData) (wf : data.WellFormed) : Mask (.leaf data wf)
  | normalKeep {source target : MoleculeData} (deletion : ODeletion source target)
      (shape : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
          Finset.univ Finset.univ)
      (free : CutTree
        (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true)
        (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true))
      (rest : FreeSpine free) (next : Mask rest) :
      Mask (.normalThree deletion shape free rest)
  | normalSelect {source target : MoleculeData} (deletion : ODeletion source target)
      (shape : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
          Finset.univ Finset.univ)
      (free : CutTree
        (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true)
        (generalCutOutputData_wellFormed source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true))
      (rest : FreeSpine free) (next : Mask rest) :
      Mask (.normalThree deletion shape free rest)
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
      (rest : FreeSpine free) (next : Mask rest) :
      Mask (.sameSideTwo deletion shape sameSide free rest)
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
      (rest : FreeSpine free) (next : Mask rest) :
      Mask (.mixedTwo deletion shape upper lower upperSide lowerSide
        upperFixed lowerFixed free rest)

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
  {spine : FreeSpine tree}

def selectedCount {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine) : ℕ :=
  match mask with
  | .leaf _ _ => 0
  | .normalKeep _ _ _ _ next => selectedCount next
  | .normalSelect _ _ _ _ next => selectedCount next + 1
  | .sameSideTwo _ _ _ _ _ next => selectedCount next
  | .mixedTwo _ _ _ _ _ _ _ _ _ _ next => selectedCount next

/-- Only selected nodes require an angular edge choice. -/
def Choices {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine) : Type :=
  match mask with
  | .leaf _ _ => PUnit
  | .normalKeep _ _ _ _ next => Choices next
  | .normalSelect deletion _ _ _ next =>
      (generalCutOutputData _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true).incidence.Edge × Choices next
  | .sameSideTwo _ _ _ _ _ next => Choices next
  | .mixedTwo _ _ _ _ _ _ _ _ _ _ next => Choices next

/-- The orientation of each selected actual incoming pair, in the same order
as Choices. Kept operators introduce no new geometric choice. -/
def Orientations {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine) : Type :=
  match mask with
  | .leaf _ _ => PUnit
  | .normalKeep _ _ _ _ next => Orientations next
  | .normalSelect _ _ _ _ next => Bool × Orientations next
  | .sameSideTwo _ _ _ _ _ next => Orientations next
  | .mixedTwo _ _ _ _ _ _ _ _ _ _ next => Orientations next

/-- Literal incoming-pair readback for the SAME edges used by selectedPairing.
This is geometric, not a source or fixed-theta support premise. Its existence
is proved simultaneously with the full source law below. -/
def IncomingWitness {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine)
    (choices : Choices mask) (orientations : Orientations mask) : Prop :=
  match mask with
  | .leaf _ _ => True
  | .normalKeep _ _ _ _ next => IncomingWitness next choices orientations
  | .normalSelect deletion _ _ _ next =>
      (∀ (d : ℕ) (epsilon : ℝ)
        (state : Definition73AllEdgeRealAssociatedVariables d
          (generalCutOutputData _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) true).incidence)
        (theta : AngularVariables d),
        let phase : PhasePoint d :=
          ((state.1 choices.1).1 + theta.1 • ((state.1 choices.1).2 - theta.2.2) -
            epsilon • (theta.2.1 : Velocity d), theta.2.2)
        (canonicalFamily deletion.sourceWellFormed deletion.site.atom).incomingPhasePair
          (restore deletion choices.1 epsilon state theta).1 =
          if orientations.1 then (phase, state.1 choices.1) else (state.1 choices.1, phase)) ∧
        IncomingWitness next choices.2 orientations.2
  | .sameSideTwo _ _ _ _ _ next => IncomingWitness next choices orientations
  | .mixedTwo _ _ _ _ _ _ _ _ _ _ next => IncomingWitness next choices orientations

@[reducible] def Angles {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine) (d : ℕ) : Type :=
  match mask with
  | .leaf _ _ => PUnit
  | .normalKeep _ _ _ _ next => Angles next d
  | .normalSelect _ _ _ _ next => AngularVariables d × Angles next d
  | .sameSideTwo _ _ _ _ _ next => Angles next d
  | .mixedTwo _ _ _ _ _ _ _ _ _ _ next => Angles next d

@[reducible] private def angleSpace {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine) (d : ℕ) :
    MeasurableSpace (Angles mask d) :=
  match mask with
  | .leaf _ _ => inferInstanceAs (MeasurableSpace PUnit)
  | .normalKeep _ _ _ _ next => angleSpace next d
  | .normalSelect _ _ _ _ next =>
      MeasurableSpace.prod (inferInstanceAs (MeasurableSpace (AngularVariables d)))
        (angleSpace next d)
  | .sameSideTwo _ _ _ _ _ next => angleSpace next d
  | .mixedTwo _ _ _ _ _ _ _ _ _ _ next => angleSpace next d

@[reducible] instance measurableSpaceAngles (mask : Mask spine) (d : ℕ) :
    MeasurableSpace (Angles mask d) := angleSpace mask d

def selectedAngleMeasure {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine) (d : ℕ) :
    Measure (Angles mask d) :=
  match mask with
  | .leaf _ _ => Measure.dirac PUnit.unit
  | .normalKeep _ _ _ _ next => selectedAngleMeasure next d
  | .normalSelect _ _ _ _ next => (angularMeasure d).prod (selectedAngleMeasure next d)
  | .sameSideTwo _ _ _ _ _ next => selectedAngleMeasure next d
  | .mixedTwo _ _ _ _ _ _ _ _ _ _ next => selectedAngleMeasure next d

instance sFinite_selectedAngleMeasure (mask : Mask spine) (d : ℕ) :
    SFinite (selectedAngleMeasure mask d) := by
  induction mask with
  | leaf _ _ => change SFinite (Measure.dirac PUnit.unit); infer_instance
  | normalKeep _ _ _ _ next ih => exact ih
  | normalSelect _ _ _ _ next ih =>
      letI := ih
      change SFinite ((angularMeasure d).prod (selectedAngleMeasure next d))
      infer_instance
  | sameSideTwo _ _ _ _ _ _ ih => exact ih
  | mixedTwo _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

private instance sFinite_actualSource (data : MoleculeData) (wf : data.WellFormed)
    (d : ℕ) (epsilon : ℝ) : SFinite (actualSource data wf d epsilon) :=
  (canonicalSchedule wf).sFinite_definition73ScheduledRegularJointMeasure
    (canonicalFamily wf) epsilon

/-- At a kept node the complete native kernel still sees the current free
state. At a selected node the actual source chart is restored at that same
position. The recursion never changes the order of retained operators. -/
def selectedPairing {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine)
    (choices : Choices mask) (full : data.IsFull) (d : ℕ) (epsilon : ℝ)
    (theta : Angles mask d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) : ℝ≥0∞ :=
  match mask with
  | .leaf data wf => ∫⁻ state, Q state ∂actualSource data wf d epsilon
  | .normalKeep deletion shape _free _rest next =>
      selectedPairing next choices
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta
        (fun state => ∫⁻ output, Q output
          ∂normalStepKernel deletion full shape d epsilon state)
  | .normalSelect deletion _shape _free _rest next =>
      selectedPairing next choices.2
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta.2
        (fun state => flux deletion choices.1 state theta.1 *
          Q (restore deletion choices.1 epsilon state theta.1))
  | .sameSideTwo deletion shape sameSide _free _rest next =>
      selectedPairing next choices
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta
        (fun state => ∫⁻ output, Q output
          ∂sameSideStepKernel deletion full shape sameSide d epsilon state)
  | .mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      _free _rest next =>
      selectedPairing next choices
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) d epsilon theta
        (fun state => ∫⁻ output, Q output
          ∂mixedStepKernel deletion full shape upper lower upperSide lowerSide
            upperFixed lowerFixed d epsilon state)

/-- Only the independent selected angular variables are outside. -/
def angularPairing (mask : Mask spine) (choices : Choices mask) (full : data.IsFull)
    (d : ℕ) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ theta, selectedPairing mask choices full d epsilon theta Q
    ∂selectedAngleMeasure mask d

/-- Finite scalar homogeneity for the actual retained continuation. This
does not cancel any integral or discard the epsilon factor of a kept node. -/
theorem selectedPairing_const_mul (mask : Mask spine) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices mask) (theta : Angles mask d)
      (c : ℝ≥0∞), c ≠ ∞ →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      selectedPairing mask choices full d epsilon theta (fun state => c * Q state) =
        c * selectedPairing mask choices full d epsilon theta Q := by
  induction mask with
  | leaf data wf =>
      intro full choices theta c hc Q
      exact lintegral_const_mul' c Q hc
  | normalKeep deletion shape free rest next ih =>
      intro full choices theta c hc Q
      dsimp only [selectedPairing]
      simp_rw [lintegral_const_mul' c Q hc]
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices theta c hc _
  | @normalSelect source target deletion shape free rest next ih =>
      intro full choices theta c hc Q
      dsimp only [selectedPairing]
      let A := generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      have reorder :
          (fun state : Definition73AllEdgeRealAssociatedVariables d A.incidence =>
            flux deletion choices.1 state theta.1 *
              (c * Q (restore deletion choices.1 epsilon state theta.1))) =
          (fun state => c * (flux deletion choices.1 state theta.1 *
            Q (restore deletion choices.1 epsilon state theta.1))) := by
        funext state
        ac_rfl
      rw [reorder]
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 theta.2 c hc _
  | sameSideTwo deletion shape sameSide free rest next ih =>
      intro full choices theta c hc Q
      dsimp only [selectedPairing]
      simp_rw [lintegral_const_mul' c Q hc]
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices theta c hc _
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      free rest next ih =>
      intro full choices theta c hc Q
      dsimp only [selectedPairing]
      simp_rw [lintegral_const_mul' c Q hc]
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices theta c hc _

private theorem measurable_step_pairing_parameter
    {X Y Theta : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Theta]
    (K : Kernel X Y) [IsSFiniteKernel K]
    {H : Theta × Y → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun input : Theta × X => ∫⁻ output, H (input.1, output) ∂K input.2) := by
  let lifted : Kernel (Theta × X) Y := K.comap Prod.snd measurable_snd
  letI : IsSFiniteKernel lifted := by dsimp only [lifted]; infer_instance
  have hBody : Measurable (fun point : (Theta × X) × Y => H (point.1.1, point.2)) :=
    hH.comp (measurable_fst.fst.prodMk measurable_snd)
  simpa only [lifted, Kernel.comap_apply] using
    (hBody.lintegral_kernel_prod_right' (κ := lifted))

/-- Joint continuation measurability is DERIVED through every kept native
operator, including the full dependence of its copied boundary on the
current state. It is not a premise of the final extraction theorem. -/
theorem measurable_selectedPairing_parameter (mask : Mask spine) (d : ℕ) (epsilon : ℝ) :
    ∀ (full : data.IsFull) (choices : Choices mask)
      {Theta : Type*} [MeasurableSpace Theta]
      {H : Theta × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞},
      Measurable H →
      Measurable (fun input : Theta × Angles mask d =>
        selectedPairing mask choices full d epsilon input.2
          (fun state => H (input.1, state))) := by
  induction mask with
  | @leaf data wf =>
      intro full choices Theta _ H hH
      exact (hH.lintegral_prod_right' (ν := actualSource data wf d epsilon)).comp measurable_fst
  | normalKeep deletion shape free rest next ih =>
      intro full choices Theta _ H hH
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices
        (measurable_step_pairing_parameter (normalStepKernel deletion full shape d epsilon) hH)
  | @normalSelect source target deletion shape free rest next ih =>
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
      have hBody : Measurable body :=
        hFlux.mul (hH.comp (measurable_fst.fst.prodMk hRead))
      have tailMeas := ih freeFull choices.2 hBody
      exact tailMeas.comp
        (f := fun input : Theta × (AngularVariables d × Angles next d) =>
          ((input.1, input.2.1), input.2.2))
        ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  | sameSideTwo deletion shape sameSide free rest next ih =>
      intro full choices Theta _ H hH
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices
        (measurable_step_pairing_parameter
          (sameSideStepKernel deletion full shape sameSide d epsilon) hH)
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      free rest next ih =>
      intro full choices Theta _ H hH
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices
        (measurable_step_pairing_parameter
          (mixedStepKernel deletion full shape upper lower upperSide lowerSide
            upperFixed lowerFixed d epsilon) hH)

private theorem angularPairing_prepend
    (mask : Mask spine) (choices : Choices mask) (full : data.IsFull)
    (d : ℕ) (epsilon : ℝ)
    (G : Definition73AllEdgeRealAssociatedVariables d data.incidence × AngularVariables d → ℝ≥0∞)
    (hG : Measurable G) :
    (∫⁻ theta, angularPairing mask choices full d epsilon
      (fun state => G (state, theta)) ∂angularMeasure d) =
      ∫⁻ theta : AngularVariables d × Angles mask d,
        selectedPairing mask choices full d epsilon theta.2
          (fun state => G (state, theta.1))
        ∂(angularMeasure d).prod (selectedAngleMeasure mask d) := by
  have hWhole : Measurable (fun input : AngularVariables d × Angles mask d =>
      selectedPairing mask choices full d epsilon input.2
        (fun state => G (state, input.1))) :=
    measurable_selectedPairing_parameter mask d epsilon full choices
      (hG.comp measurable_swap)
  rw [lintegral_prod _ hWhole.aemeasurable]
  rfl

private theorem printedFlux_angular
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (anchor : PhasePoint d) (velocity : Velocity d) (time : ℝ)
    (omega : HardSphere.CollisionNormal d) :
    definition73IncomingFlux epsilon
      (time, (anchor, (anchor.1 + time • (anchor.2 - velocity) -
        epsilon • (omega : Velocity d), velocity))) =
      ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) := by
  have separation : anchor.1 -
      (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d)) +
      time • (anchor.2 - velocity) = epsilon • (omega : Velocity d) := by
    module
  unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
  dsimp only
  rw [separation, smul_smul, inv_mul_cancel₀ (ne_of_gt he), one_smul]

/-- The selected angular flux is the actual original incoming flux at this
restoration. In the swapped case BOTH the velocity order and computed
contact normal reverse; no unchanged-supplied-normal shortcut is used.
This local geometric statement makes no claim about later source support. -/
theorem incomingWitness_normalSelect_flux {source target : MoleculeData}
    (deletion : ODeletion source target)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
        Finset.univ Finset.univ)
    (free : CutTree
      (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true)
      (generalCutOutputData_wellFormed source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true))
    (rest : FreeSpine free) (next : Mask rest)
    (choices : Choices (.normalSelect deletion shape free rest next))
    (orientations : Orientations (.normalSelect deletion shape free rest next))
    (witness : IncomingWitness (.normalSelect deletion shape free rest next)
      choices orientations)
    (d : ℕ) {epsilon : ℝ} (he : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true).incidence)
    (theta : AngularVariables d) :
    definition73IncomingFlux epsilon
      (theta.1, (canonicalFamily deletion.sourceWellFormed deletion.site.atom).incomingPhasePair
        (restore deletion choices.1 epsilon state theta).1) =
      flux deletion choices.1 state theta := by
  let phase : PhasePoint d :=
    ((state.1 choices.1).1 + theta.1 • ((state.1 choices.1).2 - theta.2.2) -
      epsilon • (theta.2.1 : Velocity d), theta.2.2)
  have read := witness.1 d epsilon state theta
  change (canonicalFamily deletion.sourceWellFormed deletion.site.atom).incomingPhasePair
      (restore deletion choices.1 epsilon state theta).1 =
    (if orientations.1 then (phase, state.1 choices.1) else (state.1 choices.1, phase)) at read
  rw [read]
  have ordered : definition73IncomingFlux epsilon (theta.1, (state.1 choices.1, phase)) =
      flux deletion choices.1 state theta :=
    printedFlux_angular he (state.1 choices.1) theta.2.2 theta.1 theta.2.1
  cases hswap : orientations.1 with
  | false => simpa [hswap] using ordered
  | true =>
      simpa [hswap] using
        (definition73IncomingFlux_branchSwap epsilon
          (theta.1, (state.1 choices.1, phase))).trans ordered

private theorem exists_canonical_pairing (mask : Mask spine) :
    ∀ (full : data.IsFull), ∃ (choices : Choices mask) (orientations : Orientations mask),
      IncomingWitness mask choices orientations ∧ ∀ (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable Q →
      (∫⁻ state, Q state ∂actualSource data wf d epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask *
          angularPairing mask choices full d epsilon Q := by
  induction mask with
  | @leaf data wf =>
      intro full
      refine ⟨PUnit.unit, PUnit.unit, True.intro, ?_⟩
      intro d _ epsilon _ Q _
      change (∫⁻ state, Q state ∂actualSource data wf d epsilon) =
        (1 : ℝ≥0∞) * ∫⁻ _theta : PUnit,
          (∫⁻ state, Q state ∂actualSource data wf d epsilon)
          ∂Measure.dirac PUnit.unit
      simp only [one_mul, lintegral_dirac]
  | normalKeep deletion shape free rest next ih =>
      intro full
      let freeFull := generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih freeFull
      refine ⟨choices, orientations, incoming, ?_⟩
      intro d hd epsilon he Q hQ
      let K := normalStepKernel deletion full shape d epsilon
      have hF : Measurable (fun state => ∫⁻ output, Q output ∂K state) :=
        hQ.lintegral_kernel
      rw [normal_step_source deletion full shape d epsilon,
        Measure.lintegral_bind K.measurable.aemeasurable hQ.aemeasurable]
      exact tailLaw d hd epsilon he (fun state => ∫⁻ output, Q output ∂K state) hF
  | @normalSelect source target deletion shape free rest next ih =>
      intro full
      let freeWF := generalCutOutputData_wellFormed source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let freeFull := generalCutOutput_free_isFull source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      obtain ⟨old, swapped, _, headIncoming, oneStep⟩ :=
        exists_lintegral_original_eq_angular_product_with_incoming deletion shape
        (canonicalSchedule deletion.sourceWellFormed)
        (canonicalSchedule deletion.targetWellFormed) (canonicalSchedule freeWF)
        (canonicalFamily deletion.sourceWellFormed)
        (canonicalFamily deletion.targetWellFormed) (canonicalFamily freeWF)
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih freeFull
      refine ⟨(old, choices), (swapped, orientations), ⟨headIncoming, incoming⟩, ?_⟩
      intro d hd epsilon he Q hQ
      let c : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ (d - 1))
      let A := generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true
      let mu := actualSource A freeWF d epsilon
      let G : Definition73AllEdgeRealAssociatedVariables d A.incidence × AngularVariables d → ℝ≥0∞ :=
        fun input => flux deletion old input.1 input.2 *
          Q (restore deletion old epsilon input.1 input.2)
      have hG : Measurable G :=
        (measurable_flux deletion old).mul (hQ.comp (measurable_restore deletion old epsilon))
      have finite : c ^ selectedCount next ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      have tailIntegral (theta : AngularVariables d) :
          (∫⁻ state, G (state, theta) ∂mu) = c ^ selectedCount next *
            angularPairing next choices freeFull d epsilon (fun state => G (state, theta)) :=
        tailLaw d hd epsilon he (fun state => G (state, theta))
          (hG.comp (f := fun state : Definition73AllEdgeRealAssociatedVariables d A.incidence =>
            (state, theta)) (measurable_id.prodMk measurable_const))
      calc
        _ = c * ∫⁻ state, ∫⁻ theta, G (state, theta) ∂angularMeasure d ∂mu :=
          oneStep d hd epsilon he Q hQ
        _ = c * ∫⁻ theta, ∫⁻ state, G (state, theta) ∂mu ∂angularMeasure d :=
          congrArg (fun value : ℝ≥0∞ => c * value) (lintegral_lintegral_swap hG.aemeasurable)
        _ = c * ∫⁻ theta, c ^ selectedCount next *
            angularPairing next choices freeFull d epsilon (fun state => G (state, theta))
              ∂angularMeasure d :=
          congrArg (fun value : ℝ≥0∞ => c * value) (lintegral_congr tailIntegral)
        _ = c * (c ^ selectedCount next * ∫⁻ theta,
            angularPairing next choices freeFull d epsilon (fun state => G (state, theta))
              ∂angularMeasure d) := by
          rw [lintegral_const_mul' _ _ finite]
        _ = c ^ (selectedCount next + 1) *
            angularPairing (.normalSelect deletion shape free rest next)
              (old, choices) full d epsilon Q := by
          rw [← mul_assoc, ← pow_succ']
          apply congrArg (fun value : ℝ≥0∞ => c ^ (selectedCount next + 1) * value)
          exact angularPairing_prepend next choices freeFull d epsilon G hG
  | sameSideTwo deletion shape sameSide free rest next ih =>
      intro full
      let freeFull := generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih freeFull
      refine ⟨choices, orientations, incoming, ?_⟩
      intro d hd epsilon he Q hQ
      let K := sameSideStepKernel deletion full shape sameSide d epsilon
      have hF : Measurable (fun state => ∫⁻ output, Q output ∂K state) :=
        hQ.lintegral_kernel
      rw [same_side_step_source deletion full shape sameSide d epsilon,
        Measure.lintegral_bind K.measurable.aemeasurable hQ.aemeasurable]
      exact tailLaw d hd epsilon he (fun state => ∫⁻ output, Q output ∂K state) hF
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      free rest next ih =>
      intro full
      let freeFull := generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full
      obtain ⟨choices, orientations, incoming, tailLaw⟩ := ih freeFull
      refine ⟨choices, orientations, incoming, ?_⟩
      intro d hd epsilon he Q hQ
      let K := mixedStepKernel deletion full shape upper lower upperSide lowerSide
        upperFixed lowerFixed d epsilon
      have hF : Measurable (fun state => ∫⁻ output, Q output ∂K state) :=
        hQ.lintegral_kernel
      rw [mixed_step_source deletion full shape upper lower upperSide lowerSide
        upperFixed lowerFixed d epsilon,
        Measure.lintegral_bind K.measurable.aemeasurable hQ.aemeasurable]
      exact tailLaw d hd epsilon he (fun state => ∫⁻ output, Q output ∂K state) hF

/-- SAME incoming geometry and actual selected-normal extraction on the existing O free
spine. All geometric choices precede d/epsilon/Q. The complete native
operators at kept positions remain inside every extracted angular fiber.
No compatibility, source equality, independent continuation or mass premise
is supplied, and only the selected surface factors are accumulated. -/
theorem exists_lintegral_original_eq_selected_angular_with_incoming
    (mask : Mask spine) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ (choices : Choices mask) (orientations : Orientations mask),
      IncomingWitness mask choices orientations ∧ ∀ (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable Q →
      (∫⁻ state, Q state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask *
          angularPairing mask choices full d epsilon Q := by
  obtain ⟨choices, orientations, incoming, law⟩ := exists_canonical_pairing mask full
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd epsilon he Q hQ
  rw [schedule.definition73ScheduledRegularJointMeasure_eq_of_choices
    (canonicalSchedule wf) wf.linePathWellFormed presentations (canonicalFamily wf) epsilon]
  exact law d hd epsilon he Q hQ

/-- Actual separated selected-normal extraction on the existing O free
spine. All geometric choices precede d/epsilon/Q. The complete native
operators at kept positions remain inside every extracted angular fiber.
No compatibility, source equality, independent continuation or mass premise
is supplied, and only the selected surface factors are accumulated. -/
theorem exists_lintegral_original_eq_selected_angular
    (mask : Mask spine) (full : data.IsFull)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∃ choices : Choices mask, ∀ (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable Q →
      (∫⁻ state, Q state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask *
          angularPairing mask choices full d epsilon Q := by
  obtain ⟨choices, _, _, law⟩ :=
    exists_lintegral_original_eq_selected_angular_with_incoming mask full schedule presentations
  exact ⟨choices, law⟩

/-- The left side is also the independently defined SAME actual native
spine measure. This integrated corollary asserts no equality of selected
native kernels at individual angular/free-state parameter values. -/
theorem exists_lintegral_nativeMeasure_eq_selected_angular_with_incoming
    (mask : Mask spine) (full : data.IsFull) :
    ∃ (choices : Choices mask) (orientations : Orientations mask),
      IncomingWitness mask choices orientations ∧ ∀ (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable Q →
      (∫⁻ state, Q state ∂nativeMeasure spine full d epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask *
          angularPairing mask choices full d epsilon Q := by
  obtain ⟨choices, orientations, incoming, law⟩ :=
    exists_lintegral_original_eq_selected_angular_with_incoming mask full
    (canonicalSchedule wf) (canonicalFamily wf)
  refine ⟨choices, orientations, incoming, ?_⟩
  intro d hd epsilon he Q hQ
  rw [nativeMeasure_eq_scheduledRegularJointMeasure spine full
    (canonicalSchedule wf) (canonicalFamily wf) d epsilon]
  exact law d hd epsilon he Q hQ

/-- The left side is also the independently defined SAME actual native
spine measure. This integrated corollary asserts no equality of selected
native kernels at individual angular/free-state parameter values. -/
theorem exists_lintegral_nativeMeasure_eq_selected_angular
    (mask : Mask spine) (full : data.IsFull) :
    ∃ choices : Choices mask, ∀ (d : ℕ), 0 < d →
      ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable Q →
      (∫⁻ state, Q state ∂nativeMeasure spine full d epsilon) =
        ENNReal.ofReal (epsilon ^ (d - 1)) ^ selectedCount mask *
          angularPairing mask choices full d epsilon Q := by
  obtain ⟨choices, _, _, law⟩ :=
    exists_lintegral_nativeMeasure_eq_selected_angular_with_incoming mask full
  exact ⟨choices, law⟩

end

end Boltzmann.Molecule.ActualSelectedFreeSpineAngular
