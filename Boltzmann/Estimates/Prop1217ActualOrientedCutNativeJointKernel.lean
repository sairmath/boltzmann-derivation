module

public import Boltzmann.Estimates.Prop1217NativeJointFromWeightedMarginals
public import Boltzmann.Molecule.Definition93OrientedActualFixedBoundaryMarginal
public import Boltzmann.Molecule.Definition73RegularJointSigmaFinite

/-!
# An explicit oriented mixed cut kernel with the full original joint law

Compose the actual free retained-bottom kernel with the actual fixed
retained-top kernel at the boundary anchored to the SAME free state.
Map both full states through the proved original cut recovery. This is
one s-finite ALL-fixed kernel, defined before any test. Its every-input
lower integral is exactly that explicit dependent pair of native sources.

The complete weighted original marginals and the original source's finite
rectangle cover identify its arbitrary boundary/state joint law. All C/O
kinds, original phases, signed clocks and actual free/fixed anchoring are
retained. This establishes the two-atom oriented mixed-fixed case; it is
not a general arbitrary-tail ancestor composition theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open RetainedFixedTopDisintegration RetainedFixedBottomDisintegration
open GeneralCutRawStateRecovery GeneralCutFreeFixedParameters
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The actual oriented two-atom free/fixed cut constructs its explicit
native joint kernel, with exact same-free anchoring before arbitrary tests. -/
theorem q1217_actual_oriented_cut_native_joint_kernel
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let freePresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations
    let fixedPresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} false wholePresentations
    let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let firstFixed : Definition73FixedEdge data.incidence :=
      ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
    ∃ K : Kernel (Definition73FixedPhaseConfiguration d data.incidence)
        (Definition73AllEdgeRealAssociatedVariables d data.incidence),
      IsSFiniteKernel K ∧
      (∀ T : Definition73FixedPhaseConfiguration d data.incidence ×
          Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
        Measurable T →
        (∫⁻ state, T (definition73RestrictFixedPhase d data.incidence state.1, state)
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
          ∫⁻ originalFixed, ∫⁻ state, T (originalFixed, state) ∂K originalFixed ∂volume) ∧
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
        Measurable Q → ∀ originalFixed,
        (∫⁻ state, Q state ∂K originalFixed) =
          ∫⁻ freeState,
            let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
              (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
                (definition73RestrictStarPhase d
                  (generalCutOutputData data wellFormed {F} true).incidence freeState.1))
            let fixedTop : FixedTopPhase d
                (generalCutOutputData data wellFormed {F} false).incidence :=
              fun edge => parameters ⟨edge.1.1, edge.2⟩
            ∫⁻ fixedState,
              Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
              ∂retainedFixedTopKernel fixedSchedule
                (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
                fixedPresentations epsilon fixedTop
            ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon
              (fun _ => originalFixed firstFixed) := by
  intro wholePresentations freePresentations fixedPresentations freeSchedule fixedSchedule firstFixed
  let Free := (generalCutOutputData data wellFormed {F} true).incidence
  let Fixed := (generalCutOutputData data wellFormed {F} false).incidence
  let Boundary := Definition73FixedPhaseConfiguration d data.incidence
  let Input := Boundary × Definition73AllEdgeRealAssociatedVariables d Free
  let freeKernel := retainedFixedBottomKernel (d := d) freeSchedule freePresentations epsilon
  letI : IsSFiniteKernel freeKernel :=
    isSFiniteKernel_retainedFixedBottomKernel freeSchedule freePresentations epsilon
  let bottom := fun (originalFixed : Boundary) (_ : FixedBottomEdge Free) => originalFixed firstFixed
  have hbottom : Measurable bottom := by
    apply measurable_pi_lambda
    intro _
    exact measurable_pi_apply firstFixed
  let freeSource := freeKernel.comap bottom hbottom
  letI : IsSFiniteKernel freeSource := by dsimp only [freeSource]; infer_instance
  let outer := fun state : Definition73AllEdgeRealAssociatedVariables d Free =>
    (definition73RestrictStarPhase d Free state.1, state.2)
  have houter : Measurable outer :=
    ((measurable_definition73RestrictStarPhase d Free).comp measurable_fst).prodMk measurable_snd
  let parameters := fun input : Input =>
    generalCutOutputFixedParameters data wellFormed {F} d false
      (generalCutFixedPhaseFromFree data wellFormed {F} d input.1
        (definition73RestrictStarPhase d Free input.2.1))
  have hparameters : Measurable parameters :=
    (measurable_generalCutAnchoredFixedOutputParameters data wellFormed {F} d).comp
      (measurable_fst.prodMk (houter.comp measurable_snd))
  let top := fun (input : Input) (edge : FixedTopEdge Fixed) => parameters input ⟨edge.1.1, edge.2⟩
  have htop : Measurable top := by
    apply measurable_pi_lambda
    intro edge
    have coordinate : Measurable
        (fun fixed : Definition73FixedPhaseConfiguration d Fixed =>
          fixed ⟨edge.1.1, edge.2⟩) := measurable_pi_apply _
    exact coordinate.comp hparameters
  let fixedKernel := retainedFixedTopKernel (d := d) fixedSchedule
    (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
    fixedPresentations epsilon
  letI : IsSFiniteKernel fixedKernel := isSFiniteKernel_retainedFixedTopKernel fixedSchedule
    (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed fixedPresentations epsilon
  let fixedSource := fixedKernel.comap top htop
  letI : IsSFiniteKernel fixedSource := by dsimp only [fixedSource]; infer_instance
  let recover := recoverOriginalCutPair data wellFormed {F} d
  have hrecover : Measurable recover := measurable_recoverOriginalCutPair data wellFormed {F} d
  let K := (freeSource ⊗ₖ fixedSource).map recover
  letI : IsSFiniteKernel K := by dsimp only [K]; infer_instance
  have formula (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
      (hQ : Measurable Q) (originalFixed : Boundary) :
      (∫⁻ state, Q state ∂K originalFixed) = ∫⁻ freeState,
        ∫⁻ fixedState, Q (recover (freeState, fixedState))
          ∂fixedSource (originalFixed, freeState) ∂freeSource originalFixed := by
    dsimp only [K]
    rw [Kernel.lintegral_map _ hrecover _ hQ]
    exact Kernel.lintegral_compProd freeSource fixedSource originalFixed (hQ.comp hrecover)
  refine ⟨K, inferInstance, ?_, formula⟩
  intro T hT
  let mu := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    definition73RestrictFixedPhase d data.incidence state.1
  have hr : Measurable reader :=
    (measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst
  letI : SigmaFinite mu := schedule.sigmaFinite_definition73ScheduledRegularJointMeasure
    wellFormed.linePathWellFormed presentations epsilon
  letI : SigmaFinite (volume : Measure Boundary) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have weighted (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
      (hQ : Measurable Q) :
      (mu.withDensity Q).map reader = volume.withDensity (fun fixed => ∫⁻ state, Q state ∂K fixed) := by
    have law := OrientedActualFixedBoundaryMarginal.map_weighted_joint_fixed_eq_actual_nested_density
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hd he hQ
    change (mu.withDensity Q).map reader = volume.withDensity (fun originalFixed =>
      ∫⁻ freeState, ∫⁻ fixedState, Q (recover (freeState, fixedState))
        ∂fixedSource (originalFixed, freeState) ∂freeSource originalFixed) at law
    simpa only [formula Q hQ] using law
  have joint := q1217_native_joint_eq_of_weighted_marginals mu volume reader hr K weighted
  have law := congrArg (fun measure => ∫⁻ pair, T pair ∂measure) joint
  have hgraph : Measurable (fun state => (reader state, state)) := hr.prodMk measurable_id
  rw [lintegral_map hT hgraph, Measure.lintegral_compProd hT] at law
  exact law

end

end Boltzmann.HardSphere
