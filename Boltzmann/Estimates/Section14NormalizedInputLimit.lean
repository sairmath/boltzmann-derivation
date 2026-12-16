module

public import Boltzmann.Estimates.Section14SignedNormalizedSurface
public import Boltzmann.Estimates.Section14SignedSurfaceIntegralLimit

/-! # Section 14: the actual normalized retained input tends to the zero-tree integral -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration RegularJointBackwardAssembly
open scoped ENNReal BigOperators Topology
noncomputable section

private theorem terminal_bottom {N : RawIncidence} {d : ℕ}
    (schedule : N.Definition73AtomLinearization) (path : N.LinePathWellFormed)
    (presentations : N.Definition73AtomBranchPresentationFamily)
    (history : Definition73GrowingHistoryPrefix d N N.atomCount) (edge : N.BottomEnd) :
    (terminalStateMeasurableEquiv schedule path presentations history).1 edge.1 = history.1 edge := by
  have read := congrArg Prod.fst
    (definition73AtomOutputHistoryMeasurableEquiv_symm_coordinates path presentations
      (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm history))
  exact congrFun read edge

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (allDescendants : M.data.incidence.descendantsOf
    (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
  (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)

variable {d : ℕ}
local notation "B" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "State" => Definition73AllEdgeRealAssociatedVariables d
  (MoleculeData.incidence (LabeledMolecule.data (M.section14RootBoundary uniqueRoot connected hasAtom)))
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)
local notation "angularVolume" => Measure.prod (volume : Measure ℝ)
  (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))

private theorem input_measurable (tau : PositiveLayerWidth) (time : ℝ)
    (h : (B).data.incidence.BottomEnd → PhasePoint d → ℝ) (measurable : ∀ edge, Measurable (h edge)) :
    Measurable (fun state : State => if state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧
      ∀ atom, state.2 atom < time then ∏ edge, h edge (state.1 edge.val) else 0) := by
  have cutoff : MeasurableSet {state : State | ∀ atom, state.2 atom < time} := by
    convert MeasurableSet.iInter (fun atom : (B).data.incidence.Atom =>
      measurableSet_lt ((measurable_pi_apply atom).comp (measurable_snd : Measurable (Prod.snd : State →
        Definition73RealAtomTimes (B).data.incidence)))
        (measurable_const : Measurable (fun _ : State => time))) using 1
    ext state
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  refine Measurable.ite (p := fun state : State => state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧
      ∀ atom, state.2 atom < time) ((measurableSet_definition73RealAssociatedTimeDomain (B).data.layers tau).preimage
    measurable_snd |>.inter cutoff) ?_ ?_
  · apply Finset.measurable_prod
    intro edge _
    exact (measurable edge).comp ((measurable_pi_apply edge.val).comp measurable_fst)
  · exact measurable_const

/-- The original normalized retained input, with arbitrary bottom factors
and the entire clock cutoff, is exactly its signed surface integral at
positive radius. This is an equality of existing integral expressions. -/
theorem section14_normalized_input_eq_surface (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (time : ℝ)
    (h : (B).data.incidence.BottomEnd → PhasePoint d → ℝ) (measurable : ∀ edge, Measurable (h edge))
    (rootPhase : PhasePoint d) :
    definition73AssociatedEpsilonFactor d (B).data.incidence epsilon *
      (∫ state : State, if state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧
        ∀ atom, state.2 atom < time then ∏ edge, h edge (state.1 edge.val) else 0
        ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon (fun _ => rootPhase)) =
      ∫ parameters, M.section14TreeSurfaceInputSource uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations epsilon tau time h rootPhase parameters
        ∂Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume) := by
  have actual := M.section14_integral_originalTree_normalized_surface uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd positive rootPhase (M.input_measurable uniqueRoot connected hasAtom tau time h measurable)
  refine actual.trans (integral_congr_ae (Filter.Eventually.of_forall (fun parameters => ?_)))
  simp only [section14TreeSurfaceInputSource, section14OriginalTreeSurfaceRealization_raw_clocks, terminal_bottom]

/-- At every root the actual normalized positive-radius retained integral
tends to the existing zero-tree integral. The source identification,
majorant and convergence have all been proved for the literal original
expressions. This does not assert a quantitative Bol-norm rate. -/
theorem section14_normalized_input_tendsto
    {L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
    (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).val = 1)
    (previous : ℕ) (inRange : previous + 1 ≤ L) (time : ℝ)
    (h : (B).data.incidence.BottomEnd → PhasePoint d → ℝ)
    (measurable : ∀ edge, Measurable (h edge))
    (spatial : ∀ edge velocity, Continuous (fun position : Position d => h edge (position, velocity)))
    (finite : ∀ edge, bolNormReal (Boltzmann.layerBeta L beta previous) (h edge) ≠ ⊤)
    (rootPhase : PhasePoint d) :
    Filter.Tendsto (fun epsilon : ℝ => definition73AssociatedEpsilonFactor d (B).data.incidence epsilon *
      (∫ state : State, if state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧
        ∀ atom, state.2 atom < time then ∏ edge, h edge (state.1 edge.val) else 0
        ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon (fun _ => rootPhase)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (M.section14ZeroTreeInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations tau time h rootPhase)) := by
  have convergence := (M.section14_signed_surface_integral_tendsto uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget singleLayer previous inRange time
      h measurable spatial finite rootPhase).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  apply convergence.congr'
  filter_upwards [self_mem_nhdsWithin] with epsilon positive
  exact (M.section14_normalized_input_eq_surface uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd positive tau time h measurable rootPhase).symm

end
end Boltzmann.Molecule.LabeledMolecule
