module

public import Boltzmann.Estimates.Section14OriginalTreeUniformGaussian
public import Boltzmann.Estimates.Section14OriginalTreeSurfaceIntegral

/-! # Equations (14.18)--(14.22): an integrable diameter-independent majorant on the original angular source -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory RetainedFixedTopDisintegration RegularJointBackwardAssembly
open scoped ENNReal BigOperators
noncomputable section

private theorem sum_bottom (N : RawIncidence) (f : N.Edge → ℝ) :
    (∑ edge : N.BottomEnd, f edge.val) = ∑ edge ∈ N.bottomEndEdges, f edge := by
  refine (Finset.sum_congr ?_ (fun _ _ => rfl)).trans (Finset.sum_coe_sort N.bottomEndEdges f)
  ext edge
  simp only [Finset.mem_univ]
  exact iff_of_true trivial (@Finset.mem_univ (↥N.bottomEndEdges) (Finset.Subtype.fintype N.bottomEndEdges) edge)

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

/-- The existing surface flux times the full original clock indicator and
its Gaussian weight. It uses the original angular measure unchanged. -/
def section14TreeSurfaceGaussianSource (epsilon beta sigma : ℝ) (tau : PositiveLayerWidth)
    (rootPhase : PhasePoint d) (parameters : Fin M.data.incidence.atomCount → Parameters) : ℝ≥0∞ :=
  let realized := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations epsilon M.data.incidence.atomCount le_rfl (fun _ => rootPhase) parameters
  let clocks := section14SignedAngularAtomTimes schedule (fun index => (parameters index).1)
  realized.2 * (if clocks ∈ definition73RealAssociatedTimeDomain (B).data.layers tau then
    ENNReal.ofReal (Real.exp (-beta * (∑ edge : (B).data.incidence.BottomEnd,
      ‖(realized.1.2.1 edge).2‖ ^ 2) + sigma * ‖rootPhase.2‖ ^ 2)) else 0)

/-- Every diameter has exactly the same Gaussian source, including zero. -/
theorem section14TreeSurfaceGaussianSource_independent (first second beta sigma : ℝ) (tau : PositiveLayerWidth)
    (rootPhase : PhasePoint d) :
    M.section14TreeSurfaceGaussianSource uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations first beta sigma tau rootPhase =
    M.section14TreeSurfaceGaussianSource uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations second beta sigma tau rootPhase := by
  funext parameters
  have same := M.section14OriginalTreeSurfaceRealization_velocity_clock_flux uniqueRoot connected hasAtom
    allDescendants rhoZero schedule presentations first second M.data.incidence.atomCount le_rfl
      (fun _ => rootPhase) (fun _ => rootPhase) (fun _ => rfl) parameters
  dsimp only [section14TreeSurfaceGaussianSource]
  refine congrArg₂ (· * ·) same.2.2.2 ?_
  split_ifs
  · apply congrArg ENNReal.ofReal
    apply congrArg Real.exp
    apply congrArg (fun energy : ℝ => -beta * energy + sigma * ‖rootPhase.2‖ ^ 2)
    exact Finset.sum_congr rfl (fun edge _ => congrArg (fun velocity : Velocity d => ‖velocity‖ ^ 2) (same.2.1 edge))
  · rfl

/-- The actual Gaussian majorant is measurable on the original angular tuple. -/
theorem measurable_section14TreeSurfaceGaussianSource (epsilon beta sigma : ℝ) (tau : PositiveLayerWidth)
    (rootPhase : PhasePoint d) :
    Measurable (M.section14TreeSurfaceGaussianSource uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon beta sigma tau rootPhase) := by
  let realized := fun parameters : Fin M.data.incidence.atomCount → Parameters =>
    M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon M.data.incidence.atomCount le_rfl (fun _ => rootPhase) parameters
  have hr : Measurable realized :=
    (M.measurable_section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon M.data.incidence.atomCount le_rfl).comp
      (f := fun parameters => ((fun _ => rootPhase), parameters)) (measurable_const.prodMk measurable_id)
  have hc := (measurePreserving_section14SignedAngularAtomTimes schedule).measurable.comp
    (show Measurable (fun parameters : Fin M.data.incidence.atomCount → Parameters => fun index => (parameters index).1) by fun_prop)
  have region := (measurableSet_definition73RealAssociatedTimeDomain (B).data.layers tau).preimage hc
  unfold section14TreeSurfaceGaussianSource
  apply hr.snd.mul
  apply Measurable.ite region
  · apply Measurable.ennreal_ofReal
    apply Measurable.exp
    apply Measurable.add _ measurable_const
    apply measurable_const.mul
    apply Finset.measurable_sum
    intro edge _
    exact (((measurable_pi_apply edge).comp hr.fst.snd.fst).snd.norm.pow_const 2)
  · exact measurable_const

/-- The actual diameter-independent Gaussian source has finite mass at
every root, produced from the already proved normalized original Gaussian
bound at diameter one. No majorant-integrability premise is introduced. -/
theorem section14TreeSurfaceGaussianSource_lintegral_ne_top
    {L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
    (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).val = 1)
    (previous : ℕ) (inRange : previous + 1 ≤ L) (epsilon : ℝ) (rootPhase : PhasePoint d) :
    (∫⁻ parameters, M.section14TreeSurfaceGaussianSource uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon (Boltzmann.layerBeta L beta previous) (section14IntermediateBeta L beta previous)
        tau rootPhase parameters ∂Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume)) ≠ ⊤ := by
  let D := definition73RealAssociatedTimeDomain (B).data.layers tau
  let Q := fun state : State => ENNReal.ofReal (Real.exp (-(Boltzmann.layerBeta L beta previous) *
    (∑ edge : (B).data.incidence.BottomEnd, ‖(state.1 edge.val).2‖ ^ 2) +
      section14IntermediateBeta L beta previous * ‖rootPhase.2‖ ^ 2))
  have hQ : Measurable Q := by dsimp only [Q]; fun_prop
  have surface := M.section14_lintegral_originalTree_normalized_surface uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd (epsilon := 1) (by norm_num) rootPhase D
      (measurableSet_definition73RealAssociatedTimeDomain (B).data.layers tau) hQ
  have normalized := M.section14_originalTree_uniform_gaussian_bound uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget 1 singleLayer
      (epsilon := 1) (by norm_num) previous inRange rootPhase
  have finite := M.section14OriginalTree_uniform_gaussian_coefficient_ne_top (d := d) betaPositive
    ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
      Real.exp (2 * (4 + ActualAncestorWeightSummability.ancestorWeightConstant) ^ 3) *
      Real.sqrt (40 * T / beta) * Real.sqrt (tau.val : ℝ))
  have sourceEq :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence 1) *
      (∫⁻ state : State, Q state * (if state.2 ∈ D then 1 else 0)
        ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations 1 (fun _ => rootPhase)) =
      ∫⁻ parameters, M.section14TreeSurfaceGaussianSource uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations 1 (Boltzmann.layerBeta L beta previous) (section14IntermediateBeta L beta previous)
          tau rootPhase parameters ∂Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume) := by
    simpa only [Q, D, section14TreeSurfaceGaussianSource, terminal_bottom, mul_ite, mul_one, mul_zero] using surface
  have bound : (∫⁻ parameters, M.section14TreeSurfaceGaussianSource uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations 1 (Boltzmann.layerBeta L beta previous) (section14IntermediateBeta L beta previous)
        tau rootPhase parameters ∂Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume)) ≠ ⊤ := by
    rw [← sourceEq]
    apply ne_top_of_le_ne_top finite
    have original : Q = fun state : State => ENNReal.ofReal (Real.exp (-(Boltzmann.layerBeta L beta previous) *
        (∑ edge ∈ (B).data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) +
          section14IntermediateBeta L beta previous * ‖rootPhase.2‖ ^ 2)) := by
      funext state
      exact congrArg (fun energy : ℝ => ENNReal.ofReal (Real.exp (-(Boltzmann.layerBeta L beta previous) * energy +
        section14IntermediateBeta L beta previous * ‖rootPhase.2‖ ^ 2)))
          (sum_bottom (B).data.incidence (fun edge => ‖(state.1 edge).2‖ ^ 2))
    rw [original]
    exact normalized
  rw [M.section14TreeSurfaceGaussianSource_independent uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations epsilon 1]
  exact bound

/-- The real Gaussian majorant is integrable on the original angular
measure at every diameter, including its zero-radius value. -/
theorem integrable_section14TreeSurfaceGaussianSource_toReal
    {L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
    (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).val = 1)
    (previous : ℕ) (inRange : previous + 1 ≤ L) (epsilon : ℝ) (rootPhase : PhasePoint d) :
    Integrable (fun parameters => (M.section14TreeSurfaceGaussianSource uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon (Boltzmann.layerBeta L beta previous) (section14IntermediateBeta L beta previous)
        tau rootPhase parameters).toReal) (Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume)) :=
  integrable_toReal_of_lintegral_ne_top
    (M.measurable_section14TreeSurfaceGaussianSource uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon _ _ tau rootPhase).aemeasurable
    (M.section14TreeSurfaceGaussianSource_lintegral_ne_top uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget singleLayer previous inRange epsilon rootPhase)

end
end Boltzmann.Molecule.LabeledMolecule
