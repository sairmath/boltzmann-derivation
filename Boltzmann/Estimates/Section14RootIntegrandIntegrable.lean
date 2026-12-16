module

public import Boltzmann.Estimates.Section14OriginalTreeBoltzmannRecurrence

/-! # Proposition 14.4: integrability of the actual physical root integrand -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration BackwardPrefixSuccessor BackwardPrefixBase
open scoped ENNReal BigOperators
noncomputable section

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

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)
local notation "Lines" => Definition73LinePhaseConfiguration d M.data.incidence
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)

local notation "R" => M.section14RootAtom uniqueRoot connected hasAtom
local notation "originalOrder" => Equiv.symm (M.section14RootBoundaryScheduleEquiv uniqueRoot connected hasAtom) schedule
local notation "rootPorts" => Equiv.symm (M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom (R)) (presentations (R))
local notation "childAt" => M.section14OriginalChildAtSlot (R) (rootPorts)
local notation "childAtoms" => M.section14OriginalChildDescendants (R) (rootPorts)

local notation "angularVolume" => Measure.prod (volume : Measure ℝ)
  (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))

/-- The literal actual root integrand is integrable at every root phase.
The obligation is produced from the proved original whole-tree source
integrability and its existing measure-preserving root/children chart.
Consumer: finite and convergent class-sum interchange in P14.4, then P6.1. -/
theorem integrable_section14ZeroTreeRootIntegrand
    {L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ))
    (tau : PositiveLayerWidth) {T : ℝ} (timeBudget : (L : ℝ) * (tau.1 : ℝ) ≤ T)
    (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = 1)
    (previous : ℕ) (inRange : previous + 1 ≤ L) (time : ℝ)
    (input : PhasePoint d → ℝ) (measurable : Measurable input)
    (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
    (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤)
    (rootPhase : PhasePoint d) :
    let index := (originalOrder).indexOf (R)
    let kind := (B).data.incidence.atomKind (schedule.atomAt index)
    Integrable (fun rootParameters : Parameters =>
        let draw := section14AngularSurfaceDraw kind
          (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
          0 rootPhase rootParameters
        let clock := match kind with | .C => -rootParameters.1 | .O => rootParameters.1
        draw.2.2.toReal * (if 0 < clock ∧ clock < (tau.val : ℝ) ∧ clock < time then
          M.section14OriginalBranchInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
            0 tau clock input draw.2.1.2.1 *
          M.section14OriginalBranchInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
            1 tau clock input draw.2.1.2.2 else 0)) angularVolume := by
  have source := M.integrable_section14ZeroTreeInputSource uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget singleLayer previous inRange time
    (fun _ => input) (fun _ => measurable) (fun _ => spatial) (fun _ => finite) rootPhase
  have grouped := (M.measurePreserving_section14NativeTreeParameterSplit (R) allDescendants rhoZero
    (rootPorts) (originalOrder) d).symm.integrable_comp_of_integrable source
  letI : SigmaFinite (angularVolume) := inferInstance
  letI : SigmaFinite (Measure.pi (fun _ : {atom : M.data.incidence.Atom // atom ∈ (childAtoms) 0} => angularVolume)) := inferInstance
  letI : SigmaFinite (Measure.pi (fun _ : {atom : M.data.incidence.Atom // atom ∈ (childAtoms) 1} => angularVolume)) := inferInstance
  apply grouped.integral_prod_left.congr
  filter_upwards [grouped.prod_right_ae] with rootParameters hroot
  apply (integral_prod _ hroot).trans
  change (∫ firstParameters, ∫ secondParameters,
    M.section14ZeroTreeInputSource uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations tau time (fun _ => input) rootPhase
      ((M.section14NativeTreeParameterSplit (R) allDescendants rhoZero (rootPorts) (originalOrder) d).symm
        (rootParameters, (firstParameters, secondParameters)))
    ∂Measure.pi (fun _ : {atom : M.data.incidence.Atom // atom ∈ (childAtoms) 1} => angularVolume)
    ∂Measure.pi (fun _ : {atom : M.data.incidence.Atom // atom ∈ (childAtoms) 0} => angularVolume)) = _
  simp_rw [M.section14ZeroTreeInputSource_native_split uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations singleLayer tau time input rootPhase rootParameters]
  let index := (originalOrder).indexOf (R)
  let kind := (B).data.incidence.atomKind (schedule.atomAt index)
  let clock := match kind with | .C => -rootParameters.1 | .O => rootParameters.1
  let draw := section14AngularSurfaceDraw kind
    (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
    0 rootPhase rootParameters
  let firstSource := M.section14OriginalBranchSource uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
    0 tau clock input draw.2.1.2.1
  let secondSource := M.section14OriginalBranchSource uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
    1 tau clock input draw.2.1.2.2
  let firstIntegral := M.section14OriginalBranchInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
    0 tau clock input draw.2.1.2.1
  let secondIntegral := M.section14OriginalBranchInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
    1 tau clock input draw.2.1.2.2
  change (∫ firstParameters, ∫ secondParameters,
    draw.2.2.toReal * (if 0 < clock ∧ clock < (tau.val : ℝ) ∧ clock < time then
      firstSource firstParameters * secondSource secondParameters else 0)
    ∂Measure.pi (fun _ : {atom : M.data.incidence.Atom // atom ∈ (childAtoms) 1} => angularVolume)
    ∂Measure.pi (fun _ : {atom : M.data.incidence.Atom // atom ∈ (childAtoms) 0} => angularVolume)) =
    draw.2.2.toReal * (if 0 < clock ∧ clock < (tau.val : ℝ) ∧ clock < time then firstIntegral * secondIntegral else 0)
  by_cases member : 0 < clock ∧ clock < (tau.val : ℝ) ∧ clock < time
  · simp only [ite_eq_left member]
    simp_rw [integral_const_mul, integral_mul_const]
    exact congrArg (fun value : ℝ => draw.2.2.toReal * value)
      (congrArg₂ (· * ·)
        (M.section14OriginalBranchSource_integral uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
          0 tau clock input draw.2.1.2.1)
        (M.section14OriginalBranchSource_integral uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
          1 tau clock input draw.2.1.2.2))
  · simp only [ite_eq_right member, mul_zero, integral_zero]

end
end Boltzmann.Molecule.LabeledMolecule
