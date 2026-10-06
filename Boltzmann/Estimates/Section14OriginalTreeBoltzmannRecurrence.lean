module

public import Boltzmann.Estimates.Section14OriginalTreeIntegralRecurrence
public import Boltzmann.Molecule.Section14ZeroCollisionIntegral

/-! # Equation (14.20): the actual original tree in physical root coordinates -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration BackwardPrefixSuccessor BackwardPrefixBase
open scoped ENNReal BigOperators InnerProductSpace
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

/-- The actual original zero-tree integral is the paper's positive-flux
root integral of its two actual independent child integrals, over (0,t).
The actual ordered root slot and C/O gain/loss pair are retained. -/
theorem section14ZeroTreeInputIntegral_boltzmann_recurrence
    {L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ))
    (tau : PositiveLayerWidth) {T : ℝ} (timeBudget : (L : ℝ) * (tau.1 : ℝ) ≤ T)
    (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = 1)
    (previous : ℕ) (inRange : previous + 1 ≤ L) (time : ℝ) (upper : time ≤ (tau.val : ℝ))
    (input : PhasePoint d → ℝ) (measurable : Measurable input)
    (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
    (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤)
    (rootPhase : PhasePoint d) :
    let index := (originalOrder).indexOf (R)
    let kind := (B).data.incidence.atomKind (schedule.atomAt index)
    let slot := M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index
    M.section14ZeroTreeInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        tau time (fun _ => input) rootPhase =
      ∫ parameters,
        let pair := if slot = 0 then section14BoltzmannBranchPair kind rootPhase parameters
          else (section14BoltzmannBranchPair kind rootPhase parameters).swap
        max ⟪rootPhase.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ 0 *
          (if parameters.1 ∈ Set.Ioo 0 time then
            M.section14OriginalBranchInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
              0 tau parameters.1 input pair.1 *
            M.section14OriginalBranchInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
              1 tau parameters.1 input pair.2 else 0) ∂angularVolume := by
  let index := (originalOrder).indexOf (R)
  let kind := (B).data.incidence.atomKind (schedule.atomAt index)
  let slot := M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index
  let integrand := fun parameters : Parameters =>
    let draw := section14AngularSurfaceDraw kind slot 0 rootPhase parameters
    let clock := match kind with | .C => -parameters.1 | .O => parameters.1
    draw.2.2.toReal * (if 0 < clock ∧ clock < (tau.val : ℝ) ∧ clock < time then
      M.section14OriginalBranchInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        0 tau clock input draw.2.1.2.1 *
      M.section14OriginalBranchInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        1 tau clock input draw.2.1.2.2 else 0)
  apply (M.section14ZeroTreeInputIntegral_root_recurrence uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget singleLayer previous inRange time
    input measurable spatial finite rootPhase).trans
  change (∫ parameters, integrand parameters ∂angularVolume) = _
  apply ((measurePreserving_section14BoltzmannAngularEquiv d kind).integral_comp' integrand).symm.trans
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro parameters
  have clock : (match kind with
      | .C => -(section14BoltzmannAngularEquiv kind parameters).1
      | .O => (section14BoltzmannAngularEquiv kind parameters).1) = parameters.1 := by
    cases kind
    · change - -parameters.1 = parameters.1
      exact neg_neg _
    · rfl
  dsimp only [integrand]
  rw [section14_zero_surface_boltzmann, clock]
  dsimp only
  rw [ENNReal.toReal_ofReal (le_max_right _ _)]
  apply congrArg (fun value : ℝ => max ⟪rootPhase.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ 0 * value)
  by_cases member : parameters.1 ∈ Set.Ioo 0 time
  · have full : 0 < parameters.1 ∧ parameters.1 < (tau.val : ℝ) ∧ parameters.1 < time :=
      ⟨member.1, lt_of_lt_of_le member.2 upper, member.2⟩
    rw [ite_eq_left full, ite_eq_left member]
  · have missing : ¬ (0 < parameters.1 ∧ parameters.1 < (tau.val : ℝ) ∧ parameters.1 < time) :=
      fun full => member ⟨full.1, full.2.2⟩
    rw [ite_eq_right missing, ite_eq_right member]

end
end Boltzmann.Molecule.LabeledMolecule
