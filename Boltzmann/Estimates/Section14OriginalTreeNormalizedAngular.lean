module

public import Boltzmann.Estimates.Section14OriginalTreeRetainedAngular
public import Boltzmann.Estimates.Section14OriginalTreeNormalization
public import Boltzmann.Molecule.Section14OriginalTreeAngularRawReaders

/-!
# Section 14: normalized retained angular formula with the original whole D

The actual Definition 7.3 radius factor cancels all original native
surface factors. An arbitrary measurable ORIGINAL joint clock domain is
then read literally through the signed angular clock map. There is no
replacement by independent time intervals or source normalization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory RetainedFixedTopDisintegration RegularJointBackwardAssembly
open scoped ENNReal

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
local notation "State" => Definition73AllEdgeRealAssociatedVariables d M.data.incidence
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)
local notation "angularVolume" => Measure.prod (volume : Measure ℝ)
  (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))

/-- The original associated normalization cancels exactly the native
radius factor of each atom in the actual retained source formula. -/
theorem section14_lintegral_originalTree_normalized_angular
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (z : PhasePoint d)
    {Q : State → ℝ≥0∞} (hQ : Measurable Q) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon) *
      (∫⁻ state, Q state ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon (fun _ => z)) =
      ∫⁻ parameters : Fin M.data.incidence.atomCount → Parameters,
        let realized := M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero
          schedule presentations epsilon M.data.incidence.atomCount le_rfl (fun _ => z) parameters
        realized.2 * Q (terminalStateMeasurableEquiv schedule (B).wellFormed.linePathWellFormed presentations realized.1.2)
        ∂Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume) := by
  have source := M.section14_lintegral_originalTree_retained_angular uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd he z hQ
  have normalized := congrArg (fun value : ℝ≥0∞ =>
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon) * value) source
  rw [← mul_assoc, M.section14OriginalTree_ofReal_epsilonFactor_cancel uniqueRoot connected hasAtom rhoZero d he, one_mul] at normalized
  exact normalized

/-- The entire original clock domain remains one condition in the exact
normalized formula, evaluated at the original signed atom-time tuple. -/
theorem section14_lintegral_originalTree_normalized_wholeDomain
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (z : PhasePoint d)
    (D : Set (Definition73RealAtomTimes (B).data.incidence)) (hD : MeasurableSet D)
    {Q : State → ℝ≥0∞} (hQ : Measurable Q) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon) *
      (∫⁻ state, if state.2 ∈ D then Q state else 0
        ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon (fun _ => z)) =
      ∫⁻ parameters : Fin M.data.incidence.atomCount → Parameters,
        let realized := M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero
          schedule presentations epsilon M.data.incidence.atomCount le_rfl (fun _ => z) parameters
        realized.2 * (if section14SignedAngularAtomTimes schedule (fun index => (parameters index).1) ∈ D then
          Q (terminalStateMeasurableEquiv schedule (B).wellFormed.linePathWellFormed presentations realized.1.2) else 0)
        ∂Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume) := by
  have htest : Measurable (fun state : State => if state.2 ∈ D then Q state else 0) :=
    hQ.piecewise (hD.preimage measurable_snd) measurable_const
  refine (M.section14_lintegral_originalTree_normalized_angular uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd he z htest).trans ?_
  apply lintegral_congr
  intro parameters
  let realized := M.section14OriginalTreeAngularRealization uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations epsilon M.data.incidence.atomCount le_rfl (fun _ => z) parameters
  let state := terminalStateMeasurableEquiv schedule (B).wellFormed.linePathWellFormed presentations realized.1.2
  exact congrArg (fun times : Definition73RealAtomTimes (B).data.incidence => realized.2 * (if times ∈ D then Q state else 0))
    (M.section14OriginalTreeAngularRealization_raw_clocks uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon (fun _ => z) parameters)

end

end Boltzmann.Molecule.LabeledMolecule
