module

public import Boltzmann.Molecule.Section14OriginalTreeSurfaceVelocities
public import Boltzmann.Estimates.Section14OriginalTreeNormalizedAngular

/-!
# Equations (14.16)--(14.18): the actual normalized surface expression

This is the existing retained-source identity after the positive-radius
coordinate equality, with the sphere normal explicit. Zero radius is
substitution in the surface expression only. All original clocks and the
whole original domain are preserved. No new measure or kernel is defined.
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

/-- The complete zero-radius surface expression retains the original
signed atom clocks, so the paper's entire D_t remains a single domain. -/
theorem section14OriginalTreeSurfaceRealization_raw_clocks (epsilon : ℝ)
    (base : Definition73LinePhaseConfiguration d M.data.incidence)
    (parameters : Fin M.data.incidence.atomCount → Parameters) :
    (terminalStateMeasurableEquiv schedule (B).wellFormed.linePathWellFormed presentations
      (M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        epsilon M.data.incidence.atomCount le_rfl base parameters).1.2).2 =
      section14SignedAngularAtomTimes schedule (fun index => (parameters index).1) := by
  let a := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
    epsilon M.data.incidence.atomCount le_rfl base parameters
  let b := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
    1 M.data.incidence.atomCount le_rfl base parameters
  have same := M.section14OriginalTreeSurfaceRealization_velocity_clock_flux uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations epsilon 1 M.data.incidence.atomCount le_rfl base base (fun _ => rfl) parameters
  have native := M.section14OriginalTreeAngularRealization_eq_surface uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations (epsilon := 1) (by norm_num) M.data.incidence.atomCount le_rfl base parameters
  funext atom
  obtain ⟨index, rfl⟩ := schedule.atomAt.surjective atom
  have first := congrArg Prod.snd
    (section14_terminal_raw_output schedule (B).wellFormed.linePathWellFormed presentations a.1.2 index)
  have second := congrArg Prod.snd
    (section14_terminal_raw_output schedule (B).wellFormed.linePathWellFormed presentations b.1.2 index)
  have clock : (a.1.2.2 index).2 = (b.1.2.2 index).2 := congrArg (fun point => point.2.2) (same.2.2.1 index)
  have original := congrFun (M.section14OriginalTreeAngularRealization_raw_clocks uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations 1 base parameters) (schedule.atomAt index)
  rw [native] at original
  exact first.trans (clock.trans (second.symm.trans original))

/-- The normalized original retained integral is exactly the explicit
surface expression for every positive diameter and every root phase.
Its displayed right-hand expression admits epsilon=0 while retaining
omega, all original input factors and the entire original clock domain. -/
theorem section14_lintegral_originalTree_normalized_surface
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (z : PhasePoint d)
    (D : Set (Definition73RealAtomTimes (B).data.incidence)) (hD : MeasurableSet D)
    {Q : State → ℝ≥0∞} (hQ : Measurable Q) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon) *
      (∫⁻ state, if state.2 ∈ D then Q state else 0
        ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon (fun _ => z)) =
      ∫⁻ parameters : Fin M.data.incidence.atomCount → Parameters,
        let realized := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
          schedule presentations epsilon M.data.incidence.atomCount le_rfl (fun _ => z) parameters
        realized.2 * (if section14SignedAngularAtomTimes schedule (fun index => (parameters index).1) ∈ D then
          Q (terminalStateMeasurableEquiv schedule (B).wellFormed.linePathWellFormed presentations realized.1.2) else 0)
        ∂Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume) := by
  refine (M.section14_lintegral_originalTree_normalized_wholeDomain uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd he z D hD hQ).trans ?_
  apply lintegral_congr
  intro parameters
  rw [M.section14OriginalTreeAngularRealization_eq_surface uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations he]

end
end Boltzmann.Molecule.LabeledMolecule
