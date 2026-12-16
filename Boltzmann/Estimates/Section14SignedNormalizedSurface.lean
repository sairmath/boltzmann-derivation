module

public import Boltzmann.Estimates.Section14OriginalTreeSurfaceIntegral
public import Boltzmann.Molecule.Section14SurfaceFluxFinite
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Section 14: the original normalized signed retained integral in surface coordinates -/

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
local notation "B" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "State" => Definition73AllEdgeRealAssociatedVariables d
  (MoleculeData.incidence (LabeledMolecule.data (M.section14RootBoundary uniqueRoot connected hasAtom)))
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)
local notation "angularVolume" => Measure.prod (volume : Measure ℝ)
  (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))

/-- The original positive-radius surface identity holds for every
measurable real test, including signed products. The already proved
nonnegative source identity determines the two existing measures;
Bochner transport then gives this identity without an integrability or
source-equality premise. No new measure or kernel is defined. -/
theorem section14_integral_originalTree_normalized_surface
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) (rootPhase : PhasePoint d)
    {Q : State → ℝ} (hQ : Measurable Q) :
    definition73AssociatedEpsilonFactor d (B).data.incidence epsilon *
      (∫ state, Q state ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed
        presentations epsilon (fun _ => rootPhase)) =
    ∫ parameters : Fin M.data.incidence.atomCount → Parameters,
      let realized := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations epsilon M.data.incidence.atomCount le_rfl (fun _ => rootPhase) parameters
      realized.2.toReal * Q (terminalStateMeasurableEquiv schedule (B).wellFormed.linePathWellFormed
        presentations realized.1.2)
      ∂Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume) := by
  let realized := fun parameters : Fin M.data.incidence.atomCount → Parameters =>
    M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon M.data.incidence.atomCount le_rfl (fun _ => rootPhase) parameters
  let state := fun parameters => terminalStateMeasurableEquiv schedule (B).wellFormed.linePathWellFormed
    presentations (realized parameters).1.2
  let μ := Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume)
  let kernel := retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon (fun _ => rootPhase)
  let factor := definition73AssociatedEpsilonFactor d (B).data.incidence epsilon
  have hr : Measurable realized :=
    (M.measurable_section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon M.data.incidence.atomCount le_rfl).comp
      (f := fun parameters => ((fun _ => rootPhase), parameters)) (measurable_const.prodMk measurable_id)
  have hs : Measurable state := (terminalStateMeasurableEquiv schedule
    (B).wellFormed.linePathWellFormed presentations).measurable.comp hr.fst.snd
  have law : ENNReal.ofReal factor • kernel = (μ.withDensity (fun parameters => (realized parameters).2)).map state := by
    apply Measure.ext_of_lintegral
    intro test measurable
    rw [lintegral_smul_measure, lintegral_map measurable hs,
      lintegral_withDensity_eq_lintegral_mul μ hr.snd (g := fun parameters => test (state parameters)) (measurable.comp hs)]
    have actual := M.section14_lintegral_originalTree_normalized_surface uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations hd positive rootPhase Set.univ MeasurableSet.univ measurable
    simpa only [Set.mem_univ, ite_true, smul_eq_mul, Pi.mul_apply] using actual
  have factorNonnegative : 0 ≤ factor := by
    dsimp only [factor, definition73AssociatedEpsilonFactor]
    positivity
  calc
    _ = ∫ point, Q point ∂ENNReal.ofReal factor • kernel := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal factorNonnegative, smul_eq_mul]
    _ = ∫ point, Q point ∂(μ.withDensity (fun parameters => (realized parameters).2)).map state :=
      congrArg (fun measure : Measure State => ∫ point, Q point ∂measure) law
    _ = ∫ parameters, Q (state parameters) ∂μ.withDensity (fun parameters => (realized parameters).2) :=
      integral_map_of_stronglyMeasurable hs hQ.stronglyMeasurable
    _ = _ := by
      simpa only [smul_eq_mul] using integral_withDensity_eq_integral_toReal_smul hr.snd
        (Filter.Eventually.of_forall (fun parameters => lt_top_iff_ne_top.mpr
          (M.section14OriginalTreeSurfaceRealization_flux_ne_top uniqueRoot connected hasAtom allDescendants rhoZero
            schedule presentations epsilon M.data.incidence.atomCount le_rfl (fun _ => rootPhase) parameters)))
        (fun parameters => Q (state parameters))

end
end Boltzmann.Molecule.LabeledMolecule
