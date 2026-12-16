module

public import Boltzmann.Molecule.Section14RootSegmentOriginalInput
public import Boltzmann.Molecule.Section14SubleadingInputExpansion

/-!
# The original subleading inputs on the actual regularized source

The native retained target measure recovers precisely the original source.
Expand the actual solution-plus-remainder input over its original bottom
subsets and bound its absolute integral by those same mixed inputs on the
regularized molecule. This prepares the actual Section 14.3 cut estimates;
no new source, new bottom subset or new time domain is substituted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal BigOperators
noncomputable section

/-- Literal recovery pushes the actual native target law back to the
original retained source for every supplied fixed-root input. -/
theorem retainedFixedTopKernel_map_recover {M : RawIncidence} {d : ℕ} (root : FixedTopEdge M)
    (originalSchedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic)
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (original : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (fixed : FixedTopPhase d M) :
    (retainedFixedTopKernel (schedule root originalSchedule)
      (incidence_linePathWellFormed root path acyclic) (presentations root original)
      epsilon (fun _ => fixed root)).map (stateRecover root) =
        retainedFixedTopKernel originalSchedule path original epsilon fixed := by
  rw [retainedFixedTopKernel_nativeComparison root originalSchedule path acyclic uniqueFixed
    original positive fixed, Measure.map_map (measurable_stateRecover root d) (measurable_stateCopy root d)]
  have identity : stateRecover root ∘ stateCopy root =
      (id : Definition73AllEdgeRealAssociatedVariables d M → _) := by
    funext state
    exact stateRecover_stateCopy root state
  rw [identity, Measure.map_id]

/-- Each literal original V summand, with the original strict D and clock
shift, is measurable for measurable solution and remainder inputs. -/
theorem measurable_subleadingInputQ {d : ℕ} (data : MoleculeData) (tau : PositiveLayerWidth)
    (f remainder : PhasePoint d → ℝ) (measurableF : Measurable f) (measurableR : Measurable remainder)
    (V : Finset data.incidence.Edge) :
    Measurable (data.section14SubleadingInputQ tau f remainder V) := by
  unfold MoleculeData.section14SubleadingInputQ
  apply Measurable.ite
    ((measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage measurable_snd)
  · apply Measurable.mul
    · apply Finset.measurable_prod
      intro edge _
      exact measurableR.comp (by fun_prop)
    · apply Finset.measurable_prod
      intro edge _
      exact measurableF.comp (by fun_prop)
  · exact measurable_const

/-- The full original absolute input reduces to the finite family of
actual regularized mixed-input integrals, with exactly the original V's. -/
theorem original_input_le_regularized_subleading_sum {d : ℕ} (source : MoleculeData)
    (root : FixedTopEdge source.incidence)
    (originalSchedule : source.incidence.Definition73AtomLinearization)
    (path : source.incidence.LinePathWellFormed) (acyclic : source.incidence.ParentAcyclic)
    (uniqueFixed : ∀ edge : source.incidence.Edge,
      source.incidence.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (original : source.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (fixed : FixedTopPhase d source.incidence)
    (tau : PositiveLayerWidth) (f remainder : PhasePoint d → ℝ)
    (measurableF : Measurable f) (measurableR : Measurable remainder) :
    (∫⁻ state, ENNReal.ofReal |source.section14InputQ tau (fun phase => f phase + remainder phase) state|
      ∂retainedFixedTopKernel originalSchedule path original epsilon fixed) ≤
    ∑ V ∈ source.incidence.bottomEndEdges.powerset,
      ∫⁻ state, ENNReal.ofReal |source.section14SubleadingInputQ tau f remainder V (stateRecover root state)|
        ∂retainedFixedTopKernel (schedule root originalSchedule)
          (incidence_linePathWellFormed root path acyclic) (presentations root original)
          epsilon (fun _ => fixed root) := by
  rw [lintegral_original_absolute_input source root originalSchedule path acyclic uniqueFixed
    original positive fixed tau (fun phase => f phase + remainder phase) (measurableF.add measurableR)]
  calc
    _ ≤ ∫⁻ state, ∑ V ∈ source.incidence.bottomEndEdges.powerset,
        ENNReal.ofReal |source.section14SubleadingInputQ tau f remainder V (stateRecover root state)|
        ∂retainedFixedTopKernel (schedule root originalSchedule)
          (incidence_linePathWellFormed root path acyclic) (presentations root original)
          epsilon (fun _ => fixed root) := by
      apply lintegral_mono
      intro state
      exact (ENNReal.ofReal_le_ofReal
        (source.section14InputQ_abs_le_subleadingInputQ_sum tau f remainder (stateRecover root state))).trans_eq
          (ENNReal.ofReal_sum_of_nonneg (fun V _ => abs_nonneg
            (source.section14SubleadingInputQ tau f remainder V (stateRecover root state))))
    _ = _ := lintegral_finsetSum _ (fun V _ =>
      ((measurable_subleadingInputQ source tau f remainder measurableF measurableR V).comp
        (measurable_stateRecover root d)).abs.ennreal_ofReal)

end
end Boltzmann.Molecule.Section14RootSegment
