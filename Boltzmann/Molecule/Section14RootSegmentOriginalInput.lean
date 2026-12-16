module

public import Boltzmann.Molecule.Section14RootSegmentNativeComparison
public import Boltzmann.Molecule.Section14RootSegmentStar
public import Boltzmann.Molecule.Section14InputTwist

/-!
# Point 4 for the literal original equation-(14.1) input

Apply the proved EVERY-root native measure identity to the original full
Q read through the actual recovery map. The original bottom factors, plus
clock shift and strict domain D remain in that Q; the weaker new parent
domain is never substituted. Both signed and absolute inputs are covered,
and the original sign and integer epsilon normalization are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal
noncomputable section

section
variable {M : RawIncidence} (root : FixedTopEdge M)

theorem measurable_stateRecover (d : ℕ) : Measurable (stateRecover root (d := d)) := by
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro edge
    by_cases split : SplitAt root edge
    · change Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d (incidence root) =>
        if h : SplitAt root edge then state.1 (edgeNaming root (.inr (⟨edge, h⟩, .bottom)))
          else state.1 (edgeNaming root (.inl ⟨edge, h⟩)))
      simp only [dite_eq_left split]
      fun_prop
    · change Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d (incidence root) =>
        if h : SplitAt root edge then state.1 (edgeNaming root (.inr (⟨edge, h⟩, .bottom)))
          else state.1 (edgeNaming root (.inl ⟨edge, h⟩)))
      simp only [dite_eq_right split]
      fun_prop
  · exact measurable_snd

/-- Recovering a copied original state is literal equality everywhere,
without a contact or almost-everywhere premise. -/
theorem stateRecover_stateCopy {d : ℕ} (state : Definition73AllEdgeRealAssociatedVariables d M) :
    stateRecover root (stateCopy root state) = state := by
  apply Prod.ext
  · funext edge
    change (if split : SplitAt root edge then
      phaseCopy root state.1 (edgeNaming root (.inr (⟨edge, split⟩, .bottom)))
      else phaseCopy root state.1 (edgeNaming root (.inl ⟨edge, split⟩))) = state.1 edge
    split_ifs <;> simp only [phaseCopy, Equiv.symm_apply_apply, originalEdge]
  · rfl

end

variable (source : MoleculeData) (root : FixedTopEdge source.incidence)
  (originalSchedule : source.incidence.Definition73AtomLinearization)
  (path : source.incidence.LinePathWellFormed) (acyclic : source.incidence.ParentAcyclic)
  (uniqueFixed : ∀ edge : source.incidence.Edge,
    source.incidence.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
  (original : source.incidence.Definition73AtomBranchPresentationFamily)

include uniqueFixed

/-- The signed original full Q is unchanged by the actual regularization
at every supplied root, with its original strict time indicator retained. -/
theorem integral_original_input {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (fixed : FixedTopPhase d source.incidence) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (measurableG : Measurable g) :
    (∫ state, source.section14InputQ tau g state
      ∂retainedFixedTopKernel originalSchedule path original epsilon fixed) =
    ∫ state, source.section14InputQ tau g (stateRecover root state)
      ∂retainedFixedTopKernel (schedule root originalSchedule)
        (incidence_linePathWellFormed root path acyclic) (presentations root original)
        epsilon (fun _ => fixed root) := by
  rw [retainedFixedTopKernel_nativeComparison root originalSchedule path acyclic uniqueFixed
    original positive fixed]
  have measurableQ : Measurable (fun state => source.section14InputQ tau g (stateRecover root state)) :=
    (source.section14InputQ_measurable tau g measurableG).comp (measurable_stateRecover root d)
  rw [integral_map_of_stronglyMeasurable (measurable_stateCopy root d) measurableQ.stronglyMeasurable]
  simp only [stateRecover_stateCopy]

/-- The absolute full input has the same nonnegative integral, including
zero and infinite values, before any finiteness estimate is established. -/
theorem lintegral_original_absolute_input {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (fixed : FixedTopPhase d source.incidence) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (measurableG : Measurable g) :
    (∫⁻ state, ENNReal.ofReal |source.section14InputQ tau g state|
      ∂retainedFixedTopKernel originalSchedule path original epsilon fixed) =
    ∫⁻ state, ENNReal.ofReal |source.section14InputQ tau g (stateRecover root state)|
      ∂retainedFixedTopKernel (schedule root originalSchedule)
        (incidence_linePathWellFormed root path acyclic) (presentations root original)
        epsilon (fun _ => fixed root) := by
  rw [retainedFixedTopKernel_nativeComparison root originalSchedule path acyclic uniqueFixed
    original positive fixed]
  have measurableQ : Measurable (fun state =>
      ENNReal.ofReal |source.section14InputQ tau g (stateRecover root state)|) :=
    ((source.section14InputQ_measurable tau g measurableG).comp
      (measurable_stateRecover root d)).abs.ennreal_ofReal
  rw [lintegral_map measurableQ (measurable_stateCopy root d)]
  simp only [stateRecover_stateCopy]

/-- The original overlap sign and epsilon prefactor give the same signed
normalized equation-(14.1) integral on the actual regularized native law. -/
theorem signed_normalized_original_input {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (fixed : FixedTopPhase d source.incidence) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (measurableG : Measurable g) :
    (-1 : ℝ) ^ source.incidence.overlapAtoms.card *
      definition73AssociatedEpsilonFactor d source.incidence epsilon *
      (∫ state, source.section14InputQ tau g state
        ∂retainedFixedTopKernel originalSchedule path original epsilon fixed) =
    (-1 : ℝ) ^ (incidence root).overlapAtoms.card *
      definition73AssociatedEpsilonFactor d (incidence root) epsilon *
      (∫ state, source.section14InputQ tau g (stateRecover root state)
        ∂retainedFixedTopKernel (schedule root originalSchedule)
          (incidence_linePathWellFormed root path acyclic) (presentations root original)
          epsilon (fun _ => fixed root)) := by
  rw [epsilonFactor root, integral_original_input source root originalSchedule path acyclic
    uniqueFixed original positive fixed tau g measurableG]
  rfl

end
end Boltzmann.Molecule.Section14RootSegment
