module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateWord
public import Boltzmann.Molecule.Definition818ActualTerminalBoundaryMeasurability

/-!
# Measurability of the steps of the ordered terminal integral (node B5)

The current state of a terminal after replacing its own input is the glued
state of the unchanged boundary and the replacement (`currentState_update_self_eq`),
so local factors are measurable in the replacement, and the inner step of a
two-step block is measurable in the outer replacement
(`measurable_pair_inner`).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical MeasureTheory ProbabilityTheory
open Boltzmann.Molecule ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalBoundaryCausality ActualTerminalCoordinateChart ActualCutTreeRegularContact
open Section14SelectedNativeIntegration
open scoped ENNReal

noncomputable section

section Measurable

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ)
  (fixed : Definition73FixedPhaseConfiguration d data.incidence)

/-- The current state after replacing the terminal's own input. -/
theorem currentState_update_self_eq (inputs : Inputs tree d) (t : TerminalComponent tree)
    (state : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence) :
    currentState tree d fixed (update tree d inputs t state) t =
      (definition73GlueFixedPhase d (terminalData tree t).incidence (terminalFixedParameters tree d fixed inputs t)
        (definition73RestrictStarPhase d (terminalData tree t).incidence state.1), state.2) := by
  have sameFixed : terminalFixedParameters tree d fixed (update tree d inputs t state) t =
      terminalFixedParameters tree d fixed inputs t := by
    apply terminalFixedParameters_eq_of_prefix
    intro earlier before
    have different : earlier ≠ t := fun equal => by subst equal; exact lt_irrefl _ before
    exact Function.update_of_ne different _ _
  unfold currentState
  rw [sameFixed]
  simp only [update, Function.update_self]

/-- The current state after replacing a terminal's own input is measurable in
the replacement. -/
theorem measurable_currentState_update (inputs : Inputs tree d) (t : TerminalComponent tree) :
    Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence =>
      currentState tree d fixed (update tree d inputs t state) t) := by
  have equal : (fun state : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence =>
      currentState tree d fixed (update tree d inputs t state) t) =
      fun state => (definition73GlueFixedPhase d (terminalData tree t).incidence
        (terminalFixedParameters tree d fixed inputs t)
        (definition73RestrictStarPhase d (terminalData tree t).incidence state.1), state.2) := by
    funext state
    exact currentState_update_self_eq tree d fixed inputs t state
  rw [equal]
  exact ((measurable_definition73GlueFixedPhase d _ _).comp
    ((measurable_definition73RestrictStarPhase d _).comp measurable_fst)).prodMk measurable_snd

/-- A measurable local factor is measurable in the replacement of its terminal. -/
theorem measurable_localFactor_update (inputs : Inputs tree d) (t : TerminalComponent tree)
    (g : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence → ℝ≥0∞)
    (measurableG : Measurable g) :
    Measurable (fun state => localFactor tree d fixed t g (update tree d inputs t state)) :=
  measurableG.comp (measurable_currentState_update tree d fixed inputs t)

/-- **The inner step of a two-step block is measurable in the outer
replacement.** -/
theorem measurable_pair_inner (inputs : Inputs tree d) (i j : TerminalComponent tree)
    (kernel : Kernel (Definition73FixedPhaseConfiguration d (terminalData tree j).incidence)
      (Definition73AllEdgeRealAssociatedVariables d (terminalData tree j).incidence)) [IsSFiniteKernel kernel]
    (g : Definition73AllEdgeRealAssociatedVariables d (terminalData tree j).incidence → ℝ≥0∞)
    (measurableG : Measurable g) :
    Measurable (fun y : Definition73AllEdgeRealAssociatedVariables d (terminalData tree i).incidence =>
      ∫⁻ y', localFactor tree d fixed j g (update tree d (update tree d inputs i y) j y')
        ∂kernel (terminalFixedParameters tree d fixed (update tree d inputs i y) j)) := by
  have boundary : Measurable (fun y : Definition73AllEdgeRealAssociatedVariables d (terminalData tree i).incidence =>
      terminalFixedParameters tree d fixed (update tree d inputs i y) j) :=
    (ActualTerminalBoundaryMeasurability.measurable_terminalFixedParameters_apply tree d j).comp
      (measurable_const.prodMk (measurable_update_step tree d inputs i))
  have rewritten : ∀ y : Definition73AllEdgeRealAssociatedVariables d (terminalData tree i).incidence,
      (∫⁻ y', localFactor tree d fixed j g (update tree d (update tree d inputs i y) j y')
        ∂kernel (terminalFixedParameters tree d fixed (update tree d inputs i y) j)) =
      ∫⁻ y', g (definition73GlueFixedPhase d (terminalData tree j).incidence
          (terminalFixedParameters tree d fixed (update tree d inputs i y) j)
          (definition73RestrictStarPhase d (terminalData tree j).incidence y'.1), y'.2)
        ∂(kernel.comap _ boundary) y := by
    intro y
    rw [Kernel.comap_apply]
    apply lintegral_congr
    intro y'
    unfold localFactor
    rw [currentState_update_self_eq]
  simp_rw [rewritten]
  have glue : Measurable (fun pair : Definition73AllEdgeRealAssociatedVariables d (terminalData tree i).incidence ×
      Definition73AllEdgeRealAssociatedVariables d (terminalData tree j).incidence =>
      definition73GlueFixedPhase d (terminalData tree j).incidence
        (terminalFixedParameters tree d fixed (update tree d inputs i pair.1) j)
        (definition73RestrictStarPhase d (terminalData tree j).incidence pair.2.1)) := by
    change Measurable (fun pair : Definition73AllEdgeRealAssociatedVariables d (terminalData tree i).incidence ×
      Definition73AllEdgeRealAssociatedVariables d (terminalData tree j).incidence =>
      definition73StarFixedPhaseMeasurableEquiv d (terminalData tree j).incidence
        (definition73RestrictStarPhase d (terminalData tree j).incidence pair.2.1,
          terminalFixedParameters tree d fixed (update tree d inputs i pair.1) j))
    exact (definition73StarFixedPhaseMeasurableEquiv d _).measurable.comp
      (((measurable_definition73RestrictStarPhase d _).comp (measurable_fst.comp measurable_snd)).prodMk
        (boundary.comp measurable_fst))
  exact Measurable.lintegral_kernel_prod_right' (κ := kernel.comap _ boundary)
    (f := fun pair : Definition73AllEdgeRealAssociatedVariables d (terminalData tree i).incidence ×
      Definition73AllEdgeRealAssociatedVariables d (terminalData tree j).incidence =>
      g (definition73GlueFixedPhase d (terminalData tree j).incidence
        (terminalFixedParameters tree d fixed (update tree d inputs i pair.1) j)
        (definition73RestrictStarPhase d (terminalData tree j).incidence pair.2.1), pair.2.2))
    (measurableG.comp (glue.prodMk (measurable_snd.comp measurable_snd)))

end Measurable

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
