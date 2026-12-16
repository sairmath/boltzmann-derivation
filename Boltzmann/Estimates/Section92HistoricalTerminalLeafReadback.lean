module

public import Boltzmann.Molecule.Section14CausalNearEnvelope
public import Boltzmann.Molecule.Definition818ActualComponentProfileDensity
public import Boltzmann.Molecule.ActualRawTerminalFreeDescent

/-!
# The genuine leaf terminal reads its original complete component

The historical B carrier is the canonical singleton component restriction
of its actual free output. This identity connects the existing terminal
reader to that exact restriction on every complete original state. It
reuses the proved component pullback/gluing square, retaining every phase
and signed clock. It introduces neither a source law nor a fixed-fiber AE
premise. The chronological prefix and B carrier will consume this reader.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92HistoricalTerminalLeafReadback

open Classical Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open Section14CausalNearEnvelope ComponentRestrictionConstruction
open MoleculeData.GeneralCutComponents ActualNativeKeptFreeReadback ActualRawTerminalFreeDescent

noncomputable section

/-- At the actual leaf, the original whole-state terminal reader is the
canonical complete-component pullback, pointwise including its clocks. -/
theorem original_leaf_reader_eq_component_pullback
    (data : MoleculeData) (wf : data.WellFormed) (d : ℕ)
    (component : data.incidence.MoleculeComponent)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    originalRead (.leaf data wf) d component state =
      (canonicalComponentRestrictionRealization wf {component}).pullbackAllEdgeRealAssociatedState
        state := by
  let fixed := definition73RestrictFixedPhase d data.incidence state.1
  let input : Definition73RealAssociatedVariables d data.incidence :=
    (definition73RestrictStarPhase d data.incidence state.1, state.2)
  have glue : definition73GlueFixedPhase d data.incidence fixed input.1 = state.1 := by
    exact congrArg Subtype.val
      ((definition73StarPhaseFixedFiberMeasurableEquiv d data.incidence fixed).apply_symm_apply
        ⟨state.1, fun _ => rfl⟩)
  have read := ActualComponentProfileDensity.pullback_glue data wf d fixed input component
  rw [glue] at read
  exact read.symm

/-- At the actual current free leaf, read the same complete component
directly from the original state. The child's fixed coordinates and all
signed clocks come from that state's literal free reader. -/
theorem original_free_leaf_reader_eq_component_pullback
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (fixed : CutTree (generalCutOutputData data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false))
    (d : ℕ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (component : (generalCutOutputData data wf selection true).incidence.MoleculeComponent) :
    let output := generalCutOutputData data wf selection true
    let outputWf := generalCutOutputData_wellFormed data wf selection true
    originalRead (.cut selection (.leaf output outputWf) fixed) d (Sum.inl component) state =
      (canonicalComponentRestrictionRealization outputWf {component}).pullbackAllEdgeRealAssociatedState
        (freeReader data wf selection d state) := by
  intro output outputWf
  have raw := terminalState_inl_raw data wf selection (.leaf output outputWf) fixed d
    state component
  change originalRead (.cut selection (.leaf output outputWf) fixed) d (Sum.inl component)
      state = originalRead (.leaf output outputWf) d component
        (freeReader data wf selection d state) at raw
  rw [original_leaf_reader_eq_component_pullback] at raw
  exact raw

end

end Boltzmann.Estimates.Section92HistoricalTerminalLeafReadback
