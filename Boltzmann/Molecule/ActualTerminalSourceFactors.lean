module

public import Boltzmann.Molecule.ActualTerminalConsumedMask
public import Boltzmann.Molecule.ActualCutTreeRegularContact
public import Boltzmann.Molecule.ActualBothChildSourceFactors

/-!
# Literal terminal factors on the original tree-consumed source

For the cutting induction of Proposition 8.18, translate the actual tree
one cut at a time. The existing causal terminal state retains the original
fixed tuple and gives every fixed descendant the SAME preceding free input.
Original consumed equations give each cut's actual bond diagonal; the
already proved literal residual and incoming-flux identities then transport
arbitrary atom profiles. At a leaf the existing complete-component product
retains every component, including isolated empty edges.

The inherited masked profiles therefore give exactly the original
tree-mask remainder with the SAME joint Q. The final theorem obtains its
equations on the independently defined original chain source's OWN AE set,
before all original fixed parameters, signed clocks and profile choices.
No ambient AE fact is restricted to a singular measure, and no source law,
alignment, measurability, normalization or positivity premise is supplied.
This is a literal factor identity, not the identification of native terminal
contact kernels or a claim of complete Proposition 8.18 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalSourceFactors

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualCutTreeRegularContact ActualComponentProfileDensity
open ActualTreeConsumedMasks ActualTerminalConsumedMask ActualTerminalClassStarSource
open ActualMaskedBranchRemainder MaskedVectorRemainder
open GeneralCutFreeFixedParameters
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.OriginalChainBranchResidual
open scoped ENNReal

noncomputable section

private theorem output_consumedEquations
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool) {d : ℕ}
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed selection d state.1)
    (mask : Finset ((generalCutOutputData data wf selection side).incidence.Atom × Bool))
    (zero : ∀ coordinate ∈ childMaskLift data wf selection side mask,
      branchPrintedResidual presentations epsilon state coordinate = 0) :
    ∀ coordinate ∈ mask,
      branchPrintedResidual
        (generalCutOutputBranchPresentationFamily data wf selection side
          (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
            wf.parentAcyclic selection presentations)) epsilon
        (generalCutOutputState data wf selection side
          (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state))
        coordinate = 0 := by
  intro coordinate member
  have residual :=
    (generalCutOutput_literalPrintedResidual data wf selection side
      (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
        wf.parentAcyclic selection presentations) epsilon
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state)
      coordinate.1).trans
      (generalCutOriginal_literalPrintedResidual wf.linePathWellFormed wf.parentAcyclic
        selection presentations epsilon state diagonal
        (generalCutOutputAtomEquiv data wf selection side coordinate.1).val)
  have lifted := zero
    ((generalCutOutputAtomEquiv data wf selection side coordinate.1).val, coordinate.2)
    (Finset.mem_image.mpr ⟨coordinate, member, rfl⟩)
  simpa only [branchPrintedResidual, residual] using lifted

/-- On the exact consumed equations, the existing causal terminal states
retain all original arbitrary local-profile and printed-flux factors once.
Both subtrees and ALL final complete components are included. -/
theorem terminal_profileFluxProduct_eq_original
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ) :
    ∀ (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
      (epsilon : ℝ)
      (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
      (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
      (input : Definition73RealAssociatedVariables d data.incidence),
      (∀ coordinate ∈ treeConsumedMask tree presentations,
        branchPrintedResidual presentations epsilon
          (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2)
          coordinate = 0) →
      (∏ terminal : TerminalComponent tree,
        definition73AllEdgeProfileFluxProduct
          (terminalPresentations tree presentations terminal) epsilon
          (terminalProfiles tree d profiles terminal)
          (terminalState tree d originalFixed input terminal)) =
        definition73AllEdgeProfileFluxProduct presentations epsilon profiles
          (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2) := by
  induction tree with
  | leaf data wf =>
      intro presentations epsilon profiles originalFixed input _
      calc
        _ = ∏ component : data.incidence.MoleculeComponent,
            definition73AllEdgeProfileFluxProduct
              (componentPresentations data wf presentations component) epsilon
              (componentProfiles data wf profiles component)
              ((ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
                wf {component}).pullbackAllEdgeRealAssociatedState
                (definition73GlueFixedPhase d data.incidence originalFixed input.1,
                  input.2)) := by
          apply Finset.prod_congr
          · exact congrArg
              (fun enumeration : Fintype data.incidence.MoleculeComponent =>
                @Finset.univ data.incidence.MoleculeComponent enumeration)
              (Subsingleton.elim _ _)
          · intro component _
            apply congrArg (definition73AllEdgeProfileFluxProduct
              (componentPresentations data wf presentations component) epsilon
              (componentProfiles data wf profiles component))
            exact (pullback_glue data wf d originalFixed input component).symm
        _ = _ := (profileFluxProduct_eq_prod data wf presentations epsilon profiles
          (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2)).symm
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro presentations epsilon profiles originalFixed input consumed
      let state : Definition73AllEdgeRealAssociatedVariables d data.incidence :=
        (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2)
      let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
        wf.parentAcyclic selection presentations
      let wholeState := generalCutOriginalState wf.linePathWellFormed
        wf.parentAcyclic selection state
      let freePresentations :=
        generalCutOutputBranchPresentationFamily data wf selection true whole
      let fixedPresentations :=
        generalCutOutputBranchPresentationFamily data wf selection false whole
      let freeProfiles := fun atom => profiles
        (generalCutOutputAtomEquiv data wf selection true atom).val
      let fixedProfiles := fun atom => profiles
        (generalCutOutputAtomEquiv data wf selection false atom).val
      let chart := generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input
      let freeFixed := generalCutFreeFixedParameters data wf selection d originalFixed
      let fixedFixed := generalCutOutputFixedParameters data wf selection d false
        (generalCutAnchoredParameters data wf selection d originalFixed chart.1)
      let freeState : Definition73AllEdgeRealAssociatedVariables d
          (generalCutOutputData data wf selection true).incidence :=
        (definition73GlueFixedPhase d
          (generalCutOutputData data wf selection true).incidence freeFixed chart.1.1, chart.1.2)
      let fixedState : Definition73AllEdgeRealAssociatedVariables d
          (generalCutOutputData data wf selection false).incidence :=
        (definition73GlueFixedPhase d
          (generalCutOutputData data wf selection false).incidence fixedFixed chart.2.1, chart.2.2)
      have parentZero : ∀ coordinate ∈
          actualConsumedMask wf.linePathWellFormed presentations selection,
          branchPrintedResidual presentations epsilon state coordinate = 0 := by
        intro coordinate member
        exact consumed coordinate
          (Finset.mem_union_left _ (Finset.mem_union_left _ member))
      have diagonal :=
        (actualConsumedEquations_iff_originalAffectedBondDiagonal wf.linePathWellFormed
          presentations selection epsilon state).mp parentZero
      have readFree : generalCutOutputState data wf selection true wholeState = freeState := by
        change generalCutOutputState data wf selection true
          (generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic selection d
            (definition73GlueFixedPhase d data.incidence originalFixed input.1), input.2) = _
        rw [generalCutAnchoredOutputState_eq_phaseReader data wf selection d originalFixed input true]
        simp only [freeState, freeFixed, chart,
          generalCutOutputParameterizedState, generalCutOutputIntegratedInput,
          generalCutWholeOutputMeasurableEquiv_original,
          generalCutOutputFixedParameters_anchored_free]
      have readFixed : generalCutOutputState data wf selection false wholeState = fixedState := by
        change generalCutOutputState data wf selection false
          (generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic selection d
            (definition73GlueFixedPhase d data.incidence originalFixed input.1), input.2) = _
        rw [generalCutAnchoredOutputState_eq_phaseReader data wf selection d originalFixed input false]
        simp only [fixedState, fixedFixed, chart,
          generalCutOutputParameterizedState, generalCutOutputIntegratedInput,
          generalCutWholeOutputMeasurableEquiv_original]
      have freeZero : ∀ coordinate ∈ treeConsumedMask free freePresentations,
          branchPrintedResidual freePresentations epsilon freeState coordinate = 0 := by
        rw [← readFree]
        apply output_consumedEquations data wf selection true presentations epsilon state diagonal
        intro coordinate member
        exact consumed coordinate
          (Finset.mem_union_left _ (Finset.mem_union_right _ member))
      have fixedZero : ∀ coordinate ∈ treeConsumedMask fixed fixedPresentations,
          branchPrintedResidual fixedPresentations epsilon fixedState coordinate = 0 := by
        rw [← readFixed]
        apply output_consumedEquations data wf selection false presentations epsilon state diagonal
        intro coordinate member
        exact consumed coordinate (Finset.mem_union_right _ member)
      calc
        _ = ∏ terminal : TerminalComponent free ⊕ TerminalComponent fixed,
            definition73AllEdgeProfileFluxProduct
              (terminalPresentations (.cut selection free fixed) presentations terminal) epsilon
              (terminalProfiles (.cut selection free fixed) d profiles terminal)
              (terminalState (.cut selection free fixed) d originalFixed input terminal) := by
          apply Finset.prod_congr
          · exact congrArg
              (fun enumeration : Fintype (TerminalComponent free ⊕ TerminalComponent fixed) =>
                @Finset.univ (TerminalComponent free ⊕ TerminalComponent fixed) enumeration)
              (Subsingleton.elim _ _)
          · intro terminal _
            rfl
        _ = (∏ terminal : TerminalComponent free,
            definition73AllEdgeProfileFluxProduct
              (terminalPresentations free freePresentations terminal) epsilon
              (terminalProfiles free d freeProfiles terminal)
              (terminalState free d freeFixed chart.1 terminal)) *
            (∏ terminal : TerminalComponent fixed,
            definition73AllEdgeProfileFluxProduct
              (terminalPresentations fixed fixedPresentations terminal) epsilon
              (terminalProfiles fixed d fixedProfiles terminal)
              (terminalState fixed d fixedFixed chart.2 terminal)) := by
          rw [Fintype.prod_sum_type]
          apply congrArg₂ (fun left right : ℝ≥0∞ => left * right)
          · apply Finset.prod_congr rfl
            intro terminal _
            change definition73AllEdgeProfileFluxProduct
              (terminalPresentations free freePresentations terminal) epsilon
              (terminalProfiles free d freeProfiles terminal)
              (terminalState (.cut selection free fixed) d originalFixed input
                (Sum.inl terminal)) = _
            rw [terminalState_inl]
          · apply Finset.prod_congr rfl
            intro terminal _
            change definition73AllEdgeProfileFluxProduct
              (terminalPresentations fixed fixedPresentations terminal) epsilon
              (terminalProfiles fixed d fixedProfiles terminal)
              (terminalState (.cut selection free fixed) d originalFixed input
                (Sum.inr terminal)) = _
            rw [terminalState_inr]
        _ = definition73AllEdgeProfileFluxProduct freePresentations epsilon freeProfiles freeState *
            definition73AllEdgeProfileFluxProduct fixedPresentations epsilon fixedProfiles fixedState := by
          rw [ihFree freePresentations epsilon freeProfiles freeFixed chart.1 freeZero,
            ihFixed fixedPresentations epsilon fixedProfiles fixedFixed chart.2 fixedZero]
        _ = definition73AllEdgeProfileFluxProduct whole epsilon profiles wholeState := by
          rw [← readFree, ← readFixed]
          exact generalCutOutputs_profileFluxProduct_mul data wf selection whole epsilon
            profiles wholeState
        _ = _ := generalCutOriginal_profileFluxProduct wf.linePathWellFormed wf.parentAcyclic
          selection presentations epsilon profiles state diagonal

/-- The literal finite product at the existing terminal states, with the
actual recursively inherited two-vector/one-radial profiles. -/
def terminalOutputProduct {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence) : ℝ≥0∞ :=
  ∏ terminal : TerminalComponent tree,
    definition73AllEdgeProfileFluxProduct
      (terminalPresentations tree presentations terminal) epsilon
      (inheritedTerminalProfiles tree d presentations vectors radial terminal)
      (terminalState tree d originalFixed input terminal)

/-- SAME-Q pointwise factorization on actual tree consumption. No profile
regularity, finite-value, dimension, or test-factorization premise is needed. -/
theorem terminalOutputProduct_eq_maskedRemainder
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (consumed : ∀ coordinate ∈ treeConsumedMask tree presentations,
      branchPrintedResidual presentations epsilon
        (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2)
        coordinate = 0) :
    Q (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2) *
        terminalOutputProduct tree d presentations epsilon vectors radial originalFixed input =
      maskedRemainderDensity presentations epsilon (treeConsumedMask tree presentations)
        vectors radial Q
        (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2) := by
  have inherited : inheritedTerminalProfiles tree d presentations vectors radial =
      terminalProfiles tree d
        (maskedResidualProfiles (treeConsumedMask tree presentations) vectors radial) := by
    funext terminal atom point
    exact inheritedTerminalProfiles_eq tree d presentations vectors radial terminal atom point
  unfold terminalOutputProduct
  rw [inherited, terminal_profileFluxProduct_eq_original tree d presentations epsilon
    (maskedResidualProfiles (treeConsumedMask tree presentations) vectors radial)
    originalFixed input consumed]
  rfl

/-- One AE set of the OWN original split-chain STAR source supplies the
literal terminal factorization simultaneously for all original fixed ends,
signed clocks, real diameters, arbitrary local profiles and SAME joint Q. -/
theorem ae_blockMeasure_terminal_output_factors
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∀ᵐ block ∂blockMeasure tree d,
      ∀ fixed : Definition73FixedPhaseConfiguration d data.incidence,
        ∀ epsilon : ℝ, ∀ times : data.incidence.Atom → ℝ,
          ∀ vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞,
            ∀ radial : data.incidence.Atom → ℝ → ℝ≥0∞,
              ∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Q (allEdgeReader tree d fixed block, times) *
          terminalOutputProduct tree d presentations epsilon vectors radial fixed
            (starReader tree d block, times) =
        maskedRemainderDensity presentations epsilon (treeConsumedMask tree presentations)
          vectors radial Q (allEdgeReader tree d fixed block, times) := by
  filter_upwards [ae_blockMeasure_consumedEquations tree d presentations] with block consumed
  intro fixed epsilon times vectors radial Q
  exact terminalOutputProduct_eq_maskedRemainder tree d presentations epsilon vectors radial
    fixed (starReader tree d block, times) Q (consumed fixed epsilon times)

end

end Boltzmann.Molecule.ActualTerminalSourceFactors
