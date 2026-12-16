module

public import Boltzmann.Estimates.OriginalComponentClosedGapPaperBoxProfileOutput
public import Boltzmann.Molecule.Definition818ActualChronologicalMeasure
public import Boltzmann.Molecule.Definition73CanonicalResidualProfile

/-!
# Actual chronological profile execution paired with the closed-gap native output


Locked Remark8.15, Definition8.16/(8.7) and the cut-only part of
Proposition8.18, complete printed73--74, together with Proposition9.3(2),
(9.23)--(9.25) and Definition9.4/Remark9.6, printed78--84.

The existing whole-{33B} theorem chooses its scale and original geometry,
then its SAME selected sharp-input native representative. For ANY actual
cut tree of that target, the independently constructed chronological
kernel has the same common canonical-profile pairing limit. Each leaf
retains all its complete components and its own normalization; the fixed
child receives the actual earlier free output, never an independent tuple.

The literal closed gap event and original strict D remain in the test.
Only continuity of the base and the printed position/velocity boxes are
assumed. Their compact continuous replacement leaves the SAME sharp test
unchanged everywhere. Positive-scale joint L1 follows by indicator
restriction of that compact profile integrand before Fubini. Public actual kernel identities
give the finite-scale equality; the already proved selected profile limit
then supplies the native pairing. No continuity of the selected test,
input L1, source law, finite total mass, leafwise limit or every-fixed
singular profile convergence is assumed. The complement is not assigned
this gain. This is not algorithmic selection, general deletion/splitting,
physical Delta identification or full Proposition8.18 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalClosedGapChronologicalProfilePairing

open Classical MeasureTheory Filter ProbabilityTheory HardSphere
open ActualProfileCutTree ActualComponentRefinedCutTree
open ActualCutTreeFinalComponentOrder ActualTerminalCoordinateChart
open ActualTerminalPrefixKernel ActualTerminalExecutionOrder
open ActualChronologicalMeasure FiniteDependentUpdateIntegral
open FixedProfileFluxKernel ActualCutKernelScaling
open NonfullFixedCoordinateTransfer NonfullJointProfileLimit
open scoped ENNReal Topology

noncomputable section

private theorem chronological_integral_eq_density
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (initialInputs : (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ)
    (measurableQ : Measurable Q) :
    (∫ state, Q ((terminalMeasurableEquiv tree d).symm state.2)
      ∂chronologicalKernel
        (terminalConfigurationKernel tree d presentations epsilon profiles finiteProfiles)
        (terminalExecutionOrder tree) (fixed, initialInputs)) =
      definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ input, Q input *
          (definition73AllEdgeProfileFluxProduct presentations epsilon profiles
            (definition73GlueFixedPhase d data.incidence fixed input.1, input.2)).toReal
          ∂definition73RealAssociatedLebesgueVolume d data.incidence := by
  rw [integral_chronologicalKernel_eq_componentRefinedKernel tree d presentations he
    profiles measurableProfiles finiteProfiles fixed initialInputs Q
    measurableQ.stronglyMeasurable]
  letI := isSFiniteKernel_fixedProfileFluxKernel presentations epsilon profiles finiteProfiles
  have nonnegative : 0 ≤ definition73AssociatedEpsilonFactor d data.incidence epsilon :=
    (zpow_pos he _).le
  rw [componentRefinedKernel_eq_original tree d allC presentations he profiles
    measurableProfiles finiteProfiles, scaledKernel_apply, integral_smul_measure,
    ENNReal.toReal_ofReal nonnegative, smul_eq_mul]
  congr 1
  rw [fixedProfileFluxKernel, Kernel.withDensity_apply _
    (measurable_fixedProfileFluxDensity presentations epsilon profiles measurableProfiles)]
  simp only [Kernel.const_apply]
  have densityMeasurable : Measurable
      (fixedProfileFluxDensity presentations epsilon profiles fixed) := by
    apply (measurable_definition73AllEdgeProfileFluxProduct
      presentations epsilon profiles measurableProfiles).comp
    exact ((definition73StarFixedPhaseMeasurableEquiv d data.incidence).measurable.comp
      (measurable_fst.prodMk measurable_const)).prodMk measurable_snd
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fixedProfileFluxDensity presentations epsilon profiles fixed) densityMeasurable
    (Filter.Eventually.of_forall (fun input => lt_top_iff_ne_top.mpr
      (fixedProfileFluxDensity_ne_top presentations epsilon profiles finiteProfiles fixed input))) Q]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun input => by
    dsimp only [fixedProfileFluxDensity]
    exact mul_comm _ _

/-- ANY actual chronological cut-tree execution retains the SAME selected
closed-gap sharp test and converges jointly to its native bounded output. -/
theorem exists_positive_scale_component_chronological_closed_gap_pairing
    (d : ℕ) (hd : 2 ≤ d) (n0 : CollisionNormal d) (tau : PositiveLayerWidth) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
      ∀ (sourceData : MoleculeData) (wellFormed : sourceData.WellFormed)
        (component : sourceData.incidence.MoleculeComponent)
        (_shape : (componentRestrictionData
          sourceData wellFormed {component}).incidence.PieceIsThirtyThreeB Finset.univ Finset.univ)
        (_allC : (componentRestrictionData sourceData wellFormed {component}).IsCMolecule)
        (_seven : (componentRestrictionData
          sourceData wellFormed {component}).incidence.edgeCount = 7),
      let target := componentRestrictionData sourceData wellFormed {component}
      let targetWellFormed : target.WellFormed :=
        ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
      ∃ F G : target.incidence.Atom, ∃ bond : target.incidence.Edge,
        ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
        ∃ firstSlot secondSlot fixedBottomSlot : Fin 2,
          F ≠ G ∧ (∀ atom : target.incidence.Atom, atom = F ∨ atom = G) ∧
          target.incidence.ParentVia bond F G ∧
          (∀ edge : target.incidence.Edge, target.incidence.edgeForm edge = .bond → edge = bond) ∧
          (presentations F).bottomEdgeAtSlot firstSlot = bond ∧
          (presentations G).topEdgeAtSlot secondSlot = bond ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations F).topEdgeAtSlot 0 ∨
              edge = (presentations G).bottomEdgeAtSlot fixedBottomSlot) ∧
          ∀ (schedule : target.incidence.Definition73AtomLinearization)
            (upsilon : ℝ) (_hupsilon : 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ))) (Cstar : ℝ)
            (centers : target.incidence.Edge → Position d)
            (baseQ : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ)
            (_continuousQ : Continuous baseQ)
            (_support : ∀ state,
              ({state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
                state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator baseQ)
                  state ≠ 0 →
              (∀ edge : target.incidence.Edge,
                ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cstar) ∧
              (∀ edge : target.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar)),
          let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
            state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator baseQ
          let event : Set (Definition73AllEdgeRealAssociatedVariables d target.incidence) :=
            {state | epsilon ^ upsilon ≤ |state.2 F - state.2 G| ∧
              ∀ (atom : target.incidence.Atom) (edge edge' : target.incidence.Edge),
                edge ≠ edge' →
                (∃ side, target.incidence.EdgeAtAtomOnSide atom side edge) →
                (∃ side, target.incidence.EdgeAtAtomOnSide atom side edge') →
                epsilon ^ upsilon ≤ ‖(state.1 edge).2 - (state.1 edge').2‖}
          let selected := event.indicator sharpQ
          let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
          let nativeVolume :=
            (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence))
          let rawAmbient :=
            (volume : Measure (Definition73AllEdgePhaseConfiguration d target.incidence)).prod
              (volume : Measure (Definition73RealAtomTimes target.incidence))
          let reader := fun state : Definition73AllEdgeRealAssociatedVariables d target.incidence =>
            definition73RestrictFixedPhase d target.incidence state.1
          let factor := definition73AssociatedEpsilonFactor d target.incidence epsilon
          let gain := epsilon ^ upsilon * |Real.log epsilon| ^
            (max (2 * ((d - 1 : ℕ) : ℝ) * Cstar + 1)
              (max ((((d - 1 : ℕ) : ℝ) + 2) * Cstar + 1) (4 * Cstar + 1)))
          MemLp sharpQ ∞ rawAmbient ∧
          ∃ representative : Definition73FixedPhaseConfiguration d target.incidence → ℝ,
            Measurable representative ∧
            eLpNorm representative ∞ nativeVolume ≤
              ENNReal.ofReal gain * eLpNorm sharpQ ∞ rawAmbient ∧
            (∀ phi : Definition73FixedPhaseConfiguration d target.incidence → ℝ,
              Measurable phi → Integrable phi nativeVolume →
              Integrable (fun state => selected state * phi (reader state)) source ∧
                Integrable (fun fixed => phi fixed * representative fixed) nativeVolume ∧
                (∫ fixed, phi fixed * representative fixed ∂nativeVolume) =
                  factor * ∫ state, selected state * phi (reader state) ∂source) ∧
            (∀ (tree : CutTree target targetWellFormed)
                (initialInputs : (part : TerminalComponent tree) →
                  Definition73RealAssociatedVariables d (terminalData tree part).incidence)
                (phi : Definition73FixedPhaseConfiguration d target.incidence → ℝ),
              Continuous phi → HasCompactSupport phi →
              let profiles := fun _ : target.incidence.Atom => definition73CanonicalLocalResidualProfile d
              let jointTest := fun input : Definition73RealAssociatedVariables d target.incidence ×
                  Definition73FixedPhaseConfiguration d target.incidence =>
                selected (definition73GlueFixedPhase d target.incidence input.2 input.1.1,
                  input.1.2) * phi input.2
              (∀ scale : ℝ, 0 < scale → Integrable (fun input => jointTest input *
                (definition73AllEdgeProfileFluxProduct presentations epsilon
                  (definition73ScaledLocalResidualProfiles profiles scale)
                  (definition73GlueFixedPhase d target.incidence input.2 input.1.1,
                    input.1.2)).toReal)
                ((definition73RealAssociatedLebesgueVolume d target.incidence).prod nativeVolume)) ∧
              Tendsto (fun scale : ℝ =>
                ∫ originalFixed : Definition73FixedPhaseConfiguration d target.incidence,
                  ∫ state, jointTest ((terminalMeasurableEquiv tree d).symm state.2, originalFixed)
                    ∂chronologicalKernel
                      (terminalConfigurationKernel tree d presentations epsilon
                        (definition73ScaledLocalResidualProfiles profiles scale)
                        (fun _ _ => ENNReal.ofReal_ne_top))
                      (terminalExecutionOrder tree) (originalFixed, initialInputs))
                atTop (𝓝 (∫ fixed, phi fixed * representative fixed ∂nativeVolume))) := by
  obtain ⟨epsilon0, positive, atMostOne, output⟩ :=
    OriginalComponentClosedGapPaperBoxProfileOutput.exists_positive_scale_component_closed_gap_paper_box_profile_output
      d hd n0 tau
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon he small sourceData wellFormed component shape allC seven
  let target := componentRestrictionData sourceData wellFormed {component}
  let targetWellFormed : target.WellFormed :=
    ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
  obtain ⟨F, G, bond, presentations, firstSlot, secondSlot, fixedBottomSlot,
      different, exhaustive, parent, uniqueBond, firstBond, secondBond, fixedCarrier, analytic⟩ :=
    output epsilon he small sourceData wellFormed component shape allC seven
  refine ⟨F, G, bond, presentations, firstSlot, secondSlot, fixedBottomSlot,
    different, exhaustive, parent, uniqueBond, firstBond, secondBond, fixedCarrier, ?_⟩
  intro schedule upsilon hupsilon Cstar centers baseQ continuousQ support
  obtain ⟨sharpMemLp, representative, measurableRepresentative, essential, pairing, profileLimit⟩ :=
    analytic schedule upsilon hupsilon Cstar centers baseQ continuousQ support
  refine ⟨sharpMemLp, representative, measurableRepresentative, essential, pairing, ?_⟩
  intro tree initialInputs phi continuousPhi compactPhi
  let M := target.incidence
  let X := Definition73RealAssociatedVariables d M × Definition73FixedPhaseConfiguration d M
  let chart := nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)
  let homeomorph := nonfullFixedCoordinateHomeomorph (d := d) (M := M)
  let rawD : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}
  obtain ⟨compactBaseQ, continuousCompactQ, compactQ, compactSharpEq⟩ :=
    OriginalSharpCompactExtension.exists_compact_continuous_extension_of_original_phase_box
      d M target.layers tau centers (|Real.log epsilon| ^ Cstar) baseQ continuousQ support
  have sharpEq : rawD.indicator compactBaseQ = rawD.indicator baseQ := compactSharpEq
  let event : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | epsilon ^ upsilon ≤ |state.2 F - state.2 G| ∧
      ∀ (atom : M.Atom) (edge edge' : M.Edge), edge ≠ edge' →
        (∃ side, M.EdgeAtAtomOnSide atom side edge) →
        (∃ side, M.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ upsilon ≤ ‖(state.1 edge).2 - (state.1 edge').2‖}
  let selected := event.indicator (rawD.indicator baseQ)
  let profiles := fun _ : M.Atom => definition73CanonicalLocalResidualProfile d
  let jointTest : X → ℝ := fun input => selected (chart.symm input) * phi input.2
  let baseTest : X → ℝ := fun input => compactBaseQ (chart.symm input) * phi input.2
  let weight : ℝ → X → ℝ := fun scale input =>
    (definition73AllEdgeProfileFluxProduct presentations epsilon
      (definition73ScaledLocalResidualProfiles profiles scale) (chart.symm input)).toReal
  let jointEvent : Set X := chart.symm ⁻¹' (rawD ∩ event)
  have eventClosed : IsClosed event := by
    dsimp only [event]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_le continuous_const (by fun_prop)).inter ?_
    refine isClosed_iInter fun atom => isClosed_iInter fun edge =>
      isClosed_iInter fun edge' => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact isClosed_le continuous_const (by fun_prop)
  have measurableD : MeasurableSet rawD :=
    (measurableSet_definition73RealAssociatedTimeDomain target.layers tau).preimage measurable_snd
  have measurableSelected : Measurable selected :=
    (continuousQ.measurable.indicator measurableD).indicator eventClosed.measurableSet
  have measurableTest : Measurable jointTest :=
    (measurableSelected.comp chart.symm.measurable).mul (continuousPhi.measurable.comp measurable_snd)
  have measurableEvent : MeasurableSet jointEvent :=
    (measurableD.inter eventClosed.measurableSet).preimage chart.symm.measurable
  have continuousBase : Continuous baseTest :=
    (continuousCompactQ.comp continuous_nonfullFixedCoordinateMeasurableEquiv_symm).mul
      (continuousPhi.comp continuous_snd)
  have compactBase : HasCompactSupport baseTest :=
    (compactQ.comp_homeomorph homeomorph.symm).mul_right
  have testEq : jointTest = jointEvent.indicator baseTest := by
    funext input
    change (event.indicator (rawD.indicator baseQ)) (chart.symm input) * phi input.2 = _
    rw [← sharpEq]
    by_cases inTime : chart.symm input ∈ rawD <;>
      by_cases inGap : chart.symm input ∈ event <;>
      simp [jointEvent, baseTest, inTime, inGap]
  have profileMeasurable (scale : ℝ) (atom : M.Atom) :
      Measurable (definition73ScaledLocalResidualProfiles profiles scale atom) := by
    change Measurable (fun residual : Definition73LocalPhaseTimeOutput d =>
      ENNReal.ofReal (scale ^ Module.finrank ℝ (Definition73LocalPhaseTimeOutput d) *
        definition73CanonicalLocalResidualProfile d (scale • residual)))
    exact (continuous_const.mul ((continuous_definition73CanonicalLocalResidualProfile d).comp
      (continuous_const_smul scale))).measurable.ennreal_ofReal
  have jointL1 (scale : ℝ) (positiveScale : 0 < scale) :
      Integrable (fun input => jointTest input * weight scale input)
        ((definition73RealAssociatedLebesgueVolume d M).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d M))) := by
    have baseL1 := integrable_scaledProfileFluxProduct_nonfull_joint
      schedule targetWellFormed.linePathWellFormed presentations he baseTest continuousBase compactBase
      profiles (fun _ => definition73CanonicalLocalResidualProfile_nonneg d)
      (fun _ => integral_definition73CanonicalLocalResidualProfile d) positiveScale
    apply (baseL1.indicator measurableEvent).congr
    exact Filter.Eventually.of_forall fun input => by
      rw [testEq]
      change jointEvent.indicator (fun point => baseTest point * weight scale point) input =
        jointEvent.indicator baseTest input * weight scale input
      by_cases member : input ∈ jointEvent
      · rw [Set.indicator_of_mem member, Set.indicator_of_mem member]
      · rw [Set.indicator_of_notMem member, Set.indicator_of_notMem member, zero_mul]
  refine ⟨jointL1, ?_⟩
  have limit := profileLimit phi continuousPhi compactPhi profiles
    (fun _ => definition73CanonicalLocalResidualProfile_nonneg d)
    (fun _ => hasCompactSupport_definition73CanonicalLocalResidualProfile d)
    (fun _ => integral_definition73CanonicalLocalResidualProfile d)
  apply limit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positiveScale
  letI : SigmaFinite (volume : Measure (Definition73FixedPhaseConfiguration d M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  calc
    _ = definition73AssociatedEpsilonFactor d M epsilon *
        ∫ fixed : Definition73FixedPhaseConfiguration d M,
          ∫ input, jointTest (input, fixed) * weight scale (input, fixed)
            ∂definition73RealAssociatedLebesgueVolume d M :=
      congrArg (fun value : ℝ => definition73AssociatedEpsilonFactor d M epsilon * value)
        (integral_prod_symm _ (jointL1 scale positiveScale))
    _ = ∫ fixed : Definition73FixedPhaseConfiguration d M,
        definition73AssociatedEpsilonFactor d M epsilon *
          ∫ input, jointTest (input, fixed) * weight scale (input, fixed)
            ∂definition73RealAssociatedLebesgueVolume d M :=
      (integral_const_mul (definition73AssociatedEpsilonFactor d M epsilon) _).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun fixed =>
        (chronological_integral_eq_density tree d allC presentations he
          (definition73ScaledLocalResidualProfiles profiles scale) (profileMeasurable scale)
          (fun _ _ => ENNReal.ofReal_ne_top) fixed initialInputs
          (fun input => jointTest (input, fixed))
          (measurableTest.comp (measurable_id.prodMk measurable_const))).symm

end

end Boltzmann.Molecule.OriginalClosedGapChronologicalProfilePairing
