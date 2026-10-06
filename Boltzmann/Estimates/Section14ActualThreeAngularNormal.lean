module

public import Boltzmann.Estimates.Section14ThreeBottomAngularNormal
public import Boltzmann.Estimates.Section14ThreeTopAngularNormal
public import Boltzmann.Estimates.Prop1217ActualComponentThreeMeasurableBound
public import Boltzmann.Estimates.Prop1217ActualTerminalThreeMeasurableBound

/-!
# Actual Three native factory retains the event-free angular Gaussian bound

The sole atom, literal fixed side and ordered family are constructed from
its actual shape before dimension/epsilon; its SAME source is chosen before
all tests. Both C/O and both fixed orientations use the already proved
native angular chart. The ordinary coefficient is tau times the original
sphere/Gaussian mass and amplitude. No epsilon threshold or logarithmic
factor is added. Consumer: normal Three after original P9.8 absorption in
(14.28)/P6.1. Whole mixed fixed-spine identification remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open ActualCutTreeFinalComponentOrder
open scoped ENNReal
noncomputable section
attribute [local instance 900] Fintype.ofFinite

/-- Actual component geometry constructs one original native source with
its angular Gaussian normal bound at every boundary. -/
theorem section14_actual_component_three_angular_normal
    (sourceData : MoleculeData) (wellFormed : sourceData.WellFormed)
    (component : sourceData.incidence.MoleculeComponent)
    (schedule :
      (componentRestrictionData sourceData wellFormed {component}).incidence.Definition73AtomLinearization)
    (shape : (componentRestrictionData sourceData wellFormed {component}).incidence.PieceIsThree
      Finset.univ Finset.univ) :
    let target := componentRestrictionData sourceData wellFormed {component}
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ (side : Side) (presentations : target.incidence.Definition73AtomBranchPresentationFamily),
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
        ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
          IsSFiniteKernel source ∧
          (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
              Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
            Measurable T →
              (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
          (∀ fixed, ∀ᵐ state ∂source fixed,
            definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
          ∀ (tau : PositiveLayerWidth) (gamma : ℝ), 0 < gamma →
            ∀ (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
            Measurable Q → ∀ (B : ℝ), 0 ≤ B →
            (∀ state, |Q state| *
              ((1 : ℝ) + ‖(state.1 (match side with
                | .bottom => (presentations atom).bottomEdgeAtSlot 0
                | .top => (presentations atom).topEdgeAtSlot 0)).2 -
                (state.1 (match side with
                | .bottom => (presentations atom).bottomEdgeAtSlot 1
                | .top => (presentations atom).topEdgeAtSlot 1)).2‖) ≤
              B * Real.exp (-gamma * ‖(state.1 (match side with
                | .bottom => (presentations atom).bottomEdgeAtSlot 1
                | .top => (presentations atom).topEdgeAtSlot 1)).2‖ ^ 2)) →
            (∀ state, Q state ≠ 0 →
              state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau) →
            ∀ fixed,
              let coefficient := ENNReal.ofReal B * ENNReal.ofReal (tau.1 : ℝ) *
                Estimates.collisionLocalizationMass gamma d
              Integrable Q (source fixed) ∧
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, ENNReal.ofReal |Q state| ∂source fixed) ≤ coefficient ∧
                |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                  ∫ state, Q state ∂source fixed| ≤ coefficient.toReal := by
  let target := componentRestrictionData sourceData wellFormed {component}
  let hpath : target.incidence.LinePathWellFormed :=
    (ComponentRestrictionConstruction.canonicalRestrictionWellFormed
      wellFormed {component}).linePathWellFormed
  obtain ⟨one, _port, presentations, _atAtom, _fixedForm, _uniqueFixed,
      sides, bottom_shape, top_shape⟩ :=
    ActualSingleFixedComponentPresentation.exists_original_single_fixed_family_and_carriers
      sourceData wellFormed component schedule shape
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  rcases sides with ⟨_side, _portRead, fixed_shape⟩ | ⟨_side, _portRead, fixed_shape⟩
  · refine ⟨one, .top, presentations, ?_⟩
    intro d hd epsilon positive
    letI := isSFiniteKernel_retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
    let chart := ActualSingleFixedNativeChart.fixedTopChart atom presentations fixed_shape d
    refine ⟨(retainedFixedTopKernel (d := d) schedule hpath presentations epsilon).comap
      chart chart.measurable, inferInstance, ?_, ?_, ?_⟩
    · intro T measurableT
      exact ActualSingleFixedNativeChart.lintegral_joint_allFixed_retainedTop_test
        atom presentations fixed_shape schedule hpath hd positive measurableT
    · exact ActualSingleFixedNativeReadback.nativeTopKernel_ae_readback
        atom presentations fixed_shape schedule hpath epsilon
    · intro tau gamma gammaPositive Q measurableQ B nonnegativeB weighted support fixed coefficient
      let timeCenter := (((target.layers.atomLayer atom).1 : ℝ) - 1 / 2) * (tau.1 : ℝ)
      have lower : timeCenter - (tau.1 : ℝ) / 2 =
          (((target.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) := by dsimp only [timeCenter]; ring
      have upper : timeCenter + (tau.1 : ℝ) / 2 =
          ((target.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ) := by dsimp only [timeCenter]; ring
      have originalWindow (state) (nonzero : Q state ≠ 0) :
          state.2 atom ∈ Set.Icc (timeCenter - (tau.1 : ℝ) / 2) (timeCenter + (tau.1 : ℝ) / 2) := by
        have window := (mem_definition73RealAssociatedTimeDomain_iff.mp (support state nonzero)).1 atom
        rw [lower, upper]
        exact ⟨window.1.le, window.2.le⟩
      have facts := Section14ThreeTopAngularNormal.retainedFixedTop_angular_gaussian_normal_bound
        hd schedule hpath presentations one top_shape fixed_shape positive (chart fixed)
        Q measurableQ B timeCenter ((tau.1 : ℝ) / 2) gamma nonnegativeB gammaPositive
        (by simpa only [Fin.cast, Fin.val_zero] using weighted) originalWindow
      have windowMass : volume (Set.Icc (timeCenter - (tau.1 : ℝ) / 2)
          (timeCenter + (tau.1 : ℝ) / 2)) = ENNReal.ofReal (tau.1 : ℝ) := by
        rw [Real.volume_Icc]
        congr 1
        ring
      simp only [windowMass] at facts
      simpa only [Kernel.comap_apply, coefficient] using
        (And.intro facts.2.1 (And.intro facts.1 facts.2.2))
  · refine ⟨one, .bottom, presentations, ?_⟩
    intro d hd epsilon positive
    letI := isSFiniteKernel_retainedFixedBottomKernel (d := d) schedule presentations epsilon
    let chart := ActualSingleFixedNativeChart.fixedBottomChart atom presentations fixed_shape d
    refine ⟨(retainedFixedBottomKernel (d := d) schedule presentations epsilon).comap
      chart chart.measurable, inferInstance, ?_, ?_, ?_⟩
    · intro T measurableT
      exact ActualSingleFixedNativeChart.lintegral_joint_allFixed_retainedBottom_test
        atom presentations fixed_shape schedule hpath epsilon measurableT
    · exact ActualSingleFixedNativeReadback.nativeBottomKernel_ae_readback
        atom presentations fixed_shape schedule hpath epsilon
    · intro tau gamma gammaPositive Q measurableQ B nonnegativeB weighted support fixed coefficient
      let timeCenter := (((target.layers.atomLayer atom).1 : ℝ) - 1 / 2) * (tau.1 : ℝ)
      have lower : timeCenter - (tau.1 : ℝ) / 2 =
          (((target.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) := by dsimp only [timeCenter]; ring
      have upper : timeCenter + (tau.1 : ℝ) / 2 =
          ((target.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ) := by dsimp only [timeCenter]; ring
      have originalWindow (state) (nonzero : Q state ≠ 0) :
          state.2 atom ∈ Set.Icc (timeCenter - (tau.1 : ℝ) / 2) (timeCenter + (tau.1 : ℝ) / 2) := by
        have window := (mem_definition73RealAssociatedTimeDomain_iff.mp (support state nonzero)).1 atom
        rw [lower, upper]
        exact ⟨window.1.le, window.2.le⟩
      have facts := Section14ThreeBottomAngularNormal.retainedFixedBottom_angular_gaussian_normal_bound
        hd schedule hpath presentations one bottom_shape fixed_shape positive (chart fixed)
        Q measurableQ B timeCenter ((tau.1 : ℝ) / 2) gamma nonnegativeB gammaPositive
        (by simpa using weighted) originalWindow
      have windowMass : volume (Set.Icc (timeCenter - (tau.1 : ℝ) / 2)
          (timeCenter + (tau.1 : ℝ) / 2)) = ENNReal.ofReal (tau.1 : ℝ) := by
        rw [Real.volume_Icc]
        congr 1
        ring
      simp only [windowMass] at facts
      simpa only [Kernel.comap_apply, coefficient] using
        (And.intro facts.2.1 (And.intro facts.1 facts.2.2))

/-- The same actual-tree terminal retains this angular normal estimate;
no component is replaced by an independently enumerated model. -/
theorem section14_actual_terminal_three_angular_normal
    {data : MoleculeData} {wf : data.WellFormed} (tree : ActualProfileCutTree.CutTree data wf) :
    ∀ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ →
      let target := terminalData tree terminal
      let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ (side : Side) (presentations : target.incidence.Definition73AtomBranchPresentationFamily),
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
        ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
          IsSFiniteKernel source ∧
          (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
              Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
            Measurable T →
              (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
          (∀ fixed, ∀ᵐ state ∂source fixed,
            definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
          ∀ (tau : PositiveLayerWidth) (gamma : ℝ), 0 < gamma →
            ∀ (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
            Measurable Q → ∀ (B : ℝ), 0 ≤ B →
            (∀ state, |Q state| *
              ((1 : ℝ) + ‖(state.1 (match side with
                | .bottom => (presentations atom).bottomEdgeAtSlot 0
                | .top => (presentations atom).topEdgeAtSlot 0)).2 -
                (state.1 (match side with
                | .bottom => (presentations atom).bottomEdgeAtSlot 1
                | .top => (presentations atom).topEdgeAtSlot 1)).2‖) ≤
              B * Real.exp (-gamma * ‖(state.1 (match side with
                | .bottom => (presentations atom).bottomEdgeAtSlot 1
                | .top => (presentations atom).topEdgeAtSlot 1)).2‖ ^ 2)) →
            (∀ state, Q state ≠ 0 →
              state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau) →
            ∀ fixed,
              let coefficient := ENNReal.ofReal B * ENNReal.ofReal (tau.1 : ℝ) *
                Estimates.collisionLocalizationMass gamma d
              Integrable Q (source fixed) ∧
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, ENNReal.ofReal |Q state| ∂source fixed) ≤ coefficient ∧
                |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                  ∫ state, Q state ∂source fixed| ≤ coefficient.toReal := by
  induction tree with
  | leaf data wellFormed =>
      intro terminal shape
      exact section14_actual_component_three_angular_normal data wellFormed terminal
        (terminalWellFormed (.leaf data wellFormed) terminal).parentAcyclic.definition73AtomLinearization shape
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro terminal shape
      cases terminal with
      | inl value => exact ihFree value shape
      | inr value => exact ihFixed value shape

end
end Boltzmann.HardSphere
