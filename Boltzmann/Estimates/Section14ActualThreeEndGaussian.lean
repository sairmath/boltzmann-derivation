module

public import Boltzmann.Estimates.Section14ActualThreeAngularNormal
public import Boltzmann.Molecule.Section14RegularRelativeSpeed

/-!
# Actual normal Three consumes the allocated signed-end Gaussian

The literal actual component chooses its fixed side and family before
all dimensions, epsilon, beta and tests. On its genuine contact, the
complete bottom-end energy minus ALL fixed-end energy is exactly its
actual partner energy, for both C/O and both fixed orientations. The
concrete contact/clock factor therefore has a native normalized L1 bound
with width beta/8, independent of L. This consumes the pointwise weight
allocated in fixed1185 on the route (14.29) to (14.28)/P6.1. It does not
identify the whole copied mixed-source word with the physical source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open ActualCutTreeFinalComponentOrder
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance 900] Fintype.ofFinite

private abbrev sideEdge {M : RawIncidence} (atom : M.Atom) (side : Side)
    (p : M.Definition73AtomBranchPresentationFamily) (slot : Fin 2) : M.Edge :=
  match side with
  | .bottom => (p atom).bottomEdgeAtSlot slot
  | .top => (p atom).topEdgeAtSlot slot

/-- The allocated beta/8 Gaussian divided by the actual native angular
speed, retaining the original strict clocks and genuine local contact. -/
def section14ThreeEndGaussianFactor (data : MoleculeData) (tau : PositiveLayerWidth)
    (epsilon beta : ℝ) (atom : data.incidence.Atom) (side : Side)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) : ℝ :=
  if state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      state ∈ (p atom).definition73RegularContactStateSet epsilon then
    Real.exp (-(beta / 8) * ((∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
      ∑ edge ∈ data.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2)) /
      ((1 : ℝ) + ‖(state.1 (sideEdge atom side p 0)).2 - (state.1 (sideEdge atom side p 1)).2‖)
  else 0

/-- On its actual clock/contact support, the native factor removes
exactly the ORIGINAL incoming relative-speed amplitude used in P9.8. -/
theorem section14ThreeEndGaussianFactor_mul_original_speed
    (data : MoleculeData) (tau : PositiveLayerWidth) {epsilon : ℝ} (positive : 0 < epsilon)
    (beta : ℝ) (atom : data.incidence.Atom) (side : Side)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (clock : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (contact : state ∈ (p atom).definition73RegularContactStateSet epsilon) :
    section14ThreeEndGaussianFactor data tau epsilon beta atom side p state *
      ((1 : ℝ) + ‖(state.1 ((p atom).bottomEdgeAtSlot 0)).2 -
        (state.1 ((p atom).bottomEdgeAtSlot 1)).2‖) =
      Real.exp (-(beta / 8) * ((∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
        ∑ edge ∈ data.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2)) := by
  unfold section14ThreeEndGaussianFactor
  rw [ite_eq_left ⟨clock, contact⟩]
  cases side <;> dsimp only [sideEdge]
  · exact div_mul_cancel₀ _ (by positivity)
  · rw [section14_relative_speed_eq_of_regularContact (p atom) positive state contact]
    exact div_mul_cancel₀ _ (by positivity)

private theorem measurable_factor (data : MoleculeData) (tau : PositiveLayerWidth)
    (epsilon beta : ℝ) (atom : data.incidence.Atom) (side : Side)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) {d : ℕ} :
    Measurable (section14ThreeEndGaussianFactor (d := d) data tau epsilon beta atom side p) := by
  unfold section14ThreeEndGaussianFactor
  apply Measurable.ite
  · exact ((measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage
      measurable_snd).inter ((p atom).measurableSet_definition73RegularContactStateSet epsilon)
  · fun_prop
  · exact measurable_const

private theorem signed_energy_partner {M : RawIncidence} {d : ℕ}
    (atom : M.Atom) (side : Side) (p : M.Definition73AtomBranchPresentationFamily)
    (path : M.LinePathWellFormed)
    (bottom : ∀ edge, M.IsBottomEnd edge ↔ edge = (p atom).bottomEdgeAtSlot 0 ∨
      edge = (p atom).bottomEdgeAtSlot 1)
    (_top : ∀ edge, M.IsTopEnd edge ↔ edge = (p atom).topEdgeAtSlot 0 ∨
      edge = (p atom).topEdgeAtSlot 1)
    (fixed : ∀ edge, edge ∈ M.fixedEndEdges ↔ edge = sideEdge atom side p 0)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (contact : state ∈ (p atom).definition73RegularContactStateSet epsilon) :
    ((∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
      ∑ edge ∈ M.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2) =
        ‖(state.1 (sideEdge atom side p 1)).2‖ ^ 2 := by
  have bottoms : M.bottomEndEdges = {(p atom).bottomEdgeAtSlot 0, (p atom).bottomEdgeAtSlot 1} := by
    ext edge
    simpa only [M.mem_bottomEndEdges, RawIncidence.IsBottomEnd, Finset.mem_insert, Finset.mem_singleton] using bottom edge
  have fixedSet : M.fixedEndEdges = {sideEdge atom side p 0} := by
    ext edge
    simpa only [Finset.mem_singleton] using fixed edge
  have bottomDifferent : (p atom).bottomEdgeAtSlot 0 ≠ (p atom).bottomEdgeAtSlot 1 :=
    fun equal => (by decide : (0 : Fin 2) ≠ 1) ((p atom).bottomEdgeAtSlot_injective path equal)
  have energy := ActualRegularLocalEnergy.local_energy_eq_of_regularContact (p atom) epsilon state contact
  rw [bottoms, fixedSet, Finset.sum_pair bottomDifferent, Finset.sum_singleton]
  cases side <;> dsimp only [sideEdge] at *
  · ring
  · linarith

private theorem factor_weighted (data : MoleculeData) (tau : PositiveLayerWidth)
    (epsilon beta : ℝ) (atom : data.incidence.Atom) (side : Side)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (path : data.incidence.LinePathWellFormed)
    (bottom : ∀ edge, data.incidence.IsBottomEnd edge ↔ edge = (p atom).bottomEdgeAtSlot 0 ∨
      edge = (p atom).bottomEdgeAtSlot 1)
    (top : ∀ edge, data.incidence.IsTopEnd edge ↔ edge = (p atom).topEdgeAtSlot 0 ∨
      edge = (p atom).topEdgeAtSlot 1)
    (fixed : ∀ edge, edge ∈ data.incidence.fixedEndEdges ↔ edge = sideEdge atom side p 0)
    {d : ℕ} (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    |section14ThreeEndGaussianFactor data tau epsilon beta atom side p state| *
      ((1 : ℝ) + ‖(state.1 (sideEdge atom side p 0)).2 - (state.1 (sideEdge atom side p 1)).2‖) ≤
      Real.exp (-(beta / 8) * ‖(state.1 (sideEdge atom side p 1)).2‖ ^ 2) := by
  unfold section14ThreeEndGaussianFactor
  split_ifs with supported
  · rw [abs_of_nonneg (div_nonneg (Real.exp_nonneg _) (by positivity)),
      div_mul_cancel₀ _ (by positivity),
      signed_energy_partner atom side p path bottom top fixed epsilon state supported.2]
  · simp only [abs_zero, zero_mul]
    exact Real.exp_nonneg _

private theorem factor_support (data : MoleculeData) (tau : PositiveLayerWidth)
    (epsilon beta : ℝ) (atom : data.incidence.Atom) (side : Side)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (nonzero : section14ThreeEndGaussianFactor data tau epsilon beta atom side p state ≠ 0) :
    state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau := by
  by_contra outside
  exact nonzero (by simp only [section14ThreeEndGaussianFactor, outside, false_and, ite_false])

private theorem component_signed_gaussian_normal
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
          ∀ (tau : PositiveLayerWidth) (beta : ℝ), 0 < beta →
            let Q := section14ThreeEndGaussianFactor target tau epsilon beta atom side presentations
            ∀ fixed,
              let coefficient := ENNReal.ofReal (tau.1 : ℝ) *
                Estimates.collisionLocalizationMass (beta / 8) d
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
    · intro tau beta betaPositive Q fixed coefficient
      let gamma := beta / 8
      have gammaPositive : 0 < gamma := by dsimp only [gamma]; positivity
      have measurableQ := measurable_factor (d := d) target tau epsilon beta atom .top presentations
      have weighted := factor_weighted (d := d) target tau epsilon beta atom .top presentations hpath
        bottom_shape top_shape fixed_shape
      have support := factor_support (d := d) target tau epsilon beta atom .top presentations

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
        Q measurableQ 1 timeCenter ((tau.1 : ℝ) / 2) gamma zero_le_one gammaPositive
        (by simpa only [sideEdge, Q, gamma, atom, Fin.cast, Fin.val_zero, one_mul] using weighted) originalWindow
      have windowMass : volume (Set.Icc (timeCenter - (tau.1 : ℝ) / 2)
          (timeCenter + (tau.1 : ℝ) / 2)) = ENNReal.ofReal (tau.1 : ℝ) := by
        rw [Real.volume_Icc]
        congr 1
        ring
      simp only [windowMass, ENNReal.ofReal_one, one_mul] at facts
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
    · intro tau beta betaPositive Q fixed coefficient
      let gamma := beta / 8
      have gammaPositive : 0 < gamma := by dsimp only [gamma]; positivity
      have measurableQ := measurable_factor (d := d) target tau epsilon beta atom .bottom presentations
      have weighted := factor_weighted (d := d) target tau epsilon beta atom .bottom presentations hpath
        bottom_shape top_shape fixed_shape
      have support := factor_support (d := d) target tau epsilon beta atom .bottom presentations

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
        Q measurableQ 1 timeCenter ((tau.1 : ℝ) / 2) gamma zero_le_one gammaPositive
        (by simpa only [sideEdge, Q, gamma, atom, Fin.cast, Fin.val_zero, one_mul] using weighted) originalWindow
      have windowMass : volume (Set.Icc (timeCenter - (tau.1 : ℝ) / 2)
          (timeCenter + (tau.1 : ℝ) / 2)) = ENNReal.ofReal (tau.1 : ℝ) := by
        rw [Real.volume_Icc]
        congr 1
        ring
      simp only [windowMass, ENNReal.ofReal_one, one_mul] at facts
      simpa only [Kernel.comap_apply, coefficient] using
        (And.intro facts.2.1 (And.intro facts.1 facts.2.2))

/-- Every actual normal Three terminal has its own genuine all-fixed
source and a beta/8 signed-end Gaussian bound, with no per-Three L loss. -/
theorem section14_actual_terminal_three_end_gaussian_normal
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
          ∀ (tau : PositiveLayerWidth) (beta : ℝ), 0 < beta →
            let Q := section14ThreeEndGaussianFactor target tau epsilon beta atom side presentations
            ∀ fixed,
              let coefficient := ENNReal.ofReal (tau.1 : ℝ) *
                Estimates.collisionLocalizationMass (beta / 8) d
              Integrable Q (source fixed) ∧
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, ENNReal.ofReal |Q state| ∂source fixed) ≤ coefficient ∧
                |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                  ∫ state, Q state ∂source fixed| ≤ coefficient.toReal := by
  induction tree with
  | leaf data wellFormed =>
      intro terminal shape
      exact component_signed_gaussian_normal data wellFormed terminal
        (terminalWellFormed (.leaf data wellFormed) terminal).parentAcyclic.definition73AtomLinearization shape
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro terminal shape
      cases terminal with
      | inl value => exact ihFree value shape
      | inr value => exact ihFixed value shape

end
end Boltzmann.HardSphere
