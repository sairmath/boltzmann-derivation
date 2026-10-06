module

public import Boltzmann.Estimates.Section14ActualThreeEndGaussian
public import Boltzmann.Molecule.ActualOneAtomMixedOFixedReadback
public import Boltzmann.Estimates.Prop1217ActualTwoNativeBoundaryMass
public import Boltzmann.Estimates.ActualWholeEndEnergyBalance

/-!
# Actual Two terminals retain the allocated beta/8 factor at coefficient one

The same raw end-Gaussian/clock/contact formula used for normal Three is
consumed at the actual whole-Two terminal. Its three genuine fixed-side
cases derive zero signed end energy on contact, so the factor is bounded
by one and its actual native normalized absolute/signed bound costs one.
Consumer: the Two factors in the complete original (14.29) allocation on
the route to (14.28)/P6.1. Whole mixed source composition remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open ActualOneAtomMixedOFixedSource ActualOneAtomMixedOFixedEvaluation
open ActualCutTreeFinalComponentOrder
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance 900] Fintype.ofFinite

private theorem mixed_energy_zero {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (path : M.LinePathWellFormed) (p : M.Definition73AtomBranchPresentation atom)
    (bottom : ∀ edge, M.IsBottomEnd edge ↔ edge = p.bottomEdgeAtSlot 0 ∨ edge = p.bottomEdgeAtSlot 1)
    (fixed : ∀ edge, edge ∈ M.fixedEndEdges ↔ edge = p.topEdgeAtSlot 0 ∨ edge = p.bottomEdgeAtSlot 1)
    (kind : M.atomKind atom = .O) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (contact : state ∈ p.definition73RegularContactStateSet epsilon) :
    ((∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
      ∑ edge ∈ M.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2) = 0 := by
  have bottoms : M.bottomEndEdges = {p.bottomEdgeAtSlot 0, p.bottomEdgeAtSlot 1} := by
    ext edge
    simpa only [RawIncidence.IsBottomEnd, Finset.mem_insert, Finset.mem_singleton] using bottom edge
  have fixedSet : M.fixedEndEdges = {p.topEdgeAtSlot 0, p.bottomEdgeAtSlot 1} := by
    ext edge
    simpa only [Finset.mem_insert, Finset.mem_singleton] using fixed edge
  have bottomDifferent : p.bottomEdgeAtSlot 0 ≠ p.bottomEdgeAtSlot 1 :=
    fun same => (by decide : (0 : Fin 2) ≠ 1) (p.bottomEdgeAtSlot_injective path same)
  have fixedDifferent := top_zero_ne_bottom_one path p fixed
  have serial : p.outgoingPhasePair state.1 = p.incomingPhasePair state.1 := by
    simpa only [kind, definition73SerialOutput] using contact.2.2
  have first : (state.1 (p.topEdgeAtSlot 0)).2 = (state.1 (p.bottomEdgeAtSlot 0)).2 :=
    congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) serial
  rw [bottoms, fixedSet, Finset.sum_pair bottomDifferent, Finset.sum_pair fixedDifferent, first]
  ring

private theorem measurable_concrete_factor (data : MoleculeData) (tau : PositiveLayerWidth)
    (epsilon beta : ℝ) (atom : data.incidence.Atom)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) {d : ℕ} :
    Measurable (section14ThreeEndGaussianFactor (d := d) data tau epsilon beta atom .bottom p) := by
  unfold section14ThreeEndGaussianFactor
  apply Measurable.ite
  · exact ((measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage
      measurable_snd).inter ((p atom).measurableSet_definition73RegularContactStateSet epsilon)
  · fun_prop
  · exact measurable_const

private theorem concrete_factor_bounds (data : MoleculeData) (tau : PositiveLayerWidth)
    (epsilon beta : ℝ) (atom : data.incidence.Atom)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) {d : ℕ}
    (zeroEnergy : ∀ state : Definition73AllEdgeRealAssociatedVariables d data.incidence,
      (∀ other, state ∈ (p other).definition73RegularContactStateSet epsilon) →
      ((∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
        ∑ edge ∈ data.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2) = 0)
    (only : ∀ other : data.incidence.Atom, other = atom)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    0 ≤ section14ThreeEndGaussianFactor data tau epsilon beta atom .bottom p state ∧
      |section14ThreeEndGaussianFactor data tau epsilon beta atom .bottom p state| ≤ 1 := by
  unfold section14ThreeEndGaussianFactor
  split_ifs with supported
  · rw [zeroEnergy state (fun other => by rw [only other]; exact supported.2),
      mul_zero, Real.exp_zero]
    constructor
    · positivity
    · rw [abs_of_nonneg (div_nonneg zero_le_one (by positivity))]
      apply (div_le_one (by positivity)).mpr
      exact le_add_of_nonneg_right (norm_nonneg _)
  · exact ⟨le_refl _, by norm_num⟩

private theorem normalize_factor_l1 {M : RawIncidence} {d : ℕ}
    (epsilon : ℝ) (positive : 0 < epsilon)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (mu : Measure (Definition73AllEdgeRealAssociatedVariables d M))
    (finite : Integrable Q mu)
    (signed : |definition73AssociatedEpsilonFactor d M epsilon * ∫ state, Q state ∂mu| ≤ 1)
    (nonnegative : ∀ state, 0 ≤ Q state) :
    Integrable Q mu ∧
      |definition73AssociatedEpsilonFactor d M epsilon * ∫ state, Q state ∂mu| ≤ 1 ∧
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, ENNReal.ofReal |Q state| ∂mu) ≤ 1 := by
  refine ⟨finite, signed, ?_⟩
  have integralAbs : (∫ state, |Q state| ∂mu) = ∫ state, Q state ∂mu := by
    apply integral_congr_ae
    exact ae_of_all _ fun state => abs_of_nonneg (nonnegative state)
  have conversion := ofReal_integral_eq_lintegral_ofReal finite.abs
    (ae_of_all _ fun _ => abs_nonneg _)
  rw [integralAbs] at conversion
  have factor : 0 ≤ definition73AssociatedEpsilonFactor d M epsilon := (zpow_pos positive _).le
  rw [← conversion, ← ENNReal.ofReal_mul factor]
  exact ENNReal.ofReal_le_one.mpr ((le_abs_self _).trans signed)

private theorem component_two_end_gaussian_normal (data : MoleculeData) (wf : data.WellFormed)
    (component : data.incidence.MoleculeComponent)
    (shape : (componentRestrictionData data wf {component}).incidence.PieceIsTwo Finset.univ Finset.univ) :
    let target := componentRestrictionData data wf {component}
    let schedule := (ComponentRestrictionConstruction.canonicalRestrictionWellFormed wf {component}).parentAcyclic.definition73AtomLinearization
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ p : target.incidence.Definition73AtomBranchPresentationFamily,
        (∀ (d : ℕ) (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d target.incidence),
          (∀ other, state ∈ (p other).definition73RegularContactStateSet epsilon) →
            ((∑ edge ∈ target.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
              ∑ edge ∈ target.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2) = 0) ∧
        ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
            IsSFiniteKernel source ∧
            (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
                Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
              Measurable T →
                (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                  ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
                  ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
            (∀ fixed, ∀ᵐ state ∂source fixed,
              definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
            ∀ (tau : PositiveLayerWidth) (beta : ℝ),
              let Q := section14ThreeEndGaussianFactor target tau epsilon beta atom .bottom p
              ∀ fixed, Integrable Q (source fixed) ∧
                |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                  ∫ state, Q state ∂source fixed| ≤ 1 ∧
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, ENNReal.ofReal |Q state| ∂source fixed) ≤ 1 := by
  intro target schedule
  let hpath := (ComponentRestrictionConstruction.canonicalRestrictionWellFormed
    wf {component}).linePathWellFormed
  obtain ⟨originalAtom, atoms, atOriginal⟩ := shape
  have onlyAtom (other : target.incidence.Atom) : other = originalAtom := by
    have member : other ∈ (Finset.univ : Finset target.incidence.Atom) := Finset.mem_univ other
    rw [atoms] at member
    exact Finset.mem_singleton.mp member
  have one : target.incidence.atomCount = 1 := by
    have cardinal : Fintype.card target.incidence.Atom = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨originalAtom, onlyAtom⟩
    simpa only [Identity.card] using cardinal
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  have atAtom : target.incidence.PieceIsTwoAt Finset.univ Finset.univ atom := by
    rw [onlyAtom atom]
    exact atOriginal
  rcases ActualElementaryFixedSideExhaustion.canonical_singleton_fixed_sides_exhaustive
      data wf component schedule one atAtom with top | bottom | mixed
  · obtain ⟨p, fixed_shape, facts⟩ :=
      ActualSameSideComponentJointNorm.exists_top_family_joint_law_and_sharp_norm
        data wf component schedule one top
    have energyZero : ∀ (d : ℕ) (epsilon : ℝ)
        (state : Definition73AllEdgeRealAssociatedVariables d target.incidence),
        (∀ other, state ∈ (p other).definition73RegularContactStateSet epsilon) →
        ((∑ edge ∈ target.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
          ∑ edge ∈ target.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2) = 0 := by
      intro d epsilon state contact
      have fixedSet : target.incidence.fixedEndEdges = target.incidence.topEndEdges := by
        ext edge
        exact top edge
      have balance := ActualWholeEndEnergyBalance.sum_topEnd_energy_eq_sum_bottomEnd_energy
        target.incidence hpath p (fun edge => (state.1 edge).2)
        (fun other => ActualRegularLocalEnergy.local_energy_eq_of_regularContact (p other) epsilon state (contact other))
      rw [fixedSet, balance, sub_self]
    refine ⟨one, p, energyZero, ?_⟩
    intro d hd epsilon he
    let chart := OriginalTwoTopFixedPairVolume.fixedTopChart target atom atom p fixed_shape d
    let source := (retainedFixedTopKernel (d := d) schedule hpath p epsilon).comap
      chart chart.measurable
    refine ⟨source, ?_, (facts d epsilon).2.1 hd he, ?_, ?_⟩
    · letI := isSFiniteKernel_retainedFixedTopKernel (d := d) schedule hpath p epsilon
      dsimp only [source]
      infer_instance
    · intro fixed
      change ∀ᵐ state ∂retainedFixedTopKernel schedule hpath p epsilon (chart fixed), _
      filter_upwards [retainedFixedTopKernel_ae_readback schedule hpath p epsilon
        (chart fixed)] with state readback
      apply chart.injective
      change fixedTopReader state = chart fixed
      exact readback
    · intro tau beta Q fixed
      have bounds := concrete_factor_bounds (d := d) target tau epsilon beta atom p (energyZero d epsilon)
        (fun other => (onlyAtom other).trans (onlyAtom atom).symm)
      have result := ActualTwoFixedTopEvaluation.integrable_and_abs_integral_le
        schedule hpath p one top epsilon (chart fixed) Q
        (measurable_concrete_factor (d := d) target tau epsilon beta atom p) 1 (fun state => (bounds state).2)
      exact normalize_factor_l1 epsilon he Q ((retainedFixedTopKernel schedule hpath p epsilon).comap
        chart chart.measurable fixed) result.1 result.2 (fun state => (bounds state).1)
  · obtain ⟨p, fixed_shape, facts⟩ :=
      ActualSameSideComponentJointNorm.exists_bottom_family_joint_law_and_sharp_norm
        data wf component schedule one bottom
    have energyZero : ∀ (d : ℕ) (epsilon : ℝ)
        (state : Definition73AllEdgeRealAssociatedVariables d target.incidence),
        (∀ other, state ∈ (p other).definition73RegularContactStateSet epsilon) →
        ((∑ edge ∈ target.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
          ∑ edge ∈ target.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2) = 0 := by
      intro d epsilon state _contact
      have fixedSet : target.incidence.fixedEndEdges = target.incidence.bottomEndEdges := by
        ext edge
        exact bottom edge
      rw [fixedSet, sub_self]
    refine ⟨one, p, energyZero, ?_⟩
    intro d _hd epsilon _he
    let chart := OutgoingOriginalFixedBottomVolume.fixedBottomChart target atom atom p fixed_shape d
    let source := (retainedFixedBottomKernel (d := d) schedule p epsilon).comap
      chart chart.measurable
    refine ⟨source, ?_, (facts d epsilon).2.1, ?_, ?_⟩
    · letI := isSFiniteKernel_retainedFixedBottomKernel (d := d) schedule p epsilon
      dsimp only [source]
      infer_instance
    · intro fixed
      change ∀ᵐ state ∂retainedFixedBottomKernel schedule p epsilon (chart fixed), _
      filter_upwards [retainedFixedBottomKernel_ae_readback schedule hpath p epsilon
        (chart fixed)] with state readback
      apply chart.injective
      change fixedBottomReader state = chart fixed
      exact readback
    · intro tau beta Q fixed
      have bounds := concrete_factor_bounds (d := d) target tau epsilon beta atom p (energyZero d epsilon)
        (fun other => (onlyAtom other).trans (onlyAtom atom).symm)
      have result := ActualTwoFixedBottomEvaluation.integrable_and_abs_integral_le
        schedule p one bottom epsilon (chart fixed) hpath Q
        (measurable_concrete_factor (d := d) target tau epsilon beta atom p) 1 (fun state => (bounds state).2)
      exact normalize_factor_l1 epsilon _he Q ((retainedFixedBottomKernel schedule p epsilon).comap
        chart chart.measurable fixed) result.1 result.2 (fun state => (bounds state).1)
  · obtain ⟨upper, lower, _kind, upperAtom, lowerAtom, upperSide, lowerSide,
      upperFixed, lowerFixed⟩ := mixed
    obtain ⟨p, bottom_shape, fixed_shape, kind, _upperRead, _lowerRead, facts⟩ :=
      ActualMixedComponentSharpNorm.exists_family_joint_law_and_sharp_norm
        data wf component schedule one atAtom upper lower upperAtom lowerAtom
        upperSide lowerSide upperFixed lowerFixed
    have energyZero : ∀ (d : ℕ) (epsilon : ℝ)
        (state : Definition73AllEdgeRealAssociatedVariables d target.incidence),
        (∀ other, state ∈ (p other).definition73RegularContactStateSet epsilon) →
        ((∑ edge ∈ target.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
          ∑ edge ∈ target.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2) = 0 := by
      intro d epsilon state contact
      exact mixed_energy_zero hpath (p atom) bottom_shape fixed_shape kind epsilon state (contact atom)
    refine ⟨one, p, energyZero, ?_⟩
    intro d _hd epsilon _he
    refine ⟨mixedFixedKernel (d := d) schedule hpath p one bottom_shape fixed_shape epsilon,
      ?_, ?_, ?_, ?_⟩
    · letI := (p atom).isSFiniteKernel_definition73RawAtomStateKernel (d := d) epsilon
      unfold mixedFixedKernel
      infer_instance
    · convert (facts d epsilon).1 using 1; congr!
    · exact ActualOneAtomMixedOFixedReadback.mixedFixedKernel_ae_readback
        schedule hpath p one bottom_shape fixed_shape kind epsilon
    · intro tau beta Q fixed
      have bounds := concrete_factor_bounds (d := d) target tau epsilon beta atom p (energyZero d epsilon)
        (fun other => (onlyAtom other).trans (onlyAtom atom).symm)
      have result := ActualOneAtomMixedOFixedEvaluation.integrable_and_abs_integral_le
        schedule hpath p one bottom_shape fixed_shape kind epsilon fixed Q
        (measurable_concrete_factor (d := d) target tau epsilon beta atom p) 1 (fun state => (bounds state).2)
      exact normalize_factor_l1 epsilon _he Q
        (mixedFixedKernel schedule hpath p one bottom_shape fixed_shape epsilon fixed)
        result.1 result.2 (fun state => (bounds state).1)

/-- Actual complete Two terminals consume the allocated end Gaussian
and original speed denominator on their own native source at cost one. -/
theorem section14_actual_terminal_two_end_gaussian_normal
    {data : MoleculeData} {wf : data.WellFormed} (tree : ActualProfileCutTree.CutTree data wf) :
    ∀ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.PieceIsTwo Finset.univ Finset.univ →
    let target := terminalData tree terminal
    let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ p : target.incidence.Definition73AtomBranchPresentationFamily,
        (∀ (d : ℕ) (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d target.incidence),
          (∀ other, state ∈ (p other).definition73RegularContactStateSet epsilon) →
            ((∑ edge ∈ target.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
              ∑ edge ∈ target.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2) = 0) ∧
        ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
            IsSFiniteKernel source ∧
            (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
                Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
              Measurable T →
                (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                  ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
                  ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
            (∀ fixed, ∀ᵐ state ∂source fixed,
              definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
            ∀ (tau : PositiveLayerWidth) (beta : ℝ),
              let Q := section14ThreeEndGaussianFactor target tau epsilon beta atom .bottom p
              ∀ fixed, Integrable Q (source fixed) ∧
                |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                  ∫ state, Q state ∂source fixed| ≤ 1 ∧
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, ENNReal.ofReal |Q state| ∂source fixed) ≤ 1 := by
  induction tree with
  | leaf data wf =>
      intro terminal shape
      exact component_two_end_gaussian_normal data wf terminal shape
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro terminal
      cases terminal with
      | inl terminal => exact ihFree terminal
      | inr terminal => exact ihFixed terminal

end
end Boltzmann.HardSphere
