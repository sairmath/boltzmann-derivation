module

public import Boltzmann.Molecule.Cutting.InitialGainComponentAllocation
public import Boltzmann.Estimates.ActualEmptyComponentOwnNormBound
public import Boltzmann.Estimates.Prop1217ActualComponentThreeMeasurableBound
public import Boltzmann.Estimates.Prop1217ActualComponentFourMeasurableBound

/-!
# The selected initial-gain factors on the existing actual component sources

Each scalar below is the exact original-bottom share proved in
`InitialGainComponentAllocation.factor_partition`. The empty, Three and
Four estimates reuse the existing native component source producers. Their
physical carriers, fixed parameters, time/phase support and normalization
remain unchanged. In particular the Four inverse epsilon cost is retained.
No integral estimate or source integrability is added as an assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.InitialGainActualComponentBound

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local instance 900] Fintype.ofFinite

private theorem scale_le_one {epsilon budget : ℝ}
    (small : epsilon ≤ Real.exp (-(max 1 budget))) : epsilon ≤ 1 := by
  apply small.trans
  apply Real.exp_le_one_iff.mpr
  have lower : (1 : ℝ) ≤ max 1 budget := le_max_left _ _
  linarith

/-- A selected original empty end supplies its epsilon gain on its actual
atom-free source, using the same test's original ambient norm. -/
theorem exists_empty_native_gain
    (data : MoleculeData) (wellFormed : data.WellFormed) (gain : InitialGainSet data)
    (bottom : data.incidence.BottomEnd) (marked : bottom ∈ gain.ends)
    (empty : data.incidence.edgeForm bottom.1 = .emptyEnd)
    (schedule : (componentRestrictionData data wellFormed
      {data.incidence.moleculeComponentOfEdge bottom.1}).incidence.Definition73AtomLinearization) :
    let component := data.incidence.moleculeComponentOfEdge bottom.1
    let target := componentRestrictionData data wellFormed {component}
    let hpath := (ComponentRestrictionConstruction.canonicalRestrictionWellFormed
      wellFormed {component}).linePathWellFormed
    ∃ hfull : target.incidence.IsFull,
      ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
        ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
          epsilon ≤ Real.exp (-(max 1
            ((Estimates.euclideanBallVolumeConstant d).toReal ^ 2))) →
          ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
            (Q : Definition73RealAssociatedVariables d target.incidence → ℝ),
            Measurable Q →
            MemLp Q ∞ (definition73RealAssociatedLebesgueVolume d target.incidence) →
            (∀ᵐ input ∂definition73RealAssociatedLebesgueVolume d target.incidence,
              Q input ≠ 0 → ∀ star : Definition73StarEdge target.incidence,
                ‖(input.1 star).1 - centers star.1‖ ≤ |Real.log epsilon| ^ Cx ∧
                ‖(input.1 star).2‖ ≤ |Real.log epsilon| ^ Cv) →
            let scalar := InitialGainComponentAllocation.factor gain d epsilon component
            Integrable (fun input => scalar * Q input)
              (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
            |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon
                (fun input => scalar * Q input)| ≤
              initialLinkFarFactor d epsilon *
                ((epsilon ^ (d - 1))⁻¹ *
                  lpNorm Q ∞ (definition73RealAssociatedLebesgueVolume d target.incidence) *
                  |Real.log epsilon| ^ ((d : ℝ) * (Cx + Cv) + 1)) := by
  intro component target hpath
  obtain ⟨hfull, presentations, _edge, _ambient, bound⟩ :=
    ActualEmptyComponentOwnNormBound.exists_full_family_source_eq_ambient_and_own_norm_bound
      data wellFormed bottom.1 empty schedule
  refine ⟨hfull, presentations, ?_⟩
  intro d hd epsilon he small Cx Cv centers Q hQ hMem support scalar
  have native := bound d hd epsilon he small Cx Cv centers Q hQ hMem support
  have nonnegative : 0 ≤ scalar :=
    InitialGainComponentAllocation.factor_nonneg gain d he component
  have scalarGain : scalar ≤ initialLinkFarFactor d epsilon :=
    InitialGainComponentAllocation.factor_le_gain gain d he (scale_le_one small) component
      (InitialGainComponentAllocation.own_component_nonempty gain marked)
  refine ⟨native.1.const_mul scalar, ?_⟩
  have exactScalar :
      schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon
        (fun input => scalar * Q input) =
      scalar * schedule.definition73FullRegularAssociatedIntegral
        hfull hpath presentations epsilon Q := by
    unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedIntegral
    rw [integral_const_mul]
    ring
  rw [exactScalar, abs_mul, abs_of_nonneg nonnegative]
  exact (mul_le_mul_of_nonneg_left native.2 nonnegative).trans
    (mul_le_mul_of_nonneg_right scalarGain ((abs_nonneg _).trans native.2))

/-- The existing actual Three kernel produces the gain estimate for every
fixed input. Its source and presentations are chosen before the test and
the gain scalar; no arbitrary ambient essential-norm trace is used. -/
theorem exists_three_native_gain
    (data : MoleculeData) (wellFormed : data.WellFormed) (gain : InitialGainSet data)
    (component : data.incidence.MoleculeComponent)
    (marked : (InitialGainComponentAllocation.paid gain component).Nonempty)
    (schedule : (componentRestrictionData data wellFormed {component}).incidence.Definition73AtomLinearization)
    (shape : (componentRestrictionData data wellFormed {component}).incidence.PieceIsThree
      Finset.univ Finset.univ) :
    let target := componentRestrictionData data wellFormed {component}
    ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
        ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
          IsSFiniteKernel source ∧
          (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
              Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
            Measurable T →
              (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                  ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
          ∀ (tau : PositiveLayerWidth),
            epsilon ≤ Real.exp (-(max 1
              (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
                (Estimates.euclideanBallVolumeConstant d).toReal))) →
            ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
              (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
              Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ state, |Q state| ≤ B) →
              (∀ state, Q state ≠ 0 →
                state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                ∀ edge : target.incidence.Edge,
                  ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                  ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
              let scalar := InitialGainComponentAllocation.factor gain d epsilon component
              Measurable (fun fixed => definition73AssociatedEpsilonFactor d target.incidence epsilon *
                ∫ state, scalar * Q state ∂source fixed) ∧
              ∀ fixed, Integrable (fun state => scalar * Q state) (source fixed) ∧
                |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                  ∫ state, scalar * Q state ∂source fixed| ≤
                  initialLinkFarFactor d epsilon *
                    (B * |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv + 1)) := by
  intro target
  obtain ⟨presentations, native⟩ := HardSphere.q1217_actual_component_three_measurable_bound
    data wellFormed component schedule shape
  refine ⟨presentations, ?_⟩
  intro d hd epsilon he
  obtain ⟨source, finite, law, bound⟩ := native d hd epsilon he
  refine ⟨source, finite, law, ?_⟩
  intro tau small Cx Cv centers Q hQ B hB amplitude support scalar
  have nonnegative : 0 ≤ scalar :=
    InitialGainComponentAllocation.factor_nonneg gain d he component
  have scalarGain : scalar ≤ initialLinkFarFactor d epsilon :=
    InitialGainComponentAllocation.factor_le_gain gain d he (scale_le_one small) component marked
  have scaledAmplitude : ∀ state, |scalar * Q state| ≤ scalar * B := by
    intro state
    rw [abs_mul, abs_of_nonneg nonnegative]
    exact mul_le_mul_of_nonneg_left (amplitude state) nonnegative
  have scaledSupport : ∀ state, scalar * Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
      ∀ edge : target.incidence.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv := by
    intro state nonzero
    exact support state (fun zero => nonzero (by rw [zero, mul_zero]))
  obtain ⟨measurable, integrals⟩ := bound tau small Cx Cv centers (fun state => scalar * Q state)
    (measurable_const.mul hQ) (scalar * B) (mul_nonneg nonnegative hB) scaledAmplitude scaledSupport
  refine ⟨measurable, ?_⟩
  intro fixed
  refine ⟨(integrals fixed).1, (integrals fixed).2.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right scalarGain (by positivity)

/-- The actual Four source gets the singleton gain while retaining its
original inverse epsilon power and all original support exponents. -/
theorem exists_four_native_gain
    (data : MoleculeData) (wellFormed : data.WellFormed) (gain : InitialGainSet data)
    (component : data.incidence.MoleculeComponent)
    (marked : (InitialGainComponentAllocation.paid gain component).Nonempty)
    (schedule : (componentRestrictionData data wellFormed {component}).incidence.Definition73AtomLinearization)
    (shape : (componentRestrictionData data wellFormed {component}).incidence.PieceIsFour
      Finset.univ Finset.univ) :
    let target := componentRestrictionData data wellFormed {component}
    target.incidence.IsFull ∧ target.incidence.atomCount = 1 ∧
      ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
        ∀ (d : ℕ), 0 < d → ∀ (tau : PositiveLayerWidth) (epsilon : ℝ), 0 < epsilon →
          epsilon ≤ Real.exp (-(max 1
            (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
              (Estimates.euclideanBallVolumeConstant d).toReal ^ 3))) →
          ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
            (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
            Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ state, |Q state| ≤ B) →
            (∀ state, Q state ≠ 0 →
              state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
              ∀ edge : target.incidence.Edge,
                ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
            let scalar := InitialGainComponentAllocation.factor gain d epsilon component
            Integrable (fun state => scalar * Q state)
              (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ∧
            |definition73AssociatedEpsilonFactor d target.incidence epsilon *
              ∫ state, scalar * Q state
                ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon| ≤
              initialLinkFarFactor d epsilon *
                ((epsilon ^ (d - 1))⁻¹ * B *
                  |Real.log epsilon| ^ ((d : ℝ) * Cx + (2 * (d : ℝ) + 1) * Cv + 1)) := by
  intro target
  obtain ⟨full, one, presentations, native⟩ := HardSphere.q1217_actual_component_four_measurable_bound
    data wellFormed component schedule shape
  refine ⟨full, one, presentations, ?_⟩
  intro d hd tau epsilon he small Cx Cv centers Q hQ B hB amplitude support scalar
  have nonnegative : 0 ≤ scalar :=
    InitialGainComponentAllocation.factor_nonneg gain d he component
  have scalarGain : scalar ≤ initialLinkFarFactor d epsilon :=
    InitialGainComponentAllocation.factor_le_gain gain d he (scale_le_one small) component marked
  have scaledAmplitude : ∀ state, |scalar * Q state| ≤ scalar * B := by
    intro state
    rw [abs_mul, abs_of_nonneg nonnegative]
    exact mul_le_mul_of_nonneg_left (amplitude state) nonnegative
  have scaledSupport : ∀ state, scalar * Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
      ∀ edge : target.incidence.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv := by
    intro state nonzero
    exact support state (fun zero => nonzero (by rw [zero, mul_zero]))
  obtain ⟨integrable, bound⟩ := native d hd tau epsilon he small Cx Cv centers
    (fun state => scalar * Q state) (measurable_const.mul hQ)
    (scalar * B) (mul_nonneg nonnegative hB) scaledAmplitude scaledSupport
  refine ⟨integrable, bound.trans ?_⟩
  calc
    (epsilon ^ (d - 1))⁻¹ * (scalar * B) *
        |Real.log epsilon| ^ ((d : ℝ) * Cx + (2 * (d : ℝ) + 1) * Cv + 1) =
      scalar * ((epsilon ^ (d - 1))⁻¹ * B *
        |Real.log epsilon| ^ ((d : ℝ) * Cx + (2 * (d : ℝ) + 1) * Cv + 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right scalarGain (by positivity)

end
end Boltzmann.Molecule.InitialGainActualComponentBound
