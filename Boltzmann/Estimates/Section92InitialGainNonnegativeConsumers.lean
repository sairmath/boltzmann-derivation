module

public import Boltzmann.Estimates.InitialGainActualComponentBound

/-!
# Nonnegative consumption of the existing actual initial-gain shares

Use exactly the component scalar of the existing allocation, once inside
the original nonnegative integral. Bounded nonnegative tests are finite;
the native producer gives their real integrability before conversion.
The Three source is chosen before its test and physical width. The Four
source keeps its inverse epsilon normalization. Their positive scalar
threshold coefficients allow a numerical Delta fixed before epsilon.

These are selected-bottom component branches. They do not manufacture
terminal marks, replace old geometric goodness by gain goodness, or prove
the full legal-word allocation. Those original reader/ledger producers
must supply the actual marked components.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92InitialGainNonnegativeConsumers

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule HardSphere
open InitialGainActualComponentBound
open scoped ENNReal

noncomputable section

private theorem bounded_real_test {X : Type*} {Q : X → ℝ≥0∞} {B : ℝ}
    (nonnegative : 0 ≤ B) (amplitude : ∀ state, Q state ≤ ENNReal.ofReal B) (state : X) :
    |(Q state).toReal| ≤ B := by
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (amplitude state)).trans_eq
    (ENNReal.toReal_ofReal nonnegative)

private theorem scaled_nonnegative_integral {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (Q : X → ℝ≥0∞) (scalar factor bound : ℝ)
    (scalarNonnegative : 0 ≤ scalar) (factorNonnegative : 0 ≤ factor)
    (finite : ∀ state, Q state ≠ ⊤)
    (integrable : Integrable (fun state => scalar * (Q state).toReal) mu)
    (estimate : |factor * ∫ state, scalar * (Q state).toReal ∂mu| ≤ bound) :
    ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal scalar * Q state ∂mu) ≤
      ENNReal.ofReal bound := by
  have same : (fun state => ENNReal.ofReal (scalar * (Q state).toReal)) =
      fun state => ENNReal.ofReal scalar * Q state := by
    funext state
    rw [ENNReal.ofReal_mul scalarNonnegative, ENNReal.ofReal_toReal (finite state)]
  have conversion := ofReal_integral_eq_lintegral_ofReal integrable
    (ae_of_all _ fun _ => mul_nonneg scalarNonnegative ENNReal.toReal_nonneg)
  rw [same] at conversion
  rw [← conversion, ← ENNReal.ofReal_mul factorNonnegative]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans estimate)

/-- The actual selected-bottom Three native source integrates the same
bounded nonnegative test with exactly its original component gain share.
One fixed numerical Delta threshold covers all smaller physical widths. -/
theorem exists_three_initial_gain_nonnegative_bound
    (data : MoleculeData) (wf : data.WellFormed) (gain : InitialGainSet data)
    (component : data.incidence.MoleculeComponent)
    (marked : (InitialGainComponentAllocation.paid gain component).Nonempty)
    (schedule : (componentRestrictionData data wf {component}).incidence.Definition73AtomLinearization)
    (shape : (componentRestrictionData data wf {component}).incidence.PieceIsThree
      Finset.univ Finset.univ) :
    let target := componentRestrictionData data wf {component}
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
                ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
          ∀ (Delta tau : PositiveLayerWidth), (tau.1 : ℝ) ≤ (Delta.1 : ℝ) →
            epsilon ≤ Real.exp (-(max 1
              (2 * (Delta.1 : ℝ) * (collisionSphereMeasure d Set.univ).toReal *
                (euclideanBallVolumeConstant d).toReal))) →
            ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
              (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞),
              Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ state, Q state ≤ ENNReal.ofReal B) →
              (∀ state, Q state ≠ 0 →
                state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                ∀ edge, ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                  ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
              let scalar := InitialGainComponentAllocation.factor gain d epsilon component
              ∀ fixed,
                Integrable (fun state => scalar * (Q state).toReal) (source fixed) ∧
                  ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                    (∫⁻ state, ENNReal.ofReal scalar * Q state ∂source fixed) ≤
                    ENNReal.ofReal (initialLinkFarFactor d epsilon *
                      (B * |Real.log epsilon| ^ (((d : ℝ) + 1) * Cv + 1))) := by
  intro target
  obtain ⟨presentations, factory⟩ := exists_three_native_gain data wf gain component marked schedule shape
  refine ⟨presentations, ?_⟩
  intro d dimension epsilon positive
  obtain ⟨source, finite, joint, estimate⟩ := factory d dimension epsilon positive
  refine ⟨source, finite, joint, ?_⟩
  intro Delta tau width small Cx Cv centers Q measurableQ B nonnegativeB amplitude support scalar
  have physicalSmall : epsilon ≤ Real.exp (-(max 1
      (2 * (tau.1 : ℝ) * (collisionSphereMeasure d Set.univ).toReal *
        (euclideanBallVolumeConstant d).toReal))) :=
    small.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le_max le_rfl (by gcongr))))
  let q := fun state => (Q state).toReal
  have supported (state) (nonzero : q state ≠ 0) :=
    support state (fun zero => nonzero (by simp only [q, zero, ENNReal.toReal_zero]))
  obtain ⟨_measurable, result⟩ := estimate tau physicalSmall Cx Cv centers q
    (ENNReal.measurable_toReal.comp measurableQ) B nonnegativeB
    (bounded_real_test nonnegativeB amplitude) supported
  intro fixed
  refine ⟨(result fixed).1, ?_⟩
  exact scaled_nonnegative_integral (source fixed) Q scalar
    (definition73AssociatedEpsilonFactor d target.incidence epsilon) _
    (InitialGainComponentAllocation.factor_nonneg gain d positive component)
    (zpow_pos positive _).le
    (fun state => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (amplitude state))
    (result fixed).1 (result fixed).2

/-- The selected-bottom Four branch preserves the original inverse
epsilon factor and consumes its gain share once in the true NN integral. -/
theorem exists_four_initial_gain_nonnegative_bound
    (data : MoleculeData) (wf : data.WellFormed) (gain : InitialGainSet data)
    (component : data.incidence.MoleculeComponent)
    (marked : (InitialGainComponentAllocation.paid gain component).Nonempty)
    (schedule : (componentRestrictionData data wf {component}).incidence.Definition73AtomLinearization)
    (shape : (componentRestrictionData data wf {component}).incidence.PieceIsFour
      Finset.univ Finset.univ) :
    let target := componentRestrictionData data wf {component}
    target.incidence.IsFull ∧ target.incidence.atomCount = 1 ∧
      ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
        ∀ (d : ℕ), 0 < d → ∀ (Delta tau : PositiveLayerWidth),
          (tau.1 : ℝ) ≤ (Delta.1 : ℝ) →
          ∀ (epsilon : ℝ), 0 < epsilon →
          epsilon ≤ Real.exp (-(max 1
            (2 * (Delta.1 : ℝ) * (collisionSphereMeasure d Set.univ).toReal *
              (euclideanBallVolumeConstant d).toReal ^ 3))) →
          ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
            (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞),
            Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ state, Q state ≤ ENNReal.ofReal B) →
            (∀ state, Q state ≠ 0 →
              state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
              ∀ edge, ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
            let scalar := InitialGainComponentAllocation.factor gain d epsilon component
            let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
            Integrable (fun state => scalar * (Q state).toReal) source ∧
              ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                (∫⁻ state, ENNReal.ofReal scalar * Q state ∂source) ≤
                ENNReal.ofReal (initialLinkFarFactor d epsilon *
                  ((epsilon ^ (d - 1))⁻¹ * B *
                    |Real.log epsilon| ^ ((d : ℝ) * Cx + (2 * (d : ℝ) + 1) * Cv + 1)) ) := by
  intro target
  obtain ⟨full, one, presentations, estimate⟩ := exists_four_native_gain data wf gain component marked schedule shape
  refine ⟨full, one, presentations, ?_⟩
  intro d dimension Delta tau width epsilon positive small Cx Cv centers Q measurableQ B nonnegativeB amplitude support scalar source
  have physicalSmall : epsilon ≤ Real.exp (-(max 1
      (2 * (tau.1 : ℝ) * (collisionSphereMeasure d Set.univ).toReal *
        (euclideanBallVolumeConstant d).toReal ^ 3))) :=
    small.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le_max le_rfl (by gcongr))))
  let q := fun state => (Q state).toReal
  have supported (state) (nonzero : q state ≠ 0) :=
    support state (fun zero => nonzero (by simp only [q, zero, ENNReal.toReal_zero]))
  have result := estimate d dimension tau epsilon positive physicalSmall Cx Cv centers q
    (ENNReal.measurable_toReal.comp measurableQ) B nonnegativeB
    (bounded_real_test nonnegativeB amplitude) supported
  refine ⟨result.1, ?_⟩
  exact scaled_nonnegative_integral source Q scalar
    (definition73AssociatedEpsilonFactor d target.incidence epsilon) _
    (InitialGainComponentAllocation.factor_nonneg gain d positive component)
    (zpow_pos positive _).le
    (fun state => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (amplitude state))
    result.1 result.2

/-- The marked empty component uses its own ambient source. Its real
essential norm is produced from the bounded NN test; it is never traced
to an unrelated fixed fiber. The original inverse epsilon factor remains. -/
theorem exists_empty_initial_gain_nonnegative_bound
    (data : MoleculeData) (wf : data.WellFormed) (gain : InitialGainSet data)
    (bottom : data.incidence.BottomEnd) (marked : bottom ∈ gain.ends)
    (empty : data.incidence.edgeForm bottom.1 = .emptyEnd)
    (schedule : (componentRestrictionData data wf
      {data.incidence.moleculeComponentOfEdge bottom.1}).incidence.Definition73AtomLinearization) :
    let component := data.incidence.moleculeComponentOfEdge bottom.1
    let target := componentRestrictionData data wf {component}
    let hpath := (ComponentRestrictionConstruction.canonicalRestrictionWellFormed wf {component}).linePathWellFormed
    ∃ full : target.incidence.IsFull,
      ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
        ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
          epsilon ≤ Real.exp (-(max 1 ((euclideanBallVolumeConstant d).toReal ^ 2))) →
          ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
            (Q : Definition73RealAssociatedVariables d target.incidence → ℝ≥0∞),
            Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ input, Q input ≤ ENNReal.ofReal B) →
            (∀ᵐ input ∂definition73RealAssociatedLebesgueVolume d target.incidence,
              Q input ≠ 0 → ∀ star : Definition73StarEdge target.incidence,
                ‖(input.1 star).1 - centers star.1‖ ≤ |Real.log epsilon| ^ Cx ∧
                ‖(input.1 star).2‖ ≤ |Real.log epsilon| ^ Cv) →
            let scalar := InitialGainComponentAllocation.factor gain d epsilon component
            let source := schedule.definition73FullRegularAssociatedMeasure full hpath presentations epsilon
            Integrable (fun input => scalar * (Q input).toReal) source ∧
              schedule.definition73FullRegularAssociatedLIntegral full hpath presentations epsilon
                (fun input => ENNReal.ofReal scalar * Q input) ≤
                ENNReal.ofReal (initialLinkFarFactor d epsilon *
                  ((epsilon ^ (d - 1))⁻¹ * B *
                    |Real.log epsilon| ^ ((d : ℝ) * (Cx + Cv) + 1))) := by
  intro component target hpath
  obtain ⟨full, presentations, estimate⟩ := exists_empty_native_gain data wf gain bottom marked empty schedule
  refine ⟨full, presentations, ?_⟩
  intro d dimension epsilon positive small Cx Cv centers Q measurableQ B nonnegativeB amplitude support scalar source
  let q := fun input => (Q input).toReal
  let ambient := definition73RealAssociatedLebesgueVolume d target.incidence
  have measurable : Measurable q := ENNReal.measurable_toReal.comp measurableQ
  have normBound : ∀ᵐ input ∂ambient, ‖q input‖ ≤ B := ae_of_all _ fun input => by
    simpa only [Real.norm_eq_abs] using bounded_real_test nonnegativeB amplitude input
  have member : MemLp q ∞ ambient :=
    memLp_top_of_bound measurable.stronglyMeasurable.aestronglyMeasurable B normBound
  have normEstimate : lpNorm q ∞ ambient ≤ B := by
    rw [← toReal_eLpNorm, eLpNorm_exponent_top member.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal nonnegativeB (eLpNormEssSup_le_of_ae_bound normBound)
  have realSupport : ∀ᵐ input ∂ambient,
      q input ≠ 0 → ∀ star : Definition73StarEdge target.incidence,
        ‖(input.1 star).1 - centers star.1‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(input.1 star).2‖ ≤ |Real.log epsilon| ^ Cv := by
    filter_upwards [support] with input supported nonzero
    exact supported (fun zero => nonzero (by simp only [q, zero, ENNReal.toReal_zero]))
  have result := estimate d dimension epsilon positive small Cx Cv centers q
    measurable member realSupport
  refine ⟨result.1, ?_⟩
  have scalarNonnegative := InitialGainComponentAllocation.factor_nonneg gain d positive component
  have realEstimate := result.2.trans (show initialLinkFarFactor d epsilon *
      ((epsilon ^ (d - 1))⁻¹ * lpNorm q ∞ ambient *
        |Real.log epsilon| ^ ((d : ℝ) * (Cx + Cv) + 1)) ≤
      initialLinkFarFactor d epsilon * ((epsilon ^ (d - 1))⁻¹ * B *
        |Real.log epsilon| ^ ((d : ℝ) * (Cx + Cv) + 1)) from by
    unfold initialLinkFarFactor
    gcongr
    exact Real.rpow_nonneg positive.le _)
  have conversion := schedule.ofReal_definition73FullRegularAssociatedIntegral full hpath presentations
    positive result.1 (ae_of_all _ fun _ => mul_nonneg scalarNonnegative ENNReal.toReal_nonneg)
  have same : (fun input => ENNReal.ofReal (scalar * q input)) =
      fun input => ENNReal.ofReal scalar * Q input := by
    funext input
    rw [ENNReal.ofReal_mul scalarNonnegative,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (amplitude input))]
  rw [same] at conversion
  rw [← conversion]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans realEstimate)

end

end Boltzmann.Estimates.Section92InitialGainNonnegativeConsumers
