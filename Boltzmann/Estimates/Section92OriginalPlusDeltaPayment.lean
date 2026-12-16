module

public import Boltzmann.Estimates.Section92NormalThreeGaussianSource
public import Boltzmann.Estimates.Section92PlusMagnitudeCompatibility
public import Boltzmann.Estimates.ActualMixedGraphVolumeSupremum
public import Boltzmann.Molecule.ActualMixedCommonScalar
public import Boltzmann.Estimates.ActualEndDyadicGaussian
public import Boltzmann.Estimates.ActualEndDyadicSupremum
public import Boltzmann.Estimates.ActualWholeEndEnergyBalance
public import Boltzmann.Molecule.ActualRegularLocalEnergy
public import Boltzmann.Molecule.Cutting.ToyLayerScheduleTimes
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Fixed numerical width payment on the original physical PLUS source

The physical clock width is tau. A fixed positive Delta bounds tau and
appears only in the numerical cost and epsilon threshold. The exact
projected domain is positively homogeneous; Haar scaling compares its
mass with the reference-width mass, without changing a clock reader,
observable, original link, or integration domain in any source integral.
The common prefactor is chosen at Delta before all physical widths.

The following normal-three machinery retains the existing Selection
scope. It does not assert the missing full legal-word classification rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92OriginalPlusDeltaPayment

open Classical MeasureTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualMixedSelectedSpine ActualMixedSelectedSource
open ActualMixedSelectedTerminalMap ActualNormalThreeAngularChart
open ActualTerminalNamedAngularSource ActualMixedUnweightedTrace
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualMixedGraphClockDomain ActualProjectedClockDomain
open ActualMixedGraphVolumeSupremum ActualMixedCommonScalar
open Section92PlusMagnitudeCompatibility
open ActualEndDyadicGaussian ActualEndDyadicSupremum
open ActualWholeEndEnergyBalance ActualRegularLocalEnergy
open scoped ENNReal BigOperators Pointwise

noncomputable section

private theorem scaled_retained_clock_mem
    {M : RawIncidence} (layers : LayerData M)
    (tau Delta : PositiveLayerWidth) (omitted : Finset M.Atom)
    {retained : ↥((Finset.univ : Finset M.Atom) \ omitted) → ℝ}
    (member : retained ∈ projectedDomain layers Delta omitted) :
    ((tau.1 : ℝ) / (Delta.1 : ℝ)) • retained ∈
      projectedDomain layers tau omitted := by
  obtain ⟨times, windows, parents, restriction⟩ := mem_projectedDomain_iff.mp member
  have tauPositive : 0 < (tau.1 : ℝ) := by exact_mod_cast tau.2
  have deltaPositive : 0 < (Delta.1 : ℝ) := by exact_mod_cast Delta.2
  let ratio : ℝ := (tau.1 : ℝ) / (Delta.1 : ℝ)
  have positive : 0 < ratio := div_pos tauPositive deltaPositive
  have width : ratio * (Delta.1 : ℝ) = (tau.1 : ℝ) :=
    div_mul_cancel₀ _ deltaPositive.ne'
  apply mem_projectedDomain_iff.mpr
  refine ⟨fun atom => ratio * times atom, ?_, ?_, ?_⟩
  · intro atom
    obtain ⟨lower, upper⟩ := windows atom
    constructor
    · calc
        (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) =
            ratio * ((((layers.atomLayer atom).1 : ℝ) - 1) * (Delta.1 : ℝ)) := by
              rw [← width]; ring
        _ < ratio * times atom := mul_lt_mul_of_pos_left lower positive
    · calc
        ratio * times atom < ratio * (((layers.atomLayer atom).1 : ℝ) * (Delta.1 : ℝ)) :=
          mul_lt_mul_of_pos_left upper positive
        _ = ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ) := by rw [← width]; ring
  · intro parent child relation
    exact mul_lt_mul_of_pos_left (parents parent child relation) positive
  · intro atom
    change ratio * times atom.1 = ratio * retained atom
    rw [restriction atom]

/-- Exact positive homogeneity of the actual projected clock domain. The
existential omitted clocks, all strict windows, and parent inequalities
are preserved, including the empty retained coordinate carrier. -/
theorem projectedDomain_eq_scaled_reference
    {M : RawIncidence} (layers : LayerData M)
    (tau Delta : PositiveLayerWidth) (omitted : Finset M.Atom) :
    projectedDomain layers tau omitted =
      ((tau.1 : ℝ) / (Delta.1 : ℝ)) • projectedDomain layers Delta omitted := by
  have tauPositive : 0 < (tau.1 : ℝ) := by exact_mod_cast tau.2
  have deltaPositive : 0 < (Delta.1 : ℝ) := by exact_mod_cast Delta.2
  ext retained
  constructor
  · intro member
    apply Set.mem_smul_set.mpr
    refine ⟨((Delta.1 : ℝ) / (tau.1 : ℝ)) • retained,
      scaled_retained_clock_mem layers Delta tau omitted member, ?_⟩
    rw [smul_smul]
    have inverse : (tau.1 : ℝ) / (Delta.1 : ℝ) *
        ((Delta.1 : ℝ) / (tau.1 : ℝ)) = 1 := by
      field_simp
    rw [inverse, one_smul]
  · intro member
    obtain ⟨reference, referenceMember, same⟩ := Set.mem_smul_set.mp member
    rw [← same]
    exact scaled_retained_clock_mem layers tau Delta omitted referenceMember

/-- Only the numerical clock mass is compared. The actual physical tau
domain is retained on the left. Zero-dimensional Haar mass is handled by
the same exact scaling identity with exponent zero. -/
theorem original_projected_clock_volume_le_reference
    {M : RawIncidence} (layers : LayerData M)
    (tau Delta : PositiveLayerWidth) (widthBound : tau.1 ≤ Delta.1)
    (omitted : Finset M.Atom) :
    volume (projectedDomain layers tau omitted) ≤
      volume (projectedDomain layers Delta omitted) := by
  have tauPositive : 0 < (tau.1 : ℝ) := by exact_mod_cast tau.2
  have deltaPositive : 0 < (Delta.1 : ℝ) := by exact_mod_cast Delta.2
  have ratioNonnegative : 0 ≤ (tau.1 : ℝ) / (Delta.1 : ℝ) :=
    (div_pos tauPositive deltaPositive).le
  have ratioOne : (tau.1 : ℝ) / (Delta.1 : ℝ) ≤ 1 :=
    (div_le_one deltaPositive).mpr (by exact_mod_cast widthBound)
  rw [projectedDomain_eq_scaled_reference layers tau Delta omitted,
    Measure.addHaar_smul_of_nonneg volume ratioNonnegative]
  have factorOne : ENNReal.ofReal
      (((tau.1 : ℝ) / (Delta.1 : ℝ)) ^
        Module.finrank ℝ (↥((Finset.univ : Finset M.Atom) \ omitted) → ℝ)) ≤ 1 := by
    exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ ratioNonnegative ratioOne)
  exact (mul_le_mul' factorOne le_rfl).trans_eq (one_mul _)

/-- Omitting all atom clocks really leaves the normalized zero-dimensional
mass one on every well-formed positive-bottom-layer source. The clock
witness uses the already proved actual acyclic schedule construction. -/
theorem all_omitted_original_clock_volume_eq_one
    (data : MoleculeData) (wf : data.WellFormed)
    (lowest : 1 ≤ data.layers.bounds.ellLo) (tau : PositiveLayerWidth) :
    volume (projectedDomain data.layers tau (Finset.univ : Finset data.incidence.Atom)) = 1 := by
  letI : IsEmpty ↥((Finset.univ : Finset data.incidence.Atom) \ Finset.univ) :=
    ⟨fun atom => (Finset.mem_sdiff.mp atom.2).2 (Finset.mem_univ atom.1)⟩
  let schedule := wf.parentAcyclic.definition73AtomLinearization
  let times := data.layers.toyScheduledLayerTimes schedule tau
  have clockMember := (definition73AtomTimeCoe_mem_realAssociatedTimeDomain_iff
    data.layers tau times).mpr
    (data.layers.toyScheduledLayerTimes_mem_domain schedule tau lowest wf.parentLayersMonotone)
  have fullDomain : projectedDomain data.layers tau (Finset.univ : Finset data.incidence.Atom) =
      Set.univ := by
    apply Set.eq_univ_of_forall
    intro retained
    exact mem_projectedDomain_iff.mpr
      ⟨definition73AtomTimeCoe data.incidence times, clockMember.1, clockMember.2,
        fun atom => isEmptyElim atom⟩
  rw [fullDomain, volume_pi, Measure.pi_empty_univ]

/-- One B precedes all physical widths bounded by Delta. Its Gaussian
source bound and every original projected clock domain use the same B;
the epsilon threshold contains only the fixed reference width. -/
theorem naturalFamily_delta_payment_normal_first_gaussian
    (d layers Gamma : ℕ) (dimension : 2 ≤ d)
    (Delta : PositiveLayerWidth) (Cv : ℝ) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (Gamma : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ)
    let Cstar := max (max 0 Cv + 2) (K + 1)
    let epsilon0 := Real.exp (-max ((Gamma : ℝ) + 2)
      (max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
        (Delta.1 : ℝ)⁻¹)))
    1 ≤ C ∧ 0 ≤ Cstar ∧ 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters), parameters.scaleDimension = d →
        parameters.L = layers → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 →
        ∀ (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule),
          (source.ExactIsFRepresentative (parameters.fParameters ell) ∨
            source.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell)) →
          ∀ (presentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
            (gamma : ℝ), |Real.log parameters.epsilon|⁻¹ ≤ gamma → gamma ≤ 1 →
            ∃ B : ℝ, 1 ≤ B ∧
              (∀ (tau : PositiveLayerWidth), tau.1 ≤ Delta.1 →
                ∀ omitted : Finset source.molecule.data.incidence.Atom,
                  ENNReal.ofReal B * volume (projectedDomain
                    source.molecule.data.layers tau omitted) ≤
                    ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * C * (Delta.1 : ℝ)) ^
                      source.molecule.data.incidence.atomCount * |Real.log parameters.epsilon| ^
                        (Cstar * ((source.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
              ∀ (tree : CutTree source.molecule.data source.molecule.wellFormed)
                (selection : Selection tree) (full : source.molecule.data.IsFull)
                (schedule : source.molecule.data.incidence.Definition73AtomLinearization),
                ∃ (choices : Choices selection) (orientations : Orientations selection),
                  IncomingWitness selection choices orientations ∧
                  ∀ Q : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞,
                    Measurable Q →
                    (∀ state, Q state ≠ 0 → ∀ edge : source.molecule.data.incidence.Edge,
                      ‖(state.1 edge).2‖ ≤ |Real.log parameters.epsilon| ^ Cv) →
                    ENNReal.ofReal (definition73AssociatedEpsilonFactor
                        d source.molecule.data.incidence parameters.epsilon) *
                      (∫⁻ state, Q state * ENNReal.ofReal (Real.exp (-2 * gamma *
                          ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))
                        ∂schedule.definition73ScheduledRegularJointMeasure presentations parameters.epsilon) ≤
                      ∫⁻ omega, ∫⁻ time, ∫⁻ velocity,
                        normalizedUnweightedTracePairing selection choices full d parameters.epsilon
                          ((terminalCoordinates selection d).symm
                            (fun terminal => (time terminal, (omega terminal, velocity terminal))))
                          (fun obs => if (parameterProjection selection d
                              ((terminalCoordinates selection d).symm
                                (fun terminal => (time terminal, (omega terminal, velocity terminal)))),
                              obs.2) ∈ readbackGraph selection choices orientations full
                                d parameters.epsilon presentations
                            then ENNReal.ofReal B * Q obs.2 * ENNReal.ofReal (Real.exp (-gamma *
                              ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(obs.2.1 edge).2‖ ^ 2))
                            else 0)
                        ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
                          (volume : Measure (Velocity d)))
                      ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) => (volume : Measure ℝ))
                    ∂Measure.pi (fun _ : ↥(selectedTerminalComponents selection) =>
                      HardSphere.collisionSphereMeasure d) := by
  have factory := Section92NormalThreeGaussianSource.naturalFamily_fixedWidth_normal_first_gaussian
    d layers Gamma dimension Delta Cv
  dsimp only at factory ⊢
  obtain ⟨constantOne, exponentNonnegative, epsilonPositive, original⟩ := factory
  refine ⟨constantOne, exponentNonnegative, epsilonPositive, ?_⟩
  intro parameters dimensionEq layersEq gammaEq small ell source member presentations gamma
    gammaLower gammaUpper
  obtain ⟨B, bOne, referenceClocks, gaussian⟩ :=
    original parameters dimensionEq layersEq gammaEq small ell source member presentations
      gamma gammaLower gammaUpper
  refine ⟨B, bOne, ?_, gaussian⟩
  intro tau widthBound omitted
  exact (mul_le_mul' le_rfl
    (original_projected_clock_volume_le_reference source.molecule.data.layers tau Delta
      widthBound omitted)).trans (referenceClocks omitted)

/-- Original PLUS Q with exactly one original initial gain, localized at
original end radii, with the paper's
Gaussian compensation. The two-family B pays the whole projected clock domain
once, while the existing mixed C/O Y pays all selected partners jointly. -/
theorem naturalFamily_delta_payment_originalPlus_joint_clock_volume
    (d layers Gamma : ℕ) (dimension : 2 ≤ d)
    (Delta : PositiveLayerWidth) (Cv : ℝ) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (Gamma : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ)
    let Cstar := max (max 0 Cv + 2) (K + 1)
    let epsilon0 := min (Real.exp (-max ((Gamma : ℝ) + 2)
      (max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
        (Delta.1 : ℝ)⁻¹))))
      (Real.exp (-max 3 ((6 * Real.exp (2 * Real.pi)) ^ (9 * d))))
    1 ≤ C ∧ 0 ≤ Cstar ∧ 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters), parameters.scaleDimension = d →
        parameters.L = layers → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 →
        ∀ (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule),
          (source.ExactIsFRepresentative (parameters.fParameters ell) ∨
            source.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell)) →
          ∀ (presentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
            (gamma : ℝ), |Real.log parameters.epsilon|⁻¹ ≤ gamma → gamma ≤ 1 →
            ∃ B : ℝ, 1 ≤ B ∧
              (∀ (tau : PositiveLayerWidth), tau.1 ≤ Delta.1 →
                ∀ omitted : Finset source.molecule.data.incidence.Atom,
                ENNReal.ofReal B * volume (projectedDomain
                  source.molecule.data.layers tau omitted) ≤
                  ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * C * (Delta.1 : ℝ)) ^
                    source.molecule.data.incidence.atomCount * |Real.log parameters.epsilon| ^
                      (Cstar * ((source.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
              ∀ (tau : PositiveLayerWidth), tau.1 ≤ Delta.1 →
              ∀ (tree : CutTree source.molecule.data source.molecule.wellFormed)
                (selection : Selection tree) (full : source.molecule.data.IsFull)
                (schedule : source.molecule.data.incidence.Definition73AtomLinearization),
                ∃ (choices : Choices selection) (orientations : Orientations selection),
                  IncomingWitness selection choices orientations ∧
                  ∀ (_shapes : ∀ terminal : TerminalComponent tree,
                        terminal ∉ selectedTerminalComponents selection →
                        (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
                          (terminalData tree terminal).incidence.atomCount = 0)
                    (lowest : 1 ≤ source.molecule.data.layers.bounds.ellLo)
                    (labels : NormalizedLineLabeling source.molecule.data.incidence)
                    (fA : ApproximateOneParticleDensity d)
                    (initialLinks : AdmissibleInitialLinkFactor (d := d)
                      source.molecule.wellFormed labels parameters.epsilon)
                    (event : Set (Definition73RealAssociatedVariables d source.molecule.data.incidence)),
                    MeasurableSet event →
                    let originalQ := event.indicator (fun input =>
                      ENNReal.ofReal (source.gain.factor d parameters.epsilon) * ENNReal.ofReal
                        (definition73RealTimeZeroExtension
                          (definition73FullProofPlusMagnitudeInput full lowest labels tau fA initialLinks) input))
                    let allEdgeQ := fun raw : Definition73AllEdgeRealAssociatedVariables d
                        source.molecule.data.incidence =>
                      originalQ ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm raw)
                    (∀ state, allEdgeQ state ≠ 0 → ∀ edge : source.molecule.data.incidence.Edge,
                      ‖(state.1 edge).2‖ ≤ |Real.log parameters.epsilon| ^ Cv) →
                    ∀ (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
                    let selected := selectedTerminalComponents selection
                    let radius : Set (Definition73AllEdgeRealAssociatedVariables d
                        source.molecule.data.incidence) :=
                      {state | ∀ edge : ↥source.molecule.data.incidence.endEdges,
                        ‖(state.1 edge.val).2‖ ≤ X edge}
                    let weight := fun state : Definition73AllEdgeRealAssociatedVariables d
                        source.molecule.data.incidence => ENNReal.ofReal (Real.exp (2 * gamma *
                          ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))
                    let J := fun (omega : ↥selected → HardSphere.CollisionNormal d)
                        (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d) =>
                      let theta := (terminalCoordinates selection d).symm
                        (fun terminal => (time terminal, (omega terminal, velocity terminal)))
                      normalizedUnweightedTracePairing selection choices full d parameters.epsilon theta
                        (fun obs => if (parameterProjection selection d theta, obs.2) ∈
                            readbackGraph selection choices orientations full d parameters.epsilon presentations
                          then radius.indicator (fun state => allEdgeQ state * weight state) obs.2 else 0)
                    let Ybound := ENNReal.ofReal
                      (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ source.molecule.data.incidence.atomCount *
                        |Real.log parameters.epsilon| ^
                          ((1 + 8 * (d : ℝ) * max 0 Cv) * ((Finset.univ \ selected).card : ℝ)) *
                        ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d)
                    let clockBound := ENNReal.ofReal
                      (((Real.sqrt gamma)⁻¹ * C * (Delta.1 : ℝ)) ^ source.molecule.data.incidence.atomCount *
                        |Real.log parameters.epsilon| ^
                          (Cstar * ((source.definition71Rho : ℝ) +
                            ((Finset.univ \ selectedOriginalAtoms selection).card : ℝ))))
                    ENNReal.ofReal (definition73AssociatedEpsilonFactor
                        d source.molecule.data.incidence parameters.epsilon) *
                      (∫⁻ state, radius.indicator allEdgeQ state * ENNReal.ofReal (Real.exp (gamma *
                          ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))
                        ∂schedule.definition73ScheduledRegularJointMeasure presentations parameters.epsilon) ≤
                      ∫⁻ omega, Ybound * clockBound * (⨆ time, ⨆ velocity, J omega time velocity)
                        ∂Measure.pi (fun _ : ↥selected => HardSphere.collisionSphereMeasure d) := by
  intro c A C K Cstar epsilon0
  have factory := naturalFamily_delta_payment_normal_first_gaussian
    d layers Gamma dimension Delta Cv
  dsimp only at factory
  obtain ⟨constantOne, exponentNonnegative, epsilonPositive, original⟩ := factory
  refine ⟨constantOne, exponentNonnegative, lt_min epsilonPositive (Real.exp_pos _), ?_⟩
  intro parameters dimensionEq layersEq gammaEq small ell source member presentations gamma
    gammaLower gammaUpper
  obtain ⟨B, bOne, clocks, gaussian⟩ :=
    original parameters dimensionEq layersEq gammaEq (small.trans (min_le_left _ _))
      ell source member presentations gamma gammaLower gammaUpper
  refine ⟨B, bOne, clocks, ?_⟩
  intro tau widthBound tree selection full schedule
  obtain ⟨choices, orientations, incoming, bound⟩ := gaussian tree selection full schedule
  refine ⟨choices, orientations, incoming, ?_⟩
  intro shapes lowest labels fA initialLinks event hevent originalQ allEdgeQ cutoff X radiusOne
    selected radius weight J Ybound clockBound
  let Raw := Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence
  have thresholdSmall : parameters.epsilon ≤
      Real.exp (-max 3 ((6 * Real.exp (2 * Real.pi)) ^ (9 * d))) :=
    small.trans (min_le_right _ _)
  have logBound := Real.log_le_log parameters.epsilon_positive thresholdSmall
  rw [Real.log_exp] at logBound
  have logLower : max 3 ((6 * Real.exp (2 * Real.pi)) ^ (9 * d)) ≤
      -Real.log parameters.epsilon := by linarith
  have large : 3 ≤ |Real.log parameters.epsilon| :=
    (le_max_left _ _).trans (logLower.trans (neg_le_abs _))
  have logThreshold : (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ |Real.log parameters.epsilon| :=
    (le_max_right _ _).trans (logLower.trans (neg_le_abs _))
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  have hOriginal : Measurable originalQ :=
    (measurable_const.mul (ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullProofPlusMagnitudeInput full lowest labels tau fA initialLinks)))).indicator hevent
  have hQ : Measurable allEdgeQ := hOriginal.comp chart.symm.measurable
  have hRadius : MeasurableSet radius := by
    simp only [radius, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro edge
    exact measurableSet_le (by fun_prop) measurable_const
  let E : Raw → ℝ := fun state =>
    ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2
  have hE : Measurable E := by
    change Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence =>
        ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)
    apply Finset.measurable_sum
    intro edge _
    fun_prop
  let sourceTest : Raw → ℝ≥0∞ := fun state => radius.indicator allEdgeQ state *
    ENNReal.ofReal (Real.exp (3 * gamma * E state))
  have hTest : Measurable sourceTest := (hQ.indicator hRadius).mul
    (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul hE)))
  have localizedSupport (state : Raw) (nonzero : sourceTest state ≠ 0) :
      allEdgeQ state ≠ 0 := by
    intro zero
    apply nonzero
    simp only [sourceTest, Set.indicator_apply, zero, ite_self, zero_mul]
  have sourceBound := bound sourceTest hTest
    (fun state nonzero => cutoff state (localizedSupport state nonzero))
  have sourceCancel (state : Raw) : sourceTest state *
      ENNReal.ofReal (Real.exp (-2 * gamma * E state)) =
      radius.indicator allEdgeQ state * ENNReal.ofReal (Real.exp (gamma * E state)) := by
    have exponent : 3 * gamma * E state + -2 * gamma * E state = gamma * E state := by ring
    dsimp only [sourceTest]
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, exponent]
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor
    d source.molecule.data.incidence parameters.epsilon) *
      (∫⁻ state, sourceTest state * ENNReal.ofReal (Real.exp (-2 * gamma * E state))
        ∂schedule.definition73ScheduledRegularJointMeasure presentations parameters.epsilon) ≤ _ at sourceBound
  rw [lintegral_congr sourceCancel] at sourceBound
  apply sourceBound.trans
  apply lintegral_mono
  intro omega
  let JB := fun (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d) =>
    let theta := (terminalCoordinates selection d).symm
      (fun terminal => (time terminal, (omega terminal, velocity terminal)))
    normalizedUnweightedTracePairing selection choices full d parameters.epsilon theta
      (fun obs => if (parameterProjection selection d theta, obs.2) ∈
          readbackGraph selection choices orientations full d parameters.epsilon presentations
        then ENNReal.ofReal B * radius.indicator
          (fun state => allEdgeQ state * weight state) obs.2 else 0)
  have traceEq (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d) :
      normalizedUnweightedTracePairing selection choices full d parameters.epsilon
        ((terminalCoordinates selection d).symm
          (fun terminal => (time terminal, (omega terminal, velocity terminal))))
        (fun obs => if (parameterProjection selection d
            ((terminalCoordinates selection d).symm
              (fun terminal => (time terminal, (omega terminal, velocity terminal)))), obs.2) ∈
              readbackGraph selection choices orientations full d parameters.epsilon presentations
          then ENNReal.ofReal B * sourceTest obs.2 *
            ENNReal.ofReal (Real.exp (-gamma * E obs.2)) else 0) =
        JB time velocity := by
    apply congrArg (normalizedUnweightedTracePairing selection choices full d parameters.epsilon _)
    funext obs
    split_ifs
    · have exponent : 3 * gamma * E obs.2 + -gamma * E obs.2 =
          2 * gamma * E obs.2 := by ring
      dsimp only [sourceTest]
      rw [← mul_assoc (ENNReal.ofReal B),
        mul_assoc (ENNReal.ofReal B * radius.indicator allEdgeQ obs.2),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, exponent]
      by_cases inside : obs.2 ∈ radius
      · simp only [Set.indicator_of_mem inside]
        exact mul_assoc _ _ _
      · simp only [Set.indicator_of_notMem inside, mul_zero, zero_mul]
    · rfl
  let timeMeasure := Measure.pi (fun _ : ↥selected => (volume : Measure ℝ))
  let partnerMeasure := Measure.pi (fun _ : ↥selected => (volume : Measure (Velocity d)))
  change (∫⁻ time, ∫⁻ velocity, _ ∂partnerMeasure ∂timeMeasure) ≤ _
  have integralEq : (∫⁻ time, ∫⁻ velocity,
      normalizedUnweightedTracePairing selection choices full d parameters.epsilon
        ((terminalCoordinates selection d).symm
          (fun terminal => (time terminal, (omega terminal, velocity terminal))))
        (fun obs => if (parameterProjection selection d
            ((terminalCoordinates selection d).symm
              (fun terminal => (time terminal, (omega terminal, velocity terminal)))), obs.2) ∈
              readbackGraph selection choices orientations full d parameters.epsilon presentations
          then ENNReal.ofReal B * sourceTest obs.2 *
            ENNReal.ofReal (Real.exp (-gamma * E obs.2)) else 0)
      ∂partnerMeasure ∂timeMeasure) =
      ∫⁻ time, ∫⁻ velocity, JB time velocity ∂partnerMeasure ∂timeMeasure :=
    lintegral_congr (fun time => lintegral_congr (traceEq time))
  rw [integralEq]
  obtain ⟨Y, _measurableY, _volumeY, volumeBound⟩ :=
    exists_literal_graph_le_volume_sup selection choices orientations incoming full
      d omega Cv |Real.log parameters.epsilon| large logThreshold shapes X radiusOne
  let gainFactor := ENNReal.ofReal (source.gain.factor d parameters.epsilon)
  let baseOriginal := event.indicator (fun input => ENNReal.ofReal
    (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input full lowest labels tau
        (literalDensityForPlus fA) initialLinks) input))
  let baseQ := fun raw : Raw => baseOriginal (chart.symm raw)
  have sameScalar (state : Raw) : allEdgeQ state = gainFactor * baseQ state := by
    dsimp only [allEdgeQ, originalQ, baseQ, baseOriginal, gainFactor, chart]
    by_cases belongs : (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm state ∈ event
    · simp only [Set.indicator_of_mem belongs,
        realTimeFullLiteralInput_eq_originalPlusMagnitude]
    · simp only [Set.indicator_of_notMem belongs, mul_zero]
  have gainNonzero : gainFactor ≠ 0 := by
    exact (ENNReal.ofReal_pos.mpr
      (source.gain.factor_pos d parameters.epsilon_positive)).ne'
  have baseCutoff (state : Raw) (nonzero : baseQ state ≠ 0) :
      ∀ edge : source.molecule.data.incidence.Edge,
        ‖(state.1 edge).2‖ ≤ |Real.log parameters.epsilon| ^ Cv := by
    apply cutoff state
    rw [sameScalar]
    exact mul_ne_zero gainNonzero nonzero
  have volumePayment := volumeBound lowest labels tau (literalDensityForPlus fA)
    parameters.epsilon initialLinks event presentations 1 (fun state => gainFactor * weight state) baseCutoff
  simp only [ENNReal.ofReal_one, one_mul] at volumePayment
  have sameWeighted : (fun state : Raw => baseQ state * (gainFactor * weight state)) =
      (fun state : Raw => allEdgeQ state * weight state) := by
    funext state
    rw [sameScalar]
    ac_rfl
  let outputName : Fin d × ↥selected ≃ Fin (d * selected.card) :=
    (Fintype.equivFin (Fin d × ↥selected)).trans
      (finCongr (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]))
  let T : Set (↥selected → ℝ) := {time | selectedClocks selection time ∈
    projectedDomain source.molecule.data.layers tau (Finset.univ \ selectedOriginalAtoms selection)}
  let V : Set (↥selected → Velocity d) := {velocity |
    WithLp.toLp 2 (fun i => velocity (outputName.symm i).2 (outputName.symm i).1) ∈ Y}
  let JBase := fun (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d) =>
    let theta := (terminalCoordinates selection d).symm
      (fun terminal => (time terminal, (omega terminal, velocity terminal)))
    normalizedUnweightedTracePairing selection choices full d parameters.epsilon theta
      (fun obs => if (parameterProjection selection d theta, obs.2) ∈
          readbackGraph selection choices orientations full d parameters.epsilon presentations
        then radius.indicator (fun state => baseQ state * (gainFactor * weight state)) obs.2 else 0)
  have sameJ : JBase = J omega := by
    funext time velocity
    dsimp only [JBase, J]
    apply congrArg (normalizedUnweightedTracePairing selection choices full d parameters.epsilon _)
    rw [sameWeighted]
  change (∫⁻ time, ∫⁻ velocity, JBase time velocity ∂partnerMeasure ∂timeMeasure) ≤
    Ybound * volume (projectedDomain source.molecule.data.layers tau
      (Finset.univ \ selectedOriginalAtoms selection)) *
      (⨆ time ∈ T, ⨆ velocity ∈ V, JBase time velocity) at volumePayment
  rw [sameJ] at volumePayment
  have supLe : (⨆ time ∈ T, ⨆ velocity ∈ V, J omega time velocity) ≤
      ⨆ time, ⨆ velocity, J omega time velocity := by
    refine iSup_le (fun time => iSup_le (fun _ => iSup_le (fun velocity => iSup_le (fun _ => ?_))))
    exact le_iSup_of_le time (le_iSup _ velocity)
  have unbounded := volumePayment.trans (mul_le_mul' le_rfl supLe)
  have scalar : (∫⁻ time, ∫⁻ velocity, JB time velocity ∂partnerMeasure ∂timeMeasure) =
      ENNReal.ofReal B * (∫⁻ time, ∫⁻ velocity, J omega time velocity ∂partnerMeasure ∂timeMeasure) := by
    calc
      _ = ∫⁻ time, ∫⁻ velocity, ENNReal.ofReal B * J omega time velocity
          ∂partnerMeasure ∂timeMeasure := by
        apply lintegral_congr
        intro time
        apply lintegral_congr
        intro velocity
        exact graph_test_ofReal_mul selection choices orientations full d parameters.epsilon B
          ((terminalCoordinates selection d).symm
            (fun terminal => (time terminal, (omega terminal, velocity terminal))))
          presentations (radius.indicator (fun state => allEdgeQ state * weight state))
      _ = ∫⁻ time, ENNReal.ofReal B *
          (∫⁻ velocity, J omega time velocity ∂partnerMeasure) ∂timeMeasure :=
        lintegral_congr (fun time => lintegral_const_mul' (ENNReal.ofReal B) _ ENNReal.ofReal_ne_top)
      _ = _ := lintegral_const_mul' (ENNReal.ofReal B) _ ENNReal.ofReal_ne_top
  calc
    _ = ENNReal.ofReal B * (∫⁻ time, ∫⁻ velocity, J omega time velocity
        ∂partnerMeasure ∂timeMeasure) := scalar
    _ ≤ ENNReal.ofReal B * (Ybound * volume (projectedDomain source.molecule.data.layers tau
        (Finset.univ \ selectedOriginalAtoms selection)) *
        (⨆ time, ⨆ velocity, J omega time velocity)) := mul_le_mul' le_rfl unbounded
    _ = Ybound * (ENNReal.ofReal B * volume (projectedDomain source.molecule.data.layers tau
        (Finset.univ \ selectedOriginalAtoms selection))) *
        (⨆ time, ⨆ velocity, J omega time velocity) := by ac_rfl
    _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl
      (clocks tau widthBound (Finset.univ \ selectedOriginalAtoms selection))) le_rfl


private theorem ae_allEnd_energy_le_twice_bottom
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon,
      (∑ edge ∈ M.endEdges, ‖(state.1 edge).2‖ ^ 2) ≤
        2 * ∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2 := by
  filter_upwards [ae_scheduledRegularJointMeasure_local_energy
    schedule hpath presentations epsilon] with state localEnergy
  have top := sum_topEnd_energy_eq_sum_bottomEnd_energy
    M hpath presentations (fun edge => (state.1 edge).2) localEnergy
  have ends := Finset.sum_union_inter (s₁ := M.bottomEndEdges) (s₂ := M.topEndEdges)
    (f := fun edge => ‖(state.1 edge).2‖ ^ 2)
  rw [M.bottomEndEdges_union_topEndEdges hpath,
    M.bottomEndEdges_inter_topEndEdges hpath, top] at ends
  have emptyNonnegative : 0 ≤ ∑ edge ∈ M.emptyEndEdges, ‖(state.1 edge).2‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith

private theorem measurable_dyadic_radius {d : ℕ} (M : RawIncidence)
    (n : ↥M.endEdges → ℕ) :
    MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      ∀ edge : ↥M.endEdges, ‖(state.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge} := by
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro edge
  exact measurableSet_le
    ((measurable_snd.comp ((measurable_pi_apply edge.val).comp measurable_fst)).norm)
    measurable_const

private theorem source_dyadic_majorant {d : ℕ} (M : RawIncidence)
    (gamma : ℝ) (positive : 0 < gamma) (small : gamma ≤ 1)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (energyBound : (∑ edge ∈ M.endEdges, ‖(state.1 edge).2‖ ^ 2) ≤
      2 * ∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) :
    Q state ≤ ∑' n : ↥M.endEdges → ℕ,
      (∏ edge : ↥M.endEdges, ENNReal.ofReal
        (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ n edge) ^ 2))) *
      ({raw : Definition73AllEdgeRealAssociatedVariables d M |
        ∀ edge : ↥M.endEdges, ‖(raw.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge}.indicator Q state *
          ENNReal.ofReal (Real.exp (gamma *
            ∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))) := by
  let E := ∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2
  let D := fun n : ↥M.endEdges → ℕ =>
    {raw : Definition73AllEdgeRealAssociatedVariables d M |
      ∀ edge : ↥M.endEdges, ‖(raw.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge}
  let w := fun n : ↥M.endEdges → ℕ => ∏ edge : ↥M.endEdges,
    ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ n edge) ^ 2))
  have bottomLe : ENNReal.ofReal (Real.exp (-gamma * E)) ≤
      ENNReal.ofReal (Real.exp (-(gamma / 2) *
        ∑ edge ∈ M.endEdges, ‖(state.1 edge).2‖ ^ 2)) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have scaled := mul_le_mul_of_nonneg_left energyBound positive.le
    dsimp only [E]
    nlinarith
  have major := bottomLe.trans
    (allEndGaussian_le_tsum_dyadicFamily M (fun edge => (state.1 edge).2) positive small)
  have factors (n : ↥M.endEdges → ℕ) :
      (∏ edge : ↥M.endEdges,
        {x : ℝ | x ≤ (2 : ℝ) ^ n edge}.indicator
          (fun _ => ENNReal.ofReal (Real.exp (-(gamma / 8) *
            ((2 : ℝ) ^ n edge) ^ 2))) ‖(state.1 edge.val).2‖) =
        (D n).indicator (fun _ => w n) state := by
    by_cases inside : state ∈ D n
    · rw [Set.indicator_of_mem inside]
      apply Finset.prod_congr rfl
      intro edge _
      exact Set.indicator_of_mem (s := {x : ℝ | x ≤ (2 : ℝ) ^ n edge}) (inside edge) _
    · rw [Set.indicator_of_notMem inside]
      change ¬ ∀ edge : ↥M.endEdges, ‖(state.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge at inside
      obtain ⟨edge, outside⟩ := not_forall.mp inside
      exact Finset.prod_eq_zero (Finset.mem_univ edge)
        (Set.indicator_of_notMem (s := {x : ℝ | x ≤ (2 : ℝ) ^ n edge}) outside _)
  simp_rw [factors] at major
  let compensation := ENNReal.ofReal (Real.exp (gamma * E))
  have cancel : compensation * ENNReal.ofReal (Real.exp (-gamma * E)) = 1 := by
    dsimp only [compensation]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    have exponent : gamma * E + -gamma * E = 0 := by ring
    rw [exponent, Real.exp_zero, ENNReal.ofReal_one]
  change Q state ≤ ∑' n, w n * ((D n).indicator Q state * compensation)
  calc
    Q state = (Q state * compensation) * ENNReal.ofReal (Real.exp (-gamma * E)) := by
      rw [mul_assoc, cancel, mul_one]
    _ ≤ (Q state * compensation) * ∑' n, (D n).indicator (fun _ => w n) state :=
      mul_le_mul_right major (Q state * compensation)
    _ = _ := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro n
      by_cases inside : state ∈ D n
      · simp only [Set.indicator_of_mem inside]
        exact mul_comm _ _
      · simp only [Set.indicator_of_notMem inside, mul_zero, zero_mul]

/-- True original PLUS integral with one original initial gain, before cutting,
controlled by dyadic
radius-localized complete mixed graph words with the SAME two-family B
paid once. Root/epsilon normalization, original end counts and the whole
normal integral remain explicit. -/
theorem naturalFamily_delta_payment_originalPlus_dyadic_clock_volume
    (d layers Gamma : ℕ) (dimension : 2 ≤ d)
    (Delta : PositiveLayerWidth) (Cv : ℝ) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (Gamma : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ)
    let Cstar := max (max 0 Cv + 2) (K + 1)
    let epsilon0 := min (Real.exp (-max ((Gamma : ℝ) + 2)
      (max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
        (Delta.1 : ℝ)⁻¹))))
      (Real.exp (-max 3 ((6 * Real.exp (2 * Real.pi)) ^ (9 * d))))
    1 ≤ C ∧ 0 ≤ Cstar ∧ 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters), parameters.scaleDimension = d →
        parameters.L = layers → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 →
        ∀ (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule),
          (source.ExactIsFRepresentative (parameters.fParameters ell) ∨
            source.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell)) →
          ∀ (presentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
            (gamma : ℝ), |Real.log parameters.epsilon|⁻¹ ≤ gamma → gamma ≤ 1 →
            ∃ B : ℝ, 1 ≤ B ∧
              (∀ (tau : PositiveLayerWidth), tau.1 ≤ Delta.1 →
                ∀ omitted : Finset source.molecule.data.incidence.Atom,
                ENNReal.ofReal B * volume (projectedDomain
                  source.molecule.data.layers tau omitted) ≤
                  ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * C * (Delta.1 : ℝ)) ^
                    source.molecule.data.incidence.atomCount * |Real.log parameters.epsilon| ^
                      (Cstar * ((source.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
              ∀ (tau : PositiveLayerWidth), tau.1 ≤ Delta.1 →
              ∀ (tree : CutTree source.molecule.data source.molecule.wellFormed)
                (selection : Selection tree) (full : source.molecule.data.IsFull)
                (schedule : source.molecule.data.incidence.Definition73AtomLinearization),
                ∃ (choices : Choices selection) (orientations : Orientations selection),
                  IncomingWitness selection choices orientations ∧
                  ∀ (_shapes : ∀ terminal : TerminalComponent tree,
                        terminal ∉ selectedTerminalComponents selection →
                        (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
                          (terminalData tree terminal).incidence.atomCount = 0)
                    (lowest : 1 ≤ source.molecule.data.layers.bounds.ellLo)
                    (labels : NormalizedLineLabeling source.molecule.data.incidence)
                    (fA : ApproximateOneParticleDensity d)
                    (initialLinks : AdmissibleInitialLinkFactor (d := d)
                      source.molecule.wellFormed labels parameters.epsilon)
                    (event : Set (Definition73RealAssociatedVariables d source.molecule.data.incidence)),
                    MeasurableSet event →
                    let originalQ := event.indicator (fun input =>
                      ENNReal.ofReal (source.gain.factor d parameters.epsilon) * ENNReal.ofReal
                        (definition73RealTimeZeroExtension
                          (definition73FullProofPlusMagnitudeInput full lowest labels tau fA initialLinks) input))
                    let allEdgeQ := fun raw : Definition73AllEdgeRealAssociatedVariables d
                        source.molecule.data.incidence =>
                      originalQ ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm raw)
                    (∀ state, allEdgeQ state ≠ 0 → ∀ edge : source.molecule.data.incidence.Edge,
                      ‖(state.1 edge).2‖ ≤ |Real.log parameters.epsilon| ^ Cv) →
                    let selected := selectedTerminalComponents selection
                    let J := fun (n : ↥source.molecule.data.incidence.endEdges → ℕ)
                        (omega : ↥selected → HardSphere.CollisionNormal d)
                        (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d) =>
                      let theta := (terminalCoordinates selection d).symm
                        (fun terminal => (time terminal, (omega terminal, velocity terminal)))
                      normalizedUnweightedTracePairing selection choices full d parameters.epsilon theta
                        (fun obs => if (parameterProjection selection d theta, obs.2) ∈
                            readbackGraph selection choices orientations full d parameters.epsilon presentations
                          then ({state : Definition73AllEdgeRealAssociatedVariables d
                              source.molecule.data.incidence | ∀ edge : ↥source.molecule.data.incidence.endEdges,
                                ‖(state.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge}).indicator
                            (fun state => allEdgeQ state * ENNReal.ofReal (Real.exp (2 * gamma *
                              ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
                                ‖(state.1 edge).2‖ ^ 2))) obs.2 else 0)
                    let clockBound := ENNReal.ofReal
                      (((Real.sqrt gamma)⁻¹ * C * (Delta.1 : ℝ)) ^ source.molecule.data.incidence.atomCount *
                        |Real.log parameters.epsilon| ^ (Cstar * ((source.definition71Rho : ℝ) +
                          ((Finset.univ \ selectedOriginalAtoms selection).card : ℝ))))
                    let Ybound := fun n : ↥source.molecule.data.incidence.endEdges → ℕ => ENNReal.ofReal
                      (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ source.molecule.data.incidence.atomCount *
                        |Real.log parameters.epsilon| ^
                          ((1 + 8 * (d : ℝ) * max 0 Cv) * ((Finset.univ \ selected).card : ℝ)) *
                        ∏ edge : ↥source.molecule.data.incidence.endEdges, ((2 : ℝ) ^ n edge) ^ d)
                    let remainder := fun n : ↥source.molecule.data.incidence.endEdges → ℕ =>
                      ∫⁻ omega, Ybound n * clockBound * (⨆ time, ⨆ velocity, J n omega time velocity)
                        ∂Measure.pi (fun _ : ↥selected => HardSphere.collisionSphereMeasure d)
                    (schedule.definition73FullRegularAssociatedLIntegral full
                      source.molecule.wellFormed.linePathWellFormed presentations parameters.epsilon originalQ ≤
                      ∑' n : ↥source.molecule.data.incidence.endEdges → ℕ,
                        (∏ edge : ↥source.molecule.data.incidence.endEdges, ENNReal.ofReal
                          (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ n edge) ^ 2))) * remainder n) ∧
                    (schedule.definition73FullRegularAssociatedLIntegral full
                      source.molecule.wellFormed.linePathWellFormed presentations parameters.epsilon originalQ ≤
                      dyadicGaussianConstant gamma ^ source.molecule.data.incidence.endEdges.card *
                        ⨆ n : ↥source.molecule.data.incidence.endEdges → ℕ,
                          (∏ edge : ↥source.molecule.data.incidence.endEdges, ENNReal.ofReal
                            (Real.exp (-(gamma / 16) * ((2 : ℝ) ^ n edge) ^ 2))) * remainder n) := by
  intro c A C K Cstar epsilon0
  have factory := naturalFamily_delta_payment_originalPlus_joint_clock_volume
    d layers Gamma dimension Delta Cv
  dsimp only at factory
  obtain ⟨constantOne, exponentNonnegative, epsilonPositive, original⟩ := factory
  refine ⟨constantOne, exponentNonnegative, epsilonPositive, ?_⟩
  intro parameters dimensionEq layersEq gammaEq small ell source member presentations gamma
    gammaLower gammaUpper
  obtain ⟨B, bOne, clocks, joint⟩ :=
    original parameters dimensionEq layersEq gammaEq small ell source member presentations
      gamma gammaLower gammaUpper
  refine ⟨B, bOne, clocks, ?_⟩
  intro tau widthBound tree selection full schedule
  obtain ⟨choices, orientations, incoming, joint⟩ := joint tau widthBound tree selection full schedule
  refine ⟨choices, orientations, incoming, ?_⟩
  intro shapes lowest labels fA initialLinks event hevent originalQ allEdgeQ cutoff
    selected J clockBound Ybound remainder
  let Raw := Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence
  let E : Raw → ℝ := fun state =>
    ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2
  let D := fun n : ↥source.molecule.data.incidence.endEdges → ℕ =>
    {state : Raw | ∀ edge : ↥source.molecule.data.incidence.endEdges,
      ‖(state.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge}
  let w := fun n : ↥source.molecule.data.incidence.endEdges → ℕ =>
    ∏ edge : ↥source.molecule.data.incidence.endEdges,
      ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ n edge) ^ 2))
  let localTest := fun (n : ↥source.molecule.data.incidence.endEdges → ℕ) (state : Raw) =>
    (D n).indicator allEdgeQ state * ENNReal.ofReal (Real.exp (gamma * E state))
  let mu : Measure Raw := schedule.definition73ScheduledRegularJointMeasure presentations parameters.epsilon
  let epsilonFactor := ENNReal.ofReal
    (definition73AssociatedEpsilonFactor d source.molecule.data.incidence parameters.epsilon)
  have thresholdSmall : parameters.epsilon ≤
      Real.exp (-max 3 ((6 * Real.exp (2 * Real.pi)) ^ (9 * d))) :=
    small.trans (min_le_right _ _)
  have logBound := Real.log_le_log parameters.epsilon_positive thresholdSmall
  rw [Real.log_exp] at logBound
  have logLower : max 3 ((6 * Real.exp (2 * Real.pi)) ^ (9 * d)) ≤
      -Real.log parameters.epsilon := by linarith
  have large : 3 ≤ |Real.log parameters.epsilon| :=
    (le_max_left _ _).trans (logLower.trans (neg_le_abs _))
  have gammaPositive : 0 < gamma :=
    (inv_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) large)).trans_le gammaLower
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  have hOriginal : Measurable originalQ :=
    (measurable_const.mul (ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullProofPlusMagnitudeInput full lowest labels tau fA initialLinks)))).indicator hevent
  have hQ : Measurable allEdgeQ := hOriginal.comp chart.symm.measurable
  have hE : Measurable E := by
    change Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence =>
        ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)
    apply Finset.measurable_sum
    intro edge _
    fun_prop
  have hLocal (n : ↥source.molecule.data.incidence.endEdges → ℕ) : Measurable (localTest n) :=
    (hQ.indicator (measurable_dyadic_radius source.molecule.data.incidence n)).mul
      (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul hE)))
  have eachSource (n : ↥source.molecule.data.incidence.endEdges → ℕ) :
      epsilonFactor * (∫⁻ state, localTest n state ∂mu) ≤ remainder n :=
    joint shapes lowest labels fA initialLinks event hevent cutoff
      (fun edge => (2 : ℝ) ^ n edge) (fun _ => one_le_pow₀ (by norm_num))
  have sourceSum : (∫⁻ state, allEdgeQ state ∂mu) ≤
      ∑' n : ↥source.molecule.data.incidence.endEdges → ℕ,
        w n * ∫⁻ state, localTest n state ∂mu := by
    calc
      _ ≤ ∫⁻ state, ∑' n : ↥source.molecule.data.incidence.endEdges → ℕ,
          w n * localTest n state ∂mu := by
        apply lintegral_mono_ae
        filter_upwards [ae_allEnd_energy_le_twice_bottom schedule
          source.molecule.wellFormed.linePathWellFormed presentations parameters.epsilon] with state energyBound
        exact source_dyadic_majorant source.molecule.data.incidence gamma gammaPositive gammaUpper
          allEdgeQ state energyBound
      _ = _ := by
        rw [lintegral_tsum (fun n => ((hLocal n).const_mul (w n)).aemeasurable)]
        apply tsum_congr
        intro n
        exact lintegral_const_mul (w n) (hLocal n)
  have weighted : epsilonFactor * (∫⁻ state, allEdgeQ state ∂mu) ≤
      ∑' n : ↥source.molecule.data.incidence.endEdges → ℕ, w n * remainder n := by
    calc
      _ ≤ epsilonFactor * ∑' n : ↥source.molecule.data.incidence.endEdges → ℕ,
          w n * ∫⁻ state, localTest n state ∂mu := mul_le_mul' le_rfl sourceSum
      _ = ∑' n : ↥source.molecule.data.incidence.endEdges → ℕ,
          w n * (epsilonFactor * ∫⁻ state, localTest n state ∂mu) := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro n
        exact mul_left_comm _ _ _
      _ ≤ _ := ENNReal.tsum_le_tsum (fun n => mul_le_mul' le_rfl (eachSource n))
  have sourcePairing :
      (∫⁻ input, originalQ input ∂schedule.definition73FullRegularAssociatedMeasure full
        source.molecule.wellFormed.linePathWellFormed presentations parameters.epsilon) =
        ∫⁻ state, allEdgeQ state ∂mu := by
    dsimp only [mu]
    rw [← schedule.definition73FullRegularAssociatedMeasure_map_allEdge full
      source.molecule.wellFormed.linePathWellFormed presentations parameters.epsilon,
      lintegral_map hQ chart.measurable]
    apply lintegral_congr
    intro input
    exact congrArg originalQ (chart.symm_apply_apply input).symm
  have actualSource : schedule.definition73FullRegularAssociatedLIntegral full
      source.molecule.wellFormed.linePathWellFormed presentations parameters.epsilon originalQ =
        epsilonFactor * (∫⁻ state, allEdgeQ state ∂mu) := by
    change epsilonFactor * (∫⁻ input, originalQ input
      ∂schedule.definition73FullRegularAssociatedMeasure full
        source.molecule.wellFormed.linePathWellFormed presentations parameters.epsilon) = _
    rw [sourcePairing]
  have finalSum : schedule.definition73FullRegularAssociatedLIntegral full
      source.molecule.wellFormed.linePathWellFormed presentations parameters.epsilon originalQ ≤
      ∑' n : ↥source.molecule.data.incidence.endEdges → ℕ, w n * remainder n :=
    actualSource.le.trans weighted
  exact ⟨finalSum, finalSum.trans
    (allEnd_tsum_product_gaussian_mul_le_pow_mul_iSup source.molecule.data.incidence gamma remainder)⟩


end

end Boltzmann.Estimates.Section92OriginalPlusDeltaPayment
