module

public import Boltzmann.Estimates.ActualAllEndGaussianAngular
public import Boltzmann.Estimates.ActualEndDyadicGaussian

/-!
# Dyadic localization on the actual original source

The actual source is localized BEFORE invoking the angular theorem, so
each image V_n uses exactly X_e = 2^(n e). The compensating all-end
Gaussian cancels pointwise inside the complete angular continuation.
Choices may depend on n, but are made before Q. Every original fixed/end
coordinate, signed clock, epsilon factor, backward and future kernel is
retained. No source equality, Gaussian support, finite mass, remaining
operator normalization, or common-choice premise is supplied by the caller.

This is the actual (9.68)--(9.69) application in the existing singleton O
scope. The dyadic family is an upper-bound enlargement, not equality with
a rounded finite cap. No (9.77), P8.18 or P6.2 closure is asserted.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDyadicAngularConsumer

open Classical MeasureTheory ProbabilityTheory Set Section10
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualCutTreeRegularContact ActualTerminalLocalLaws ActualSingletonProjectedClock
open ActualAllEndGaussianAngular ActualEndDyadicGaussian
open RegularJointBackwardAssembly IntermediateRegularSource FixedTopLiveLineSurface
open BackwardPrefixJoint BackwardPrefixSuccessor GrowingHistorySuffixFactorization
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal InnerProductSpace ProbabilityTheory BigOperators

noncomputable section

private def dyadicDomain {d : ℕ} (M : RawIncidence) (n : ↥M.endEdges → ℕ) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  {source | ∀ edge : ↥M.endEdges, ‖(source.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge}

private def dyadicWeight (M : RawIncidence) (gamma : ℝ) (n : ↥M.endEdges → ℕ) :
    ℝ≥0∞ :=
  ∏ edge : ↥M.endEdges,
    ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ n edge) ^ 2))

private def localized {d : ℕ} (M : RawIncidence) (gamma : ℝ)
    (n : ↥M.endEdges → ℕ) (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
    (source : Definition73AllEdgeRealAssociatedVariables d M) : ℝ≥0∞ :=
  (dyadicDomain M n).indicator Q source *
    ENNReal.ofReal (Real.exp ((gamma / 2) *
      ∑ edge ∈ M.endEdges, ‖(source.1 edge).2‖ ^ 2))

private theorem measurable_dyadicDomain {d : ℕ} (M : RawIncidence)
    (n : ↥M.endEdges → ℕ) : MeasurableSet (dyadicDomain (d := d) M n) := by
  simp only [dyadicDomain, ofPred_forall]
  apply MeasurableSet.iInter
  intro edge
  exact measurableSet_le
    ((measurable_snd.comp ((measurable_pi_apply edge.val).comp measurable_fst)).norm)
    measurable_const

private theorem measurable_energy {d : ℕ} (M : RawIncidence) (edges : Finset M.Edge) :
    Measurable (fun source : Definition73AllEdgeRealAssociatedVariables d M =>
      ∑ edge ∈ edges, ‖(source.1 edge).2‖ ^ 2) := by
  apply Finset.measurable_sum
  intro edge _member
  fun_prop

private theorem measurable_localized {d : ℕ} (M : RawIncidence) (gamma : ℝ)
    (n : ↥M.endEdges → ℕ) (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
    (hQ : Measurable Q) : Measurable (localized M gamma n Q) :=
  (hQ.indicator (measurable_dyadicDomain M n)).mul
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_energy M M.endEdges))))

private theorem localized_mul_gaussian {d : ℕ} (M : RawIncidence) (gamma : ℝ)
    (n : ↥M.endEdges → ℕ) (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
    (coefficient : ℝ≥0∞) (source : Definition73AllEdgeRealAssociatedVariables d M) :
    coefficient * localized M gamma n Q source *
      ENNReal.ofReal (Real.exp (-(gamma / 2) *
        ∑ edge ∈ M.endEdges, ‖(source.1 edge).2‖ ^ 2)) =
      coefficient * (dyadicDomain M n).indicator Q source := by
  let energy := ∑ edge ∈ M.endEdges, ‖(source.1 edge).2‖ ^ 2
  have cancel : ENNReal.ofReal (Real.exp ((gamma / 2) * energy)) *
      ENNReal.ofReal (Real.exp (-(gamma / 2) * energy)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    have exponent : (gamma / 2) * energy + -(gamma / 2) * energy = 0 := by ring
    rw [exponent, Real.exp_zero, ENNReal.ofReal_one]
  change coefficient * ((dyadicDomain M n).indicator Q source *
    ENNReal.ofReal (Real.exp ((gamma / 2) * energy))) *
      ENNReal.ofReal (Real.exp (-(gamma / 2) * energy)) = _
  rw [← mul_assoc coefficient, mul_assoc (coefficient * _), cancel, mul_one]

private theorem source_le_dyadic_localized {d : ℕ} (M : RawIncidence)
    (gamma : ℝ) (positive : 0 < gamma) (small : gamma ≤ 1)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
    (source : Definition73AllEdgeRealAssociatedVariables d M) :
    Q source ≤ ∑' n : ↥M.endEdges → ℕ, dyadicWeight M gamma n *
      localized M gamma n Q source := by
  have major := allEndGaussian_le_tsum_dyadicFamily M
    (fun edge => (source.1 edge).2) positive small
  have factors (n : ↥M.endEdges → ℕ) :
      (∏ edge : ↥M.endEdges,
        {x : ℝ | x ≤ (2 : ℝ) ^ n edge}.indicator
          (fun _ => ENNReal.ofReal (Real.exp (-(gamma / 8) *
            ((2 : ℝ) ^ n edge) ^ 2))) ‖(source.1 edge.val).2‖) =
      (dyadicDomain M n).indicator (fun _ => dyadicWeight M gamma n) source := by
    by_cases inside : source ∈ dyadicDomain M n
    · rw [Set.indicator_of_mem inside]
      apply Finset.prod_congr rfl
      intro edge _member
      exact Set.indicator_of_mem (s := {x : ℝ | x ≤ (2 : ℝ) ^ n edge})
        (inside edge) _
    · rw [Set.indicator_of_notMem inside]
      change ¬ ∀ edge : ↥M.endEdges,
        ‖(source.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge at inside
      obtain ⟨edge, outside⟩ := not_forall.mp inside
      exact Finset.prod_eq_zero (Finset.mem_univ edge)
        (Set.indicator_of_notMem (s := {x : ℝ | x ≤ (2 : ℝ) ^ n edge}) outside _)
  simp_rw [factors] at major
  let energy := ∑ edge ∈ M.endEdges, ‖(source.1 edge).2‖ ^ 2
  let compensate := ENNReal.ofReal (Real.exp ((gamma / 2) * energy))
  have cancel : compensate * ENNReal.ofReal (Real.exp (-(gamma / 2) * energy)) = 1 := by
    dsimp only [compensate]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    have exponent : (gamma / 2) * energy + -(gamma / 2) * energy = 0 := by ring
    rw [exponent, Real.exp_zero, ENNReal.ofReal_one]
  calc
    Q source = (Q source * compensate) *
        ENNReal.ofReal (Real.exp (-(gamma / 2) * energy)) := by
      rw [mul_assoc, cancel, mul_one]
    _ ≤ (Q source * compensate) * ∑' n : ↥M.endEdges → ℕ,
        (dyadicDomain M n).indicator (fun _ => dyadicWeight M gamma n) source :=
      mul_le_mul_right major (Q source * compensate)
    _ = ∑' n : ↥M.endEdges → ℕ,
        dyadicWeight M gamma n * localized M gamma n Q source := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro n
      by_cases inside : source ∈ dyadicDomain M n
      · simp only [localized, Set.indicator_of_mem inside]
        change (Q source * compensate) * dyadicWeight M gamma n =
          dyadicWeight M gamma n * (Q source * compensate)
        exact mul_comm _ _
      · simp only [localized, Set.indicator_of_notMem inside, mul_zero, zero_mul]

/-- A notation-sharing definition for the concrete, complete angular
continuation produced by C2127; no arbitrary source/operator is supplied. -/
private def actualAngular {data : MoleculeData} {wf : data.WellFormed}
    (d : ℕ) (tree : CutTree data wf)
    (schedule : data.incidence.Definition73AtomLinearization)
    (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom)
    (chosen : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (V : Set (Velocity d)) (B : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) : ℝ≥0∞ :=
  let original := terminalAtomSigmaEquiv tree (Sigma.mk terminal atom)
  let T := singletonProjectedDomain data.layers tau original
  let index := schedule.indexOf original
  let count := Fin.val index
  let start := count + 1
  let hstart := Nat.succ_le_of_lt (Fin.isLt index)
  let remaining := data.incidence.atomCount - start
  let owners := actualBottomOwnerPair schedule chosen index
  let distinct := actualBottomOwnerPair_distinct schedule wf.linePathWellFormed chosen index
  let D := (terminalSuffixHistoryEquiv (d := d) (M := data.incidence) start hstart).trans
    (terminalStateMeasurableEquiv schedule wf.linePathWellFormed chosen)
  ∫⁻ spectators : Spectators d (Prod.snd owners) (Prod.fst owners),
    ∫⁻ anchor : PhasePoint d, ∫⁻ velocity : Velocity d in V,
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ in T, ∫⁻ omega : HardSphere.CollisionNormal d,
          let partner : PhasePoint d :=
            (anchor.1 + time • (anchor.2 - velocity) -
              epsilon • (omega : Velocity d), velocity)
          ∫⁻ past : Definition73GrowingHistoryPrefix d data.incidence count,
            ∫⁻ future : Definition73GrowingHistoryPrefix d data.incidence (start + remaining),
              ENNReal.ofReal B * Q (D future)
              ∂growingHistorySuffixKernel schedule wf.linePathWellFormed chosen epsilon
                start remaining (by have := Fin.isLt index; omega)
                (definition73GrowingHistoryAppend count (past, ((anchor, partner), time)))
            ∂backwardPrefixKernel schedule wf.linePathWellFormed chosen epsilon count
              (Nat.le_of_lt (Fin.isLt index))
              (topState (Prod.snd owners) (Prod.fst owners) (Ne.symm distinct)
                anchor spectators partner)
          ∂HardSphere.collisionSphereMeasure d

/-- The original source is bounded by the literal end-labelled dyadic sum
of ACTUAL angular continuations. Each image uses its own true dyadic radii;
the original end-X cutoff hypothesis is produced by localization, not
supplied. Every chosen family and coefficient precedes the arbitrary Q. -/
theorem original_real_scale_dyadic_angular_bound
    (d layers Gamma : ℕ) (dimension : 2 ≤ d)
    (tau : PositiveLayerWidth) (Cv : ℝ) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (Gamma : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d) + 1) + 1 : ℕ) : ℝ)
    let Cstar := max (max 0 Cv + 2) (K + 1)
    let epsilon0 := min (Real.exp (-((Gamma : ℝ) + 2)))
      (Real.exp (-max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
        (tau.1 : ℝ)⁻¹)))
    1 ≤ C ∧ 0 ≤ Cstar ∧ 0 < epsilon0 ∧
      ∀ (scales : RealScaleSequence), scales.dimension = d → scales.layers = layers →
        0 < scales.epsilon → scales.epsilon ≤ epsilon0 →
        ∀ (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule),
          M.data.layers.bounds.ellLo = 1 → M.data.layers.bounds.ellHi = ell.1 →
          (∀ layer : AtomLayer M.data.layers.bounds,
            ((M.data.layers.linesCrossingAt layer).card : ℝ) ≤ scales.A layer.1) →
          (∀ (layer : AtomLayer M.data.layers.bounds)
            (component : M.data.ExactLayerComponent layer),
            (M.data.exactLayerComponentClusterNumber layer component : ℝ) <
              scales.Lambda layer.1) →
          (∀ (layer : AtomLayer M.data.layers.bounds)
            (cluster : M.data.ExactLayerCluster layer),
            (M.data.exactLayerClusterParticleNumber layer cluster : ℝ) ≤
              scales.Lambda layer.1) →
          (∀ (layer : AtomLayer M.data.layers.bounds)
            (cluster : M.data.ExactLayerCluster layer),
            M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
              (Gamma : ℤ)) →
          M.data.ExactDefinition320ClauseC M.wellFormed →
          ∀ (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
            (gamma : ℝ), |Real.log scales.epsilon|⁻¹ ≤ gamma → gamma ≤ 1 →
            ∀ (tree : CutTree M.data M.wellFormed)
              (schedule : M.data.incidence.Definition73AtomLinearization)
              (terminal : TerminalComponent tree),
              (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ →
              (∀ a : (terminalData tree terminal).incidence.Atom,
                (terminalData tree terminal).incidence.atomKind a = .O) →
              ∀ (L : ℝ), 3 ≤ L → (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ L →
                (∀ other : TerminalComponent tree, other ≠ terminal →
                  (terminalData tree other).incidence.PieceIsElementary Finset.univ Finset.univ ∨
                    (terminalData tree other).incidence.atomCount = 0) →
                let Index := ↥M.data.incidence.endEdges → ℕ
                ∃ (atom : Index → (terminalData tree terminal).incidence.Atom)
                  (p : ∀ n : Index,
                    (terminalData tree terminal).incidence.Definition73AtomBranchPresentation (atom n))
                  (side : Index → Side)
                  (H : Index → Definition73FixedEdge (terminalData tree terminal).incidence)
                  (F : Index → Definition73StarEdge (terminalData tree terminal).incidence)
                  (chosen : Index → M.data.incidence.Definition73AtomBranchPresentationFamily)
                  (V : Index → Set (Velocity d)) (B : Index → ℝ),
                  (∀ n : Index,
                    (terminalData tree terminal).incidence.atomCount = 1 ∧
                    (∀ edge : (terminalData tree terminal).incidence.Edge,
                      edge ∈ (terminalData tree terminal).incidence.fixedEndEdges ↔ edge = (H n).val) ∧
                    ((H n).val = (if side n = .bottom then (p n).bottomEdgeAtSlot 0
                        else (p n).topEdgeAtSlot 0) ∧
                      (F n).val = (if side n = .bottom then (p n).bottomEdgeAtSlot 1
                        else (p n).topEdgeAtSlot 1)) ∧
                    (terminalData tree terminal).incidence.edgeForm (F n).val = .nonemptyEnd .free ∧
                    (terminalData tree terminal).incidence.atomKind (atom n) = .O ∧
                    Direct (terminalPresentations tree (chosen n) terminal (atom n)) (p n) ∧
                    1 ≤ B n ∧ MeasurableSet (V n) ∧
                    volume (V n) ≤ ENNReal.ofReal
                      (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ M.data.incidence.atomCount *
                        L ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                          ((Finset.univ \ ({terminal} : Finset (TerminalComponent tree))).card : ℝ)) *
                        ∏ e : ↥M.data.incidence.endEdges, ((2 : ℝ) ^ n e) ^ d) ∧
                    (∀ omitted : Finset M.data.incidence.Atom,
                      ENNReal.ofReal (B n) * volume (ActualProjectedClockDomain.projectedDomain
                        M.data.layers tau omitted) ≤
                        ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * C * (tau.1 : ℝ)) ^
                          M.data.incidence.atomCount * |Real.log scales.epsilon| ^
                            (Cstar * ((M.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
                    let original := terminalAtomSigmaEquiv tree (Sigma.mk terminal (atom n))
                    let T := singletonProjectedDomain M.data.layers tau original
                    MeasurableSet T ∧ volume T =
                      volume (ActualProjectedClockDomain.projectedDomain
                        M.data.layers tau (Finset.univ.erase original))) ∧
                  ∀ (Q : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ≥0∞),
                    Measurable Q →
                    (∀ source, Q source ≠ 0 → ∀ edge : M.data.incidence.Edge,
                      ‖(source.1 edge).2‖ ≤ |Real.log scales.epsilon| ^ Cv) →
                    (∀ source, Q source ≠ 0 →
                      ∀ other : TerminalComponent tree, other ≠ terminal →
                        ∀ edge : (terminalData tree other).incidence.Edge,
                          ‖((terminalState tree d
                            (definition73RestrictFixedPhase d M.data.incidence source.1)
                            (definition73RestrictStarPhase d M.data.incidence source.1, source.2)
                            other).1 edge).2‖ ≤ L ^ Cv) →
                    (∀ source, Q source ≠ 0 →
                      source.2 ∈ definition73RealAssociatedTimeDomain M.data.layers tau) →
                    (∫⁻ source, Q source * ENNReal.ofReal (Real.exp (-2 * gamma *
                        ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(source.1 edge).2‖ ^ 2))
                      ∂schedule.definition73ScheduledRegularJointMeasure presentations scales.epsilon) ≤
                    ∑' n : Index, dyadicWeight M.data.incidence gamma n *
                      actualAngular d tree schedule terminal (atom n) (chosen n)
                        scales.epsilon tau (V n) (B n)
                        ((dyadicDomain M.data.incidence n).indicator Q) := by
  have original := original_real_scale_allEnd_gaussian_angular_domain_bound
    d layers Gamma dimension tau Cv
  dsimp only at original ⊢
  obtain ⟨constantOne, exponentNonnegative, epsilonPositive, original⟩ := original
  refine ⟨constantOne, exponentNonnegative, epsilonPositive, ?_⟩
  intro scales dimensionEq layersEq positive small ell M lowest highest crossings
    componentClusters clusterParticles clusterRecollisions clauseC presentations gamma
    gammaLower gammaUpper tree schedule terminal three allO L large threshold shapes
  have supplied (n : ↥M.data.incidence.endEdges → ℕ) :=
    original scales dimensionEq layersEq positive small ell M lowest highest crossings
      componentClusters clusterParticles clusterRecollisions clauseC presentations gamma
      gammaLower gammaUpper tree schedule terminal three allO L large threshold shapes
      (fun edge => (2 : ℝ) ^ n edge) (fun _ => one_le_pow₀ (by norm_num))
  choose atom p side H F chosen V B one fixed slots free kind direct
    bOne measurableV volumeV clockBound result using supplied
  refine ⟨atom, p, side, H, F, chosen, V, B, ?_, ?_⟩
  · intro n
    obtain ⟨measurableT, volumeT, _angular⟩ := result n
    exact ⟨one n, fixed n, slots n, free n, kind n, direct n, bOne n,
      measurableV n, volumeV n, clockBound n, measurableT, volumeT⟩
  · intro Q hQ globalCutoff otherCutoff timeSupport
    have epsilonSmall : scales.epsilon < 1 := by
      apply lt_of_le_of_lt (small.trans (min_le_left _ _))
      apply Real.exp_lt_one_iff.mpr
      have gammaNat : (0 : ℝ) ≤ (Gamma : ℝ) := Nat.cast_nonneg Gamma
      linarith
    have gammaPositive : 0 < gamma :=
      (inv_pos.mpr (abs_pos.mpr
        (Real.log_ne_zero_of_pos_of_ne_one positive (ne_of_lt epsilonSmall)))).trans_le gammaLower
    let bottomGaussian : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ≥0∞ :=
      fun source => ENNReal.ofReal (Real.exp (-2 * gamma *
        ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(source.1 edge).2‖ ^ 2))
    have measurableBottom : Measurable bottomGaussian :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_energy M.data.incidence M.data.incidence.bottomEndEdges)))
    have measurableLocal (n : ↥M.data.incidence.endEdges → ℕ) :
        Measurable (localized M.data.incidence gamma n Q) :=
      measurable_localized M.data.incidence gamma n Q hQ
    have support (n : ↥M.data.incidence.endEdges → ℕ)
        (source : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
        (nonzero : localized M.data.incidence gamma n Q source ≠ 0) :
        Q source ≠ 0 ∧ source ∈ dyadicDomain M.data.incidence n := by
      constructor
      · intro zero
        apply nonzero
        simp only [localized, Set.indicator_apply, zero, ite_self, zero_mul]
      · by_contra outside
        exact nonzero (by simp only [localized, Set.indicator_of_notMem outside, zero_mul])
    have each (n : ↥M.data.incidence.endEdges → ℕ) :
        (∫⁻ source, localized M.data.incidence gamma n Q source * bottomGaussian source
          ∂schedule.definition73ScheduledRegularJointMeasure presentations scales.epsilon) ≤
        actualAngular d tree schedule terminal (atom n) (chosen n) scales.epsilon tau
          (V n) (B n) ((dyadicDomain M.data.incidence n).indicator Q) := by
      obtain ⟨_measurableT, _volumeT, angular⟩ := result n
      have bound := angular (localized M.data.incidence gamma n Q) (measurableLocal n)
        (fun source nonzero => globalCutoff source (support n source nonzero).1)
        (fun source nonzero =>
          ⟨(support n source nonzero).2, otherCutoff source (support n source nonzero).1⟩)
        (fun source nonzero => timeSupport source (support n source nonzero).1)
      refine bound.trans_eq ?_
      unfold actualAngular
      apply lintegral_congr
      intro spectators
      apply lintegral_congr
      intro anchor
      apply lintegral_congr
      intro velocity
      apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (scales.epsilon ^ (d - 1)) * value)
      apply lintegral_congr
      intro time
      apply lintegral_congr
      intro omega
      apply lintegral_congr
      intro past
      apply lintegral_congr
      intro future
      exact localized_mul_gaussian M.data.incidence gamma n Q _ _
    have pointwise (source : Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :=
      source_le_dyadic_localized M.data.incidence gamma gammaPositive gammaUpper Q source
    have distribute (source : Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :
        (∑' n : ↥M.data.incidence.endEdges → ℕ,
          dyadicWeight M.data.incidence gamma n * localized M.data.incidence gamma n Q source) *
          bottomGaussian source =
        ∑' n : ↥M.data.incidence.endEdges → ℕ, dyadicWeight M.data.incidence gamma n *
          (localized M.data.incidence gamma n Q source * bottomGaussian source) := by
      rw [← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro n
      exact mul_assoc _ _ _
    calc
      _ ≤ ∫⁻ source, (∑' n : ↥M.data.incidence.endEdges → ℕ,
          dyadicWeight M.data.incidence gamma n * localized M.data.incidence gamma n Q source) *
            bottomGaussian source
          ∂schedule.definition73ScheduledRegularJointMeasure presentations scales.epsilon :=
        lintegral_mono (fun source => mul_le_mul_left (pointwise source) (bottomGaussian source))
      _ = ∑' n : ↥M.data.incidence.endEdges → ℕ, dyadicWeight M.data.incidence gamma n *
          ∫⁻ source, localized M.data.incidence gamma n Q source * bottomGaussian source
            ∂schedule.definition73ScheduledRegularJointMeasure presentations scales.epsilon := by
        simp_rw [distribute]
        rw [lintegral_tsum (f := fun n source =>
          dyadicWeight M.data.incidence gamma n *
            (localized M.data.incidence gamma n Q source * bottomGaussian source)) (fun n =>
          (((measurableLocal n).mul measurableBottom).const_mul
            (dyadicWeight M.data.incidence gamma n)).aemeasurable)]
        apply tsum_congr
        intro n
        exact lintegral_const_mul _ ((measurableLocal n).mul measurableBottom)
      _ ≤ _ := ENNReal.tsum_le_tsum (fun n => mul_le_mul_right (each n) _)

end

end Boltzmann.Molecule.ActualDyadicAngularConsumer
