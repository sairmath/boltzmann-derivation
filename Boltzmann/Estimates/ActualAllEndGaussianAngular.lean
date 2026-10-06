module

public import Boltzmann.Estimates.ActualGaussianAngularDomain
public import Boltzmann.Estimates.ActualWholeEndEnergyBalance
public import Boltzmann.Molecule.ActualRegularLocalEnergy

/-!
# The actual all-original-end Gaussian in the same angular domain

The next line of (9.68) uses gamma = beta/6 and the all-end coefficient
gamma/2 = beta/12. Actual local energy implies equality of whole top and
bottom energies. Their union is endEdges; their intersection is emptyEndEdges.
Consequently ALL-end energy is at most twice bottom energy, not silently
equal to it when isolated empty ends remain.

Feed C2125 the measurable compensated test
Q * exp(gamma * bottomEnergy - (gamma/2) * allEndEnergy).
On its OWN original source this dominates Q. Its angular RHS cancels
pointwise to the intended all-end Gaussian for EVERY complete state.
Thus no source-AE assertion is transferred to a deweighted angular law.

The same geometry, chosen family, B, V, exact original projected T, every
clock bound, epsilon factor, and complete backward/future continuation
are returned unchanged. No new energy/source/alignment premise, dyadic
decomposition, continuation normalization or P8.18 closure is asserted.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualAllEndGaussianAngular

open Classical MeasureTheory ProbabilityTheory Set Section10
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualCutTreeRegularContact ActualTerminalLocalLaws ActualSingletonProjectedClock
open ActualGaussianAngularDomain ActualWholeEndEnergyBalance ActualRegularLocalEnergy
open RegularJointBackwardAssembly IntermediateRegularSource FixedTopLiveLineSurface
open BackwardPrefixJoint BackwardPrefixSuccessor GrowingHistorySuffixFactorization
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal InnerProductSpace ProbabilityTheory BigOperators

noncomputable section

private theorem ae_original_allEnd_energy_le_twice_bottom
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    ∀ᵐ source ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon,
      (∑ edge ∈ M.endEdges, ‖(source.1 edge).2‖ ^ 2) ≤
        2 * ∑ edge ∈ M.bottomEndEdges, ‖(source.1 edge).2‖ ^ 2 := by
  filter_upwards [ae_scheduledRegularJointMeasure_local_energy
    schedule hpath presentations epsilon] with source localEnergy
  have top := sum_topEnd_energy_eq_sum_bottomEnd_energy
    M hpath presentations (fun edge => (source.1 edge).2) localEnergy
  have ends := Finset.sum_union_inter (s₁ := M.bottomEndEdges) (s₂ := M.topEndEdges)
    (f := fun edge => ‖(source.1 edge).2‖ ^ 2)
  rw [M.bottomEndEdges_union_topEndEdges hpath,
    M.bottomEndEdges_inter_topEndEdges hpath, top] at ends
  have emptyNonnegative : 0 ≤ ∑ edge ∈ M.emptyEndEdges, ‖(source.1 edge).2‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith

private theorem measurable_compensation
    {M : RawIncidence} {d : ℕ} (gamma : ℝ) :
    Measurable (fun source : Definition73AllEdgeRealAssociatedVariables d M =>
      ENNReal.ofReal (Real.exp
        (gamma * (∑ edge ∈ M.bottomEndEdges, ‖(source.1 edge).2‖ ^ 2) -
          (gamma / 2) * ∑ edge ∈ M.endEdges, ‖(source.1 edge).2‖ ^ 2))) := by
  have energy (edges : Finset M.Edge) : Measurable
      (fun source : Definition73AllEdgeRealAssociatedVariables d M =>
        ∑ edge ∈ edges, ‖(source.1 edge).2‖ ^ 2) := by
    apply Finset.measurable_sum
    intro edge _member
    fun_prop
  exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
    ((measurable_const.mul (energy M.bottomEndEdges)).sub
      (measurable_const.mul (energy M.endEdges))))

private theorem compensation_mul_bottom_gaussian
    (coefficient value : ℝ≥0∞) (gamma bottomEnergy endEnergy : ℝ) :
    coefficient * (value * ENNReal.ofReal
        (Real.exp (gamma * bottomEnergy - (gamma / 2) * endEnergy))) *
        ENNReal.ofReal (Real.exp (-gamma * bottomEnergy)) =
      coefficient * value * ENNReal.ofReal (Real.exp (-(gamma / 2) * endEnergy)) := by
  have exponent : gamma * bottomEnergy - (gamma / 2) * endEnergy +
      (-gamma * bottomEnergy) = -(gamma / 2) * endEnergy := by ring
  rw [← mul_assoc coefficient value,
    mul_assoc (coefficient * value),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, exponent]

/-- The SAME actual Gaussian-domain witnesses yield the original all-end
Gaussian coefficient, with empty ends and every original continuation
retained. Actual source energy is produced internally, and compensation
is cancelled pointwise rather than transferred as angular AE support. -/
theorem original_real_scale_allEnd_gaussian_angular_domain_bound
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
                ∀ (X : ↥M.data.incidence.endEdges → ℝ), (∀ e, 1 ≤ X e) →
                  ∃ (atom : (terminalData tree terminal).incidence.Atom)
                    (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentation atom)
                    (side : Side)
                    (H : Definition73FixedEdge (terminalData tree terminal).incidence)
                    (F : Definition73StarEdge (terminalData tree terminal).incidence)
                    (chosen : M.data.incidence.Definition73AtomBranchPresentationFamily)
                    (V : Set (Velocity d)) (B : ℝ),
                    (terminalData tree terminal).incidence.atomCount = 1 ∧
                    (∀ edge : (terminalData tree terminal).incidence.Edge,
                      edge ∈ (terminalData tree terminal).incidence.fixedEndEdges ↔ edge = H.val) ∧
                    (H.val = (if side = .bottom then p.bottomEdgeAtSlot 0 else p.topEdgeAtSlot 0) ∧
                      F.val = (if side = .bottom then p.bottomEdgeAtSlot 1 else p.topEdgeAtSlot 1)) ∧
                    (terminalData tree terminal).incidence.edgeForm F.val = .nonemptyEnd .free ∧
                    (terminalData tree terminal).incidence.atomKind atom = .O ∧
                    Direct (terminalPresentations tree chosen terminal atom) p ∧
                    1 ≤ B ∧ MeasurableSet V ∧
                    volume V ≤ ENNReal.ofReal
                      (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ M.data.incidence.atomCount *
                        L ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                          ((Finset.univ \ ({terminal} : Finset (TerminalComponent tree))).card : ℝ)) *
                        ∏ e : ↥M.data.incidence.endEdges, X e ^ d) ∧
                    (∀ omitted : Finset M.data.incidence.Atom,
                      ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
                        M.data.layers tau omitted) ≤
                        ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * C * (tau.1 : ℝ)) ^
                          M.data.incidence.atomCount * |Real.log scales.epsilon| ^
                            (Cstar * ((M.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
                    let original := terminalAtomSigmaEquiv tree (Sigma.mk terminal atom)
                    let T := singletonProjectedDomain M.data.layers tau original
                    MeasurableSet T ∧
                    volume T = volume (ActualProjectedClockDomain.projectedDomain
                      M.data.layers tau (Finset.univ.erase original)) ∧
                    let index := schedule.indexOf original
                    let count := Fin.val index
                    let start := count + 1
                    let hstart := Nat.succ_le_of_lt (Fin.isLt index)
                    let remaining := M.data.incidence.atomCount - start
                    let owners := actualBottomOwnerPair schedule chosen index
                    let distinct := actualBottomOwnerPair_distinct schedule
                      M.wellFormed.linePathWellFormed chosen index
                    let D := (terminalSuffixHistoryEquiv
                      (d := d) (M := M.data.incidence) start hstart).trans
                      (terminalStateMeasurableEquiv schedule M.wellFormed.linePathWellFormed chosen)
                    ∀ (Q : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ≥0∞),
                      Measurable Q →
                      (∀ source, Q source ≠ 0 → ∀ edge : M.data.incidence.Edge,
                        ‖(source.1 edge).2‖ ≤ |Real.log scales.epsilon| ^ Cv) →
                      (∀ source, Q source ≠ 0 →
                        (∀ e : ↥M.data.incidence.endEdges, ‖(source.1 e.val).2‖ ≤ X e) ∧
                        (∀ other : TerminalComponent tree, other ≠ terminal →
                          ∀ edge : (terminalData tree other).incidence.Edge,
                            ‖((terminalState tree d
                              (definition73RestrictFixedPhase d M.data.incidence source.1)
                              (definition73RestrictStarPhase d M.data.incidence source.1, source.2)
                              other).1 edge).2‖ ≤ L ^ Cv)) →
                      (∀ source, Q source ≠ 0 →
                        source.2 ∈ definition73RealAssociatedTimeDomain M.data.layers tau) →
                      (∫⁻ source, Q source * ENNReal.ofReal (Real.exp (-2 * gamma *
                          ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(source.1 edge).2‖ ^ 2))
                        ∂schedule.definition73ScheduledRegularJointMeasure presentations scales.epsilon) ≤
                      ∫⁻ spectators : Spectators d (Prod.snd owners) (Prod.fst owners),
                        ∫⁻ anchor : PhasePoint d, ∫⁻ velocity : Velocity d in V,
                          ENNReal.ofReal (scales.epsilon ^ (d - 1)) *
                            ∫⁻ time : ℝ in T, ∫⁻ omega : HardSphere.CollisionNormal d,
                              let partner : PhasePoint d :=
                                (anchor.1 + time • (anchor.2 - velocity) -
                                  scales.epsilon • (omega : Velocity d), velocity)
                              ∫⁻ past : Definition73GrowingHistoryPrefix d M.data.incidence count,
                                ∫⁻ future : Definition73GrowingHistoryPrefix d M.data.incidence
                                    (start + remaining),
                                  ENNReal.ofReal B * Q (D future) *
                                    ENNReal.ofReal (Real.exp (-(gamma / 2) *
                                      ∑ edge ∈ M.data.incidence.endEdges,
                                        ‖((D future).1 edge).2‖ ^ 2))
                                  ∂growingHistorySuffixKernel schedule M.wellFormed.linePathWellFormed
                                    chosen scales.epsilon start remaining
                                    (by have := Fin.isLt index; omega)
                                    (definition73GrowingHistoryAppend count
                                      (past, ((anchor, partner), time)))
                                ∂backwardPrefixKernel schedule M.wellFormed.linePathWellFormed
                                  chosen scales.epsilon count (Nat.le_of_lt (Fin.isLt index))
                                  (topState (Prod.snd owners) (Prod.fst owners) (Ne.symm distinct)
                                    anchor spectators partner)
                              ∂HardSphere.collisionSphereMeasure d := by
  have original := original_real_scale_gaussian_angular_domain_bound
    d layers Gamma dimension tau Cv
  dsimp only at original ⊢
  obtain ⟨constantOne, exponentNonnegative, epsilonPositive, original⟩ := original
  refine ⟨constantOne, exponentNonnegative, epsilonPositive, ?_⟩
  intro scales dimensionEq layersEq positive small ell M lowest highest crossings
    componentClusters clusterParticles clusterRecollisions clauseC presentations gamma
    gammaLower gammaUpper tree schedule terminal three allO L large threshold shapes X radiusOne
  obtain ⟨atom, p, side, H, F, chosen, V, B, one, fixed, slots, free, kind, direct,
    bOne, measurableV, volumeV, clockBound, result⟩ :=
    original scales dimensionEq layersEq positive small ell M lowest highest crossings
      componentClusters clusterParticles clusterRecollisions clauseC presentations gamma
      gammaLower gammaUpper tree schedule terminal three allO L large threshold shapes X radiusOne
  refine ⟨atom, p, side, H, F, chosen, V, B, one, fixed, slots, free, kind, direct,
    bOne, measurableV, volumeV, clockBound, ?_⟩
  obtain ⟨measurableT, volumeT, angular⟩ := result
  refine ⟨measurableT, volumeT, ?_⟩
  intro Q hQ globalCutoff imageCutoff timeSupport
  let bottomEnergy : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ :=
    fun source => ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(source.1 edge).2‖ ^ 2
  let endEnergy : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ :=
    fun source => ∑ edge ∈ M.data.incidence.endEdges, ‖(source.1 edge).2‖ ^ 2
  let compensated : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ≥0∞ :=
    fun source => Q source * ENNReal.ofReal
      (Real.exp (gamma * bottomEnergy source - (gamma / 2) * endEnergy source))
  have measurableCompensated : Measurable compensated :=
    hQ.mul (measurable_compensation gamma)
  have support (source : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
      (nonzero : compensated source ≠ 0) : Q source ≠ 0 := by
    intro zero
    exact nonzero (by simp only [compensated, zero, zero_mul])
  have gammaNonnegative : 0 ≤ gamma :=
    (inv_nonneg.mpr (abs_nonneg (Real.log scales.epsilon))).trans gammaLower
  have sourceBound :
      (∫⁻ source, Q source * ENNReal.ofReal (Real.exp (-2 * gamma * bottomEnergy source))
        ∂schedule.definition73ScheduledRegularJointMeasure presentations scales.epsilon) ≤
      ∫⁻ source, compensated source *
        ENNReal.ofReal (Real.exp (-2 * gamma * bottomEnergy source))
        ∂schedule.definition73ScheduledRegularJointMeasure presentations scales.epsilon := by
    apply lintegral_mono_ae
    filter_upwards [ae_original_allEnd_energy_le_twice_bottom
      schedule M.wellFormed.linePathWellFormed presentations scales.epsilon]
      with source energyBound
    have exponentNonnegative : 0 ≤
        gamma * bottomEnergy source - (gamma / 2) * endEnergy source := by
      have scaled := mul_le_mul_of_nonneg_left energyBound
        (div_nonneg gammaNonnegative (by norm_num : (0 : ℝ) ≤ 2))
      dsimp only [bottomEnergy, endEnergy]
      nlinarith
    have factorOne : (1 : ℝ≥0∞) ≤ ENNReal.ofReal
        (Real.exp (gamma * bottomEnergy source - (gamma / 2) * endEnergy source)) := by
      simpa only [ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (Real.one_le_exp exponentNonnegative)
    have testBound : Q source ≤ compensated source := by
      simpa only [compensated, mul_one] using mul_le_mul_right factorOne (Q source)
    exact mul_le_mul_left testBound _
  have bound := angular compensated measurableCompensated
    (fun source nonzero => globalCutoff source (support source nonzero))
    (fun source nonzero => imageCutoff source (support source nonzero))
    (fun source nonzero => timeSupport source (support source nonzero))
  refine sourceBound.trans (bound.trans_eq ?_)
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
  dsimp only [compensated, bottomEnergy, endEnergy]
  exact compensation_mul_bottom_gaussian _ _ _ _ _

end

end Boltzmann.Molecule.ActualAllEndGaussianAngular
