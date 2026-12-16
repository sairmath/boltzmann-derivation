module

public import Boltzmann.Estimates.ActualSourceSelectedFluxGaussian
public import Boltzmann.Molecule.ActualAngularSourceMajorant
public import Boltzmann.Molecule.ActualThreeOriginalAtomReadback
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence

/-!
# The actual original Gaussian inside its complete angular integral

Paper (9.67)--(9.68): consume the actual selected-flux Gaussian bound,
not a supplied source domination. The angular family is chosen once before
Q; its SAME original joint source has exact construction-choice equality.
Actual source contact supplies the terminal incoming-pair and clock
readback, so the original singleton flux is the observed native flux.

The common real-scale constants and every original omitted-clock estimate
are retained, with the SAME B chosen for that family before Q or source
points. The original integral has only Q times its Gaussian, never an
extra flux. The angular majorant removes precisely its existing selected
flux while retaining all backward/future kernels and the complete Q.
There is no assumption Q <= 1, source identity, energy/copy certificate,
unweighted angular AE assertion, or normalization of future mass.
Full (9.74), remaining-operator composition and P8.18 are not asserted.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSourceGaussianAngularConsumer

open Classical MeasureTheory ProbabilityTheory Section10
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualCutTreeRegularContact ActualTerminalLocalLaws ActualThreeOriginalAtomReadback
open ActualAngularSourceMajorant ActualSourceSelectedFluxGaussian
open RegularJointBackwardAssembly IntermediateRegularSource FixedTopLiveLineSurface
open BackwardPrefixJoint BackwardPrefixSuccessor GrowingHistorySuffixFactorization
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal InnerProductSpace ProbabilityTheory BigOperators

noncomputable section

private theorem measurable_bottom_gaussian
    {M : RawIncidence} {d : ℕ} (rate : ℝ) :
    Measurable (fun source : Definition73AllEdgeRealAssociatedVariables d M =>
      ENNReal.ofReal (Real.exp (rate *
        ∑ edge ∈ M.bottomEndEdges, ‖(source.1 edge).2‖ ^ 2))) := by
  have energy : Measurable
      (fun source : Definition73AllEdgeRealAssociatedVariables d M =>
        ∑ edge ∈ M.bottomEndEdges, ‖(source.1 edge).2‖ ^ 2) := by
    apply Finset.measurable_sum
    intro edge _member
    fun_prop
  exact ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (measurable_const.mul energy))

/-- The first original Gaussian estimate is an actual complete angular
application. All P9.8 constants and clock bounds are retained; the helper's
source-flux majorization is derived from the OWN scheduled source and
literal terminal readback, rather than supplied by the caller. -/
theorem original_real_scale_gaussian_angular_bound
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
              (terminal : TerminalComponent tree)
              (atom : (terminalData tree terminal).incidence.Atom)
              (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentation atom),
              (terminalData tree terminal).incidence.atomKind atom = .O →
              ∃ (chosen : M.data.incidence.Definition73AtomBranchPresentationFamily)
                (B : ℝ),
                Direct (terminalPresentations tree chosen terminal atom) p ∧ 1 ≤ B ∧
                (∀ omitted : Finset M.data.incidence.Atom,
                  ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
                    M.data.layers tau omitted) ≤
                    ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * C * (tau.1 : ℝ)) ^
                      M.data.incidence.atomCount * |Real.log scales.epsilon| ^
                        (Cstar * ((M.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
                let original := terminalAtomSigmaEquiv tree (Sigma.mk terminal atom)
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
                  (∫⁻ source, Q source * ENNReal.ofReal (Real.exp (-2 * gamma *
                      ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(source.1 edge).2‖ ^ 2))
                    ∂schedule.definition73ScheduledRegularJointMeasure presentations scales.epsilon) ≤
                  ∫⁻ spectators : Spectators d (Prod.snd owners) (Prod.fst owners),
                    ∫⁻ anchor : PhasePoint d, ∫⁻ velocity : Velocity d,
                      ENNReal.ofReal (scales.epsilon ^ (d - 1)) *
                        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
                          let partner : PhasePoint d :=
                            (anchor.1 + time • (anchor.2 - velocity) -
                              scales.epsilon • (omega : Velocity d), velocity)
                          ∫⁻ past : Definition73GrowingHistoryPrefix d M.data.incidence count,
                            ∫⁻ future : Definition73GrowingHistoryPrefix d M.data.incidence
                                (start + remaining),
                              ENNReal.ofReal B * Q (D future) *
                                ENNReal.ofReal (Real.exp (-gamma *
                                  ∑ edge ∈ M.data.incidence.bottomEndEdges,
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
  have prefactors := original_real_scale_selected_flux_gaussian
    d layers Gamma dimension tau Cv
  dsimp only at prefactors ⊢
  obtain ⟨constantOne, exponentNonnegative, epsilonPositive, prefactors⟩ := prefactors
  refine ⟨constantOne, exponentNonnegative, epsilonPositive, ?_⟩
  intro scales dimensionEq layersEq positive small ell M lowest highest crossings
    componentClusters clusterParticles clusterRecollisions clauseC presentations gamma
    gammaLower gammaUpper tree schedule terminal atom p kind
  have hd : 0 < d := by omega
  obtain ⟨chosen, direct, angular⟩ :=
    exists_angular_majorant_of_source_flux_bound tree schedule presentations terminal atom
      p kind hd positive
  obtain ⟨B, bOne, fluxBound, clockBound⟩ :=
    prefactors scales dimensionEq layersEq positive small ell M lowest highest
      crossings componentClusters clusterParticles clusterRecollisions clauseC
      chosen gamma gammaLower gammaUpper
  refine ⟨chosen, B, direct, bOne, clockBound, ?_⟩
  dsimp only at angular ⊢
  intro Q hQ cutoff
  let energy : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ :=
    fun source => ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(source.1 edge).2‖ ^ 2
  let weighted : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ≥0∞ :=
    fun source => Q source * ENNReal.ofReal (Real.exp (-2 * gamma * energy source))
  let upper : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ≥0∞ :=
    fun source => ENNReal.ofReal B * Q source *
      ENNReal.ofReal (Real.exp (-gamma * energy source))
  have hweighted : Measurable weighted := hQ.mul (measurable_bottom_gaussian (-2 * gamma))
  have hupper : Measurable upper :=
    (measurable_const.mul hQ).mul (measurable_bottom_gaussian (-gamma))
  apply angular weighted upper hweighted hupper
  have sameSource := schedule.definition73ScheduledRegularJointMeasure_eq_of_choices
    (d := d) schedule M.wellFormed.linePathWellFormed presentations chosen scales.epsilon
  rw [sameSource]
  filter_upwards [fluxBound schedule,
    ae_scheduledRegularJointMeasure_terminal_atom_readback tree d schedule chosen scales.epsilon]
    with source bound read
  by_cases nonzero : Q source = 0
  · simp only [weighted, upper, nonzero, zero_mul, mul_zero, le_refl]
  · let original := terminalAtomSigmaEquiv tree (Sigma.mk terminal atom)
    have single := bound (cutoff source nonzero) ({original} : Finset M.data.incidence.Atom)
    simp only [Finset.prod_singleton] at single
    have incoming : p.incomingPhasePair
        (terminalState tree d (definition73RestrictFixedPhase d M.data.incidence source.1)
          (definition73RestrictStarPhase d M.data.incidence source.1, source.2) terminal).1 =
        (chosen original).incomingPhasePair source.1 :=
      (incomingPhasePair_eq_of_direct direct _).symm.trans (read terminal atom).2.2.1
    have clock := (read terminal atom).2.1
    dsimp only [weighted, upper]
    rw [clock, incoming]
    have scaled := mul_le_mul_right single (Q source)
    rw [mul_left_comm (Q source), ← mul_assoc (Q source) (ENNReal.ofReal B),
      mul_comm (Q source) (ENNReal.ofReal B)] at scaled
    exact scaled

end

end Boltzmann.Molecule.ActualSourceGaussianAngularConsumer
