module

public import Boltzmann.Estimates.ActualDyadicAngularVolume
public import Boltzmann.Estimates.ActualDyadicAngularSupremum

/-!
# Applying the actual dyadic velocity and projected-clock volumes

Choose the actual family ONCE via C2132 and retain all its geometry and
clock facts. Apply C2133 to each member, replace its velocity volume and
B-weighted original clock volume by their already proved explicit bounds,
and only then extract the resulting finite coefficient from the two outer
lower integrals. The complete remaining continuation is kept literally.

All original ends, including fixed and isolated empty ends, stay in the
dyadic index. The same Q, epsilon, presentations, projected signed clocks,
backward kernel and future kernel remain. No source, normalization,
measurability of a supremum, or finite operator-norm premise is added.
No dyadic polynomial absorption or end-count shortcut is used.
This is the actual singleton-O volume application before (9.77), not
P9.9/P8.18/P6.2 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDyadicAngularVolumeApplication

open Classical MeasureTheory ProbabilityTheory Set Section10
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualCutTreeRegularContact ActualTerminalLocalLaws ActualSingletonProjectedClock
open ActualDyadicAngularSupremum ActualDyadicAngularVolume ActualEndDyadicSupremum
open RegularJointBackwardAssembly IntermediateRegularSource FixedTopLiveLineSurface
open BackwardPrefixJoint BackwardPrefixSuccessor GrowingHistorySuffixFactorization
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal ProbabilityTheory BigOperators

noncomputable section

/-- The literal complete remaining continuation after the one angular
volume bound. Both outer native integrals and both dependent history
kernels remain; this is not an arbitrary operator or a supplied norm. -/
def dyadicAngularRemainingSupremum {data : MoleculeData} {wf : data.WellFormed}
    (d : ℕ) (tree : CutTree data wf)
    (schedule : data.incidence.Definition73AtomLinearization)
    (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom)
    (chosen : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (V : Set (Velocity d))
    (n : ↥data.incidence.endEdges → ℕ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) : ℝ≥0∞ :=
  let Qn := ({source : Definition73AllEdgeRealAssociatedVariables d data.incidence |
    ∀ edge : ↥data.incidence.endEdges, ‖(source.1 edge.val).2‖ ≤ (2 : ℝ) ^ n edge}).indicator Q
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
    ∫⁻ anchor : PhasePoint d,
        ⨆ velocity ∈ V, ⨆ time ∈ T, ⨆ omega : HardSphere.CollisionNormal d,
          let partner : PhasePoint d :=
            (anchor.1 + time • (anchor.2 - velocity) -
              epsilon • (omega : Velocity d), velocity)
          ∫⁻ past : Definition73GrowingHistoryPrefix d data.incidence count,
            ∫⁻ future : Definition73GrowingHistoryPrefix d data.incidence (start + remaining),
              Qn (D future)
              ∂growingHistorySuffixKernel schedule wf.linePathWellFormed chosen epsilon
                start remaining (by have := Fin.isLt index; omega)
                (definition73GrowingHistoryAppend count (past, ((anchor, partner), time)))
            ∂backwardPrefixKernel schedule wf.linePathWellFormed chosen epsilon count
              (Nat.le_of_lt (Fin.isLt index))
              (topState (Prod.snd owners) (Prod.fst owners) (Ne.symm distinct)
                anchor spectators partner)

private theorem actual_continuation_le_explicit_volumes
    {data : MoleculeData} {wf : data.WellFormed}
    (d : ℕ) (tree : CutTree data wf)
    (schedule : data.incidence.Definition73AtomLinearization)
    (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom)
    (chosen : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (V : Set (Velocity d)) (B : ℝ)
    (n : ↥data.incidence.endEdges → ℕ) (vHat cHat : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hV : MeasurableSet V) (velocityBound : volume V ≤ ENNReal.ofReal vHat)
    (clockBound : ENNReal.ofReal B * volume (singletonProjectedDomain data.layers tau
      (terminalAtomSigmaEquiv tree (Sigma.mk terminal atom))) ≤ ENNReal.ofReal cHat) :
    dyadicAngularContinuation d tree schedule terminal atom chosen epsilon tau V B n Q ≤
      (ENNReal.ofReal (epsilon ^ (d - 1)) * HardSphere.collisionSphereMeasure d univ *
        ENNReal.ofReal vHat * ENNReal.ofReal cHat) *
          dyadicAngularRemainingSupremum d tree schedule terminal atom chosen epsilon tau V n Q := by
  let T := singletonProjectedDomain data.layers tau
    (terminalAtomSigmaEquiv tree (Sigma.mk terminal atom))
  let K : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ (d - 1)) *
    HardSphere.collisionSphereMeasure d univ * ENNReal.ofReal vHat * ENNReal.ofReal cHat
  have finiteK : K ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (measure_ne_top (HardSphere.collisionSphereMeasure d) univ))
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have coefficient : ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal B *
      volume V * volume T * HardSphere.collisionSphereMeasure d univ ≤ K := by
    calc
      _ = (ENNReal.ofReal (epsilon ^ (d - 1)) * HardSphere.collisionSphereMeasure d univ) *
          volume V * (ENNReal.ofReal B * volume T) := by ac_rfl
      _ ≤ (ENNReal.ofReal (epsilon ^ (d - 1)) * HardSphere.collisionSphereMeasure d univ) *
          ENNReal.ofReal vHat * ENNReal.ofReal cHat :=
        mul_le_mul' (mul_le_mul' le_rfl velocityBound) clockBound
  have angular := dyadicAngularContinuation_le_volume_sup
    d tree schedule terminal atom chosen epsilon tau V B n Q hV
  dsimp only at angular
  refine angular.trans ?_
  change _ ≤ K * dyadicAngularRemainingSupremum
    d tree schedule terminal atom chosen epsilon tau V n Q
  unfold dyadicAngularRemainingSupremum
  rw [← lintegral_const_mul' K _ finiteK]
  apply lintegral_mono
  intro spectators
  dsimp only
  rw [← lintegral_const_mul' K _ finiteK]
  apply lintegral_mono
  intro anchor
  exact mul_le_mul' coefficient le_rfl

/-- The original source is bounded by the same dyadic family's complete
remaining-continuation supremum and its explicit finite velocity/clock
coefficient. All prior geometric and all omitted-clock outputs survive. -/
theorem original_real_scale_dyadic_angular_volume_supremum_bound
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
                  dyadicGaussianConstant gamma ^ M.data.incidence.endEdges.card ≠ ⊤ ∧
                  let K : Index → ℝ≥0∞ := fun n =>
                    ENNReal.ofReal (scales.epsilon ^ (d - 1)) *
                      HardSphere.collisionSphereMeasure d univ *
                      ENNReal.ofReal
                        (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ M.data.incidence.atomCount *
                          L ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                            ((Finset.univ \ ({terminal} : Finset (TerminalComponent tree))).card : ℝ)) *
                          ∏ e : ↥M.data.incidence.endEdges, ((2 : ℝ) ^ n e) ^ d) *
                      ENNReal.ofReal
                        ((((Real.sqrt gamma)⁻¹ * C * (tau.1 : ℝ)) ^ M.data.incidence.atomCount) *
                          |Real.log scales.epsilon| ^
                            (Cstar * ((M.definition71Rho : ℝ) +
                              ((Finset.univ.erase
                                (terminalAtomSigmaEquiv tree (Sigma.mk terminal (atom n)))).card : ℝ))))
                  (∀ n : Index, K n ≠ ⊤) ∧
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
                    dyadicGaussianConstant gamma ^ M.data.incidence.endEdges.card *
                      ⨆ n : Index,
                        (∏ edge : ↥M.data.incidence.endEdges,
                          ENNReal.ofReal (Real.exp
                            (-(gamma / 16) * ((2 : ℝ) ^ n edge) ^ 2))) *
                          (K n * dyadicAngularRemainingSupremum d tree schedule terminal
                            (atom n) (chosen n) scales.epsilon tau (V n) n Q) := by
  have original := original_real_scale_dyadic_angular_supremum_bound
    d layers Gamma dimension tau Cv
  dsimp only at original ⊢
  obtain ⟨constantOne, exponentNonnegative, epsilonPositive, original⟩ := original
  refine ⟨constantOne, exponentNonnegative, epsilonPositive, ?_⟩
  intro scales dimensionEq layersEq positive small ell M lowest highest crossings
    componentClusters clusterParticles clusterRecollisions clauseC presentations gamma
    gammaLower gammaUpper tree schedule terminal three allO L large threshold shapes
  obtain ⟨atom, p, side, H, F, chosen, V, B, geometry, finiteDyadic, bound⟩ :=
    original scales dimensionEq layersEq positive small ell M lowest highest crossings
      componentClusters clusterParticles clusterRecollisions clauseC presentations gamma
      gammaLower gammaUpper tree schedule terminal three allO L large threshold shapes
  refine ⟨atom, p, side, H, F, chosen, V, B, geometry, finiteDyadic, ?_⟩
  constructor
  · intro n
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (measure_ne_top (HardSphere.collisionSphereMeasure d) univ))
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  · intro Q hQ globalCutoff otherCutoff timeSupport
    apply (bound Q hQ globalCutoff otherCutoff timeSupport).trans
    apply mul_le_mul' le_rfl
    apply iSup_mono
    intro n
    obtain ⟨_one, _fixed, _slots, _free, _kind, _direct, _bOne,
      hV, velocityBound, allClocks, _hT, volumeT⟩ := geometry n
    have clockBound := allClocks
      (Finset.univ.erase (terminalAtomSigmaEquiv tree (Sigma.mk terminal (atom n))))
    rw [← volumeT] at clockBound
    exact mul_le_mul' le_rfl
      (actual_continuation_le_explicit_volumes d tree schedule terminal (atom n) (chosen n)
        scales.epsilon tau (V n) (B n) n _ _ Q hV velocityBound clockBound)

end

end Boltzmann.Molecule.ActualDyadicAngularVolumeApplication
