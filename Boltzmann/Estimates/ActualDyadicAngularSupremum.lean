module

public import Boltzmann.Estimates.ActualDyadicAngularConsumer
public import Boltzmann.Estimates.ActualEndDyadicSupremum

/-!
# The actual end-dyadic angular supremum consumer

Keep C2130's once-chosen dyadic family, including the entire original
backward/future continuation, and apply the exact per-original-end
sum-to-supremum bound. The explicit finite coefficient depends on gamma
and the literal original end cardinality; neither is silently replaced.
Positive gamma follows from the original epsilon/inverse-log assumptions.
No additional measurability, finite-mass, normalization, source, or
operator-bound premise is imposed. Empty, fixed and isolated ends stay in
the original dyadic index and every original signed clock is retained.

This is the actual (9.69)->(9.71) supremum step in the existing singleton O
scope, not the remaining operator-word bound or P8.18/P6.2 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDyadicAngularSupremum

open Classical MeasureTheory ProbabilityTheory Set Section10
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualCutTreeRegularContact ActualTerminalLocalLaws ActualSingletonProjectedClock
open ActualDyadicAngularConsumer ActualEndDyadicSupremum
open RegularJointBackwardAssembly IntermediateRegularSource FixedTopLiveLineSurface
open BackwardPrefixJoint BackwardPrefixSuccessor GrowingHistorySuffixFactorization
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal InnerProductSpace ProbabilityTheory BigOperators

noncomputable section

/-- The literal actual angular integral, including the simultaneous cutoff
on ALL original end velocities. This definition supplies every carrier,
reader and full backward/future kernel, not an arbitrary operator argument. -/
def dyadicAngularContinuation {data : MoleculeData} {wf : data.WellFormed}
    (d : ℕ) (tree : CutTree data wf)
    (schedule : data.incidence.Definition73AtomLinearization)
    (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom)
    (chosen : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (V : Set (Velocity d)) (B : ℝ)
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
    ∫⁻ anchor : PhasePoint d, ∫⁻ velocity : Velocity d in V,
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ in T, ∫⁻ omega : HardSphere.CollisionNormal d,
          let partner : PhasePoint d :=
            (anchor.1 + time • (anchor.2 - velocity) -
              epsilon • (omega : Velocity d), velocity)
          ∫⁻ past : Definition73GrowingHistoryPrefix d data.incidence count,
            ∫⁻ future : Definition73GrowingHistoryPrefix d data.incidence (start + remaining),
              ENNReal.ofReal B * Qn (D future)
              ∂growingHistorySuffixKernel schedule wf.linePathWellFormed chosen epsilon
                start remaining (by have := Fin.isLt index; omega)
                (definition73GrowingHistoryAppend count (past, ((anchor, partner), time)))
            ∂backwardPrefixKernel schedule wf.linePathWellFormed chosen epsilon count
              (Nat.le_of_lt (Fin.isLt index))
              (topState (Prod.snd owners) (Prod.fst owners) (Ne.symm distinct)
                anchor spectators partner)
          ∂HardSphere.collisionSphereMeasure d

/-- The same actual dyadic family satisfies the original source bound by
a finite explicit coefficient times its weighted supremum. All family
choices precede Q, and all C2130 geometry and clock bounds are retained. -/
theorem original_real_scale_dyadic_angular_supremum_bound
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
                          dyadicAngularContinuation d tree schedule terminal (atom n) (chosen n)
                            scales.epsilon tau (V n) (B n) n Q := by
  have original := original_real_scale_dyadic_angular_bound
    d layers Gamma dimension tau Cv
  dsimp only at original ⊢
  obtain ⟨constantOne, exponentNonnegative, epsilonPositive, original⟩ := original
  refine ⟨constantOne, exponentNonnegative, epsilonPositive, ?_⟩
  intro scales dimensionEq layersEq positive small ell M lowest highest crossings
    componentClusters clusterParticles clusterRecollisions clauseC presentations gamma
    gammaLower gammaUpper tree schedule terminal three allO L large threshold shapes
  obtain ⟨atom, p, side, H, F, chosen, V, B, geometry, bound⟩ :=
    original scales dimensionEq layersEq positive small ell M lowest highest crossings
      componentClusters clusterParticles clusterRecollisions clauseC presentations gamma
      gammaLower gammaUpper tree schedule terminal three allO L large threshold shapes
  have epsilonSmall : scales.epsilon < 1 := by
    apply lt_of_le_of_lt (small.trans (min_le_left _ _))
    apply Real.exp_lt_one_iff.mpr
    have gammaNat : (0 : ℝ) ≤ (Gamma : ℝ) := Nat.cast_nonneg Gamma
    linarith
  have gammaPositive : 0 < gamma :=
    (inv_pos.mpr (abs_pos.mpr
      (Real.log_ne_zero_of_pos_of_ne_one positive (ne_of_lt epsilonSmall)))).trans_le gammaLower
  refine ⟨atom, p, side, H, F, chosen, V, B, geometry,
    ENNReal.pow_ne_top (dyadicGaussianConstant_ne_top gammaPositive), ?_⟩
  intro Q hQ globalCutoff otherCutoff timeSupport
  let J : (↥M.data.incidence.endEdges → ℕ) → ℝ≥0∞ := fun n =>
    dyadicAngularContinuation d tree schedule terminal (atom n) (chosen n)
      scales.epsilon tau (V n) (B n) n Q
  have sourceBound :
      (∫⁻ source, Q source * ENNReal.ofReal (Real.exp (-2 * gamma *
          ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖(source.1 edge).2‖ ^ 2))
        ∂schedule.definition73ScheduledRegularJointMeasure presentations scales.epsilon) ≤
      ∑' n : ↥M.data.incidence.endEdges → ℕ,
        (∏ edge : ↥M.data.incidence.endEdges,
          ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ n edge) ^ 2))) * J n :=
    bound Q hQ globalCutoff otherCutoff timeSupport
  exact sourceBound.trans
    (allEnd_tsum_product_gaussian_mul_le_pow_mul_iSup M.data.incidence gamma J)

end

end Boltzmann.Molecule.ActualDyadicAngularSupremum
