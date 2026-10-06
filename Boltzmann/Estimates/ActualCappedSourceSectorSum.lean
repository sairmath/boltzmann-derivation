module

public import Boltzmann.Estimates.ActualSpatialDyadicRemainder
public import Boltzmann.Estimates.ActualCappedSourceSectorIdentity
public import Boltzmann.Estimates.ActualMixedLiteralDyadicClockVolume

/-!
# The actual original capped spatial-sector source sum is finite

The original real-scale clock/Y factory is invoked at the canonical
real scales of the SAME ctx epsilon and layer count. Its actual choices
are fixed once before all sector events. The cap is read from those
literal events, not supplied as a support law.
C2517 identifies the complete graph test pointwise with the actual C855
capped test, and C2516 bounds its all-alpha/dyadic remainder internally.

Every summand is the original normalized full regular associated integral
with ctx.tau, ctx.data.fA, original labels, initial links and epsilon.
The original real crossing/cluster/recollision/forest and unselected
terminal-shape hypotheses remain. No natural/real cap equality, arbitrary
matching/estimate premise, global spatial cover, cap-tail deletion or
sharp epsilon gain is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualCappedSourceSectorSum

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule Section10
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedSelectedTerminalMap
open ActualMixedUnweightedTrace ActualTerminalNamedAngularSource
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualLiteralCapEvent ActualBottomSectorTrace ActualCappedSectorConsumer
open ActualSpatialDyadicRemainder ActualCappedSourceSectorIdentity
open scoped ENNReal BigOperators

noncomputable section

/-- Consume the actual original clock/Y factory and the actual finite
spatial/dyadic remainder for the SAME literal capped sector sources.
Only a SUM of original sector integrals is claimed, not global coverage. -/
theorem original_capped_source_sector_sum_lt_top {d : ℕ}
    (ctx : MainEstimateCommonContext d) (dimension : 2 ≤ d) (Cv : ℝ) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (ctx.parameters.Gamma : ℝ))
    let epsilon0 := min
      (min (Real.exp (-((ctx.parameters.Gamma : ℝ) + 2)))
        (Real.exp (-max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (ctx.layerCount : ℝ)) ^ 2))
          (ctx.parameters.tau.1 : ℝ)⁻¹))))
      (Real.exp (-max 3 ((6 * Real.exp (2 * Real.pi)) ^ (9 * d))))
    let scales := RealScaleSequence.ofParameters d ctx.layerCount ctx.parameters.epsilon
    ctx.parameters.epsilon ≤ epsilon0 →
      ∀ (ell : PositiveCumulantLayerIndex ctx.layerCount) (M : LabeledMolecule)
        (lowest : M.data.layers.bounds.ellLo = 1)
        (_highest : M.data.layers.bounds.ellHi = ell.1)
        (_crossings : ∀ layer : AtomLayer M.data.layers.bounds,
          ((M.data.layers.linesCrossingAt layer).card : ℝ) ≤ scales.A layer.1)
        (_componentClusters : ∀ (layer : AtomLayer M.data.layers.bounds)
          (component : M.data.ExactLayerComponent layer),
          (M.data.exactLayerComponentClusterNumber layer component : ℝ) <
            scales.Lambda layer.1)
        (_clusterParticles : ∀ (layer : AtomLayer M.data.layers.bounds)
          (cluster : M.data.ExactLayerCluster layer),
          (M.data.exactLayerClusterParticleNumber layer cluster : ℝ) ≤ scales.Lambda layer.1)
        (_clusterRecollisions : ∀ (layer : AtomLayer M.data.layers.bounds)
          (cluster : M.data.ExactLayerCluster layer),
          M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
            (ctx.parameters.Gamma : ℤ))
        (_clauseC : M.data.ExactDefinition320ClauseC M.wellFormed)
        (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
        (gamma : ℝ)
        (_gammaLower : |Real.log ctx.parameters.epsilon|⁻¹ ≤ gamma)
        (_gammaUpper : gamma ≤ 1) (_comparison : 2 * gamma ≤ 2 * ctx.beta / 5)
        (_h61 : ∀ previous : ℕ, previous < ell.1 → CommonProposition61At ctx previous)
        (bolConstant horizonTime : ℝ)
        (gradientBound : ℝ → ℝ → ℝ → TimeDependentDensity d → Prop)
        (_standing : StandingBolBound ctx.beta bolConstant horizonTime ctx.solution gradientBound)
        (_horizon : ctx.time ctx.layerCount ≤ horizonTime)
        (tree : CutTree M.data M.wellFormed) (selection : Selection tree)
        (full : M.data.IsFull) (schedule : M.data.incidence.Definition73AtomLinearization)
        (_shapes : ∀ terminal : TerminalComponent tree,
          terminal ∉ selectedTerminalComponents selection →
          (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
            (terminalData tree terminal).incidence.atomCount = 0)
        (labels : NormalizedLineLabeling M.data.incidence)
        (initialLinks : AdmissibleInitialLinkFactor (d := d) M.wellFormed labels
          ctx.parameters.epsilon)
        (event : Set (Definition73RealAssociatedVariables d M.data.incidence)),
        MeasurableSet event →
        let lowestPositive : 1 ≤ M.data.layers.bounds.ellLo := by omega
        let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
        let base := fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input full lowestPositive labels
            ctx.parameters.tau ctx.data.fA initialLinks) input)
        let L := |Real.log ctx.parameters.epsilon| ^ Cv
        (∑' alpha : M.data.incidence.BottomEnd → (Fin d → ℤ),
          schedule.definition73FullRegularAssociatedLIntegral full
            M.wellFormed.linePathWellFormed presentations ctx.parameters.epsilon
            (((event ∩ fullAllEdgeVelocityCap full d L) ∩
              chart ⁻¹' originalBottomCellSector ctx M.data lowestPositive alpha).indicator base)) < ∞ := by
  intro c A epsilon0 scales small ell M lowest highest crossings componentClusters
    clusterParticles clusterRecollisions clauseC presentations gamma gammaLower gammaUpper
    comparison h61 bolConstant horizonTime gradientBound standing horizon tree selection
    full schedule shapes labels initialLinks event eventMeasurable lowestPositive chart base L
  let C := Real.exp (64 * A ^ 3) * c
  let K : ℝ := ((2 * (((10 * d) ^ 2) ^ ctx.layerCount * (10 * d) + 1) + 1 : ℕ) : ℝ)
  let Cstar := max (max 0 Cv + 2) (K + 1)
  have original :=
    ActualMixedLiteralDyadicClockVolume.original_real_scale_literal_dyadic_clock_volume_bound
      d ctx.layerCount ctx.parameters.Gamma dimension ctx.parameters.tau Cv
  dsimp only at original
  obtain ⟨_constantOne, _exponentNonnegative, _epsilonPositive, factory⟩ := original
  obtain ⟨_B, _bOne, _clocks, word⟩ := factory scales rfl rfl
    ctx.parameters.epsilon_positive small ell M lowest highest crossings componentClusters
    clusterParticles clusterRecollisions clauseC presentations gamma gammaLower gammaUpper
  obtain ⟨choices, orientations, _incoming, word⟩ := word tree selection full schedule
  have gammaPositive : 0 < gamma :=
    (inv_pos.mpr (abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one
      ctx.parameters.epsilon_positive (ne_of_lt ctx.parameters.epsilon_lt_one)))).trans_le gammaLower
  have nonnegative : 0 ≤ L := Real.rpow_nonneg (abs_nonneg _) Cv
  let selected := selectedTerminalComponents selection
  let normals := Measure.pi (fun _ : ↥selected => HardSphere.collisionSphereMeasure d)
  let clockBound := ENNReal.ofReal
    (((Real.sqrt gamma)⁻¹ * C * (ctx.parameters.tau.1 : ℝ)) ^ M.data.incidence.atomCount *
      |Real.log ctx.parameters.epsilon| ^ (Cstar * ((M.definition71Rho : ℝ) +
        ((Finset.univ \ selectedOriginalAtoms selection).card : ℝ))))
  let Ybound := fun n : ↥M.data.incidence.endEdges → ℕ => ENNReal.ofReal
    (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ M.data.incidence.atomCount *
      |Real.log ctx.parameters.epsilon| ^
        ((1 + 8 * (d : ℝ) * max 0 Cv) * ((Finset.univ \ selected).card : ℝ)) *
      ∏ edge : ↥M.data.incidence.endEdges, ((2 : ℝ) ^ n edge) ^ d)
  let sectorEvent := fun alpha : M.data.incidence.BottomEnd → (Fin d → ℤ) =>
    (event ∩ fullAllEdgeVelocityCap full d L) ∩
      chart ⁻¹' originalBottomCellSector ctx M.data lowestPositive alpha
  let J := fun (alpha : M.data.incidence.BottomEnd → (Fin d → ℤ))
      (n : ↥M.data.incidence.endEdges → ℕ) (omega : ↥selected → HardSphere.CollisionNormal d)
      (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d) =>
    let theta := (terminalCoordinates selection d).symm
      (fun terminal => (time terminal, (omega terminal, velocity terminal)))
    normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
      (cappedSectorLiteralTest ctx M.data M.wellFormed full lowestPositive labels initialLinks
        alpha gamma selection choices orientations theta presentations event n L)
  let remainder := fun (alpha : M.data.incidence.BottomEnd → (Fin d → ℤ))
      (n : ↥M.data.incidence.endEdges → ℕ) =>
    ∫⁻ omega, Ybound n * clockBound * (⨆ time, ⨆ velocity, J alpha n omega time velocity) ∂normals
  let weight := fun n : ↥M.data.incidence.endEdges → ℕ =>
    ∏ edge : ↥M.data.incidence.endEdges,
      ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ n edge) ^ 2))
  obtain ⟨_supremumBound, sumBound, _supremumFinite, sumFinite, sums⟩ :=
    exists_actual_spatial_dyadic_remainder_bounds ctx M full lowestPositive labels initialLinks
      gamma gammaPositive comparison C Cstar Cv ell.1 highest.le (Finset.mem_Icc.mp ell.2).2
      h61 bolConstant horizonTime gradientBound standing horizon selection (by omega)
      ctx.parameters.epsilon_positive L nonnegative
  have sumBounded : (∑' alpha : M.data.incidence.BottomEnd → (Fin d → ℤ),
      ∑' n : ↥M.data.incidence.endEdges → ℕ, weight n * remainder alpha n) ≤ sumBound :=
    (sums choices orientations presentations event).2
  have each (alpha : M.data.incidence.BottomEnd → (Fin d → ℤ)) :
      schedule.definition73FullRegularAssociatedLIntegral full
        M.wellFormed.linePathWellFormed presentations ctx.parameters.epsilon
        ((sectorEvent alpha).indicator base) ≤
      ∑' n : ↥M.data.incidence.endEdges → ℕ, weight n * remainder alpha n := by
    have measurableEvent : MeasurableSet (sectorEvent alpha) :=
      (eventMeasurable.inter (measurableSet_fullAllEdgeVelocityCap full d L)).inter
        ((measurableSet_originalBottomCellSector ctx M.data lowestPositive alpha).preimage
          chart.measurable)
    have cutoff (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
        (nonzero : (sectorEvent alpha).indicator base (chart.symm state) ≠ 0)
        (edge : M.data.incidence.Edge) : ‖(state.1 edge).2‖ ≤ L := by
      have member : chart.symm state ∈ sectorEvent alpha := by
        by_contra outside
        exact nonzero (Set.indicator_of_notMem outside _)
      have cap := member.1.2 edge
      change ‖((chart (chart.symm state)).1 edge).2‖ ≤ L at cap
      simpa only [chart.apply_symm_apply] using cap
    have sourceBound := (word shapes lowestPositive labels ctx.data.fA initialLinks
      (sectorEvent alpha) measurableEvent cutoff).1
    let originalJ := fun (n : ↥M.data.incidence.endEdges → ℕ)
        (omega : ↥selected → HardSphere.CollisionNormal d)
        (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d) =>
      let theta := (terminalCoordinates selection d).symm
        (fun terminal => (time terminal, (omega terminal, velocity terminal)))
      normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
        (fun obs => if (parameterProjection selection d theta, obs.2) ∈
            readbackGraph selection choices orientations full d ctx.parameters.epsilon presentations
          then ({state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
            ∀ edge : ↥M.data.incidence.endEdges,
              ‖(state.1 edge.1).2‖ ≤ (2 : ℝ) ^ n edge}).indicator
            (fun state => (sectorEvent alpha).indicator base (chart.symm state) *
              ENNReal.ofReal (Real.exp (2 * gamma *
                ∑ bottom ∈ M.data.incidence.bottomEndEdges, ‖(state.1 bottom).2‖ ^ 2))) obs.2
          else 0)
    have sameJ : originalJ = J alpha := by
      funext n omega time velocity
      dsimp only [originalJ, J]
      apply congrArg (normalizedUnweightedTracePairing selection choices full d
        ctx.parameters.epsilon ((terminalCoordinates selection d).symm
          (fun terminal => (time terminal, (omega terminal, velocity terminal)))))
      exact original_capped_source_sector_test_eq ctx M.data M.wellFormed full lowestPositive
        labels initialLinks alpha gamma selection choices orientations
        ((terminalCoordinates selection d).symm
          (fun terminal => (time terminal, (omega terminal, velocity terminal))))
        presentations event n L
    change schedule.definition73FullRegularAssociatedLIntegral full
      M.wellFormed.linePathWellFormed presentations ctx.parameters.epsilon
      ((sectorEvent alpha).indicator base) ≤
      ∑' n : ↥M.data.incidence.endEdges → ℕ, weight n *
        (∫⁻ omega, Ybound n * clockBound *
          (⨆ time, ⨆ velocity, originalJ n omega time velocity) ∂normals) at sourceBound
    rw [sameJ] at sourceBound
    exact sourceBound
  exact (ENNReal.tsum_le_tsum each).trans_lt (sumBounded.trans_lt sumFinite)

end

end Boltzmann.Estimates.ActualCappedSourceSectorSum
