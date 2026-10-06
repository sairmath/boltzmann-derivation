module

public import Boltzmann.Estimates.ActualCExternalClockBox
public import Boltzmann.Estimates.ActualUniformSpatialSectors

/-!
# Actual FIRST/LAST C clock gain for the literal capped sector

The actual C855 test consumes the original two-clock event through the
native boxed C law. The remaining bound is constructed before alpha,
geometry, selected coordinates and the clock exponent, using the unchanged
inherited radius field and a center-uniform bound. No finite-tail premise,
source equality, physical goodness classifier or global coverage is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualCClockSectorGain

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource
open ActualMixedNormalAngularPrefix ActualMixedUnweightedTrace
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualGeneralFreeFullness ActualNativeFreeSpine
open ActualFreeOriginalPositionTube ActualFreeSpatialBoxDescent ActualOriginalClockHorizon
open ActualBottomSectorTrace ActualBottomLocalizationWeights ActualCappedSectorConsumer
open ActualUniformSpatialSectors
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "S" => (Finset.univ.erase site)
local notation "A" => generalCutOutputData source wf S true
local notation "B" => generalCutOutputData source wf S false
local notation "awf" => generalCutOutputData_wellFormed source wf S true

/-- The SAME literal input has its original spatial coefficient and exact
two-clock gain, with a genuinely finite remaining bound chosen before
every original sector, native geometry, selected parameter and clock window. -/
theorem exists_collisionKeep_clock_sector_gain_bound {d : ℕ}
    (ctx : MainEstimateCommonContext d)
    (full : source.IsFull) (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels ctx.parameters.epsilon)
    (gamma : ℝ) (comparison : 2 * gamma ≤ 2 * ctx.beta / 5)
    (ell : ℕ) (highest : source.layers.bounds.ellHi ≤ ell) (layer : ell ≤ ctx.layerCount)
    (h61 : ∀ previous : ℕ, previous < ell → CommonProposition61At ctx previous)
    (bolConstant horizonTime : ℝ)
    (gradientBound : ℝ → ℝ → ℝ → TimeDependentDensity d → Prop)
    (standing : StandingBolBound ctx.beta bolConstant horizonTime ctx.solution gradientBound)
    (horizon : ctx.time ctx.layerCount ≤ horizonTime)
    (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (free : CutTree (A) (awf)) (next : Selection free)
    (hd : 0 < d) (he : 0 < ctx.parameters.epsilon) (L : ℝ) (hL : 0 ≤ L) :
    ∃ tailBound : ℝ≥0∞, tailBound < ∞ ∧
      ∀ (alpha : source.incidence.BottomEnd → (Fin d → ℤ))
        (geometry : CGeometry source site) (choices : Choices next)
        (orientations : Orientations next) (theta : Angles next d)
        (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
        (event : Set (Definition73RealAssociatedVariables d source.incidence))
        (n : ↥source.incidence.endEdges → ℕ) (other : (A).incidence.Atom) (upsilon : ℝ),
      normalizedUnweightedTracePairing (.collisionKeep wf site kind shape free next)
          (geometry, choices) full d ctx.parameters.epsilon theta
          (cappedSectorLiteralTest ctx source wf full lowest labels initialLinks alpha gamma
            (.collisionKeep wf site kind shape free next) (geometry, choices) orientations theta
            presentations (event ∩ {input | |input.2 site - input.2
              (generalCutOutputAtomEquiv source wf S true other).val| ≤
                ctx.parameters.epsilon ^ upsilon}) n L) ≤
        bottomLocalizationCoefficient ctx source lowest alpha *
          ((ENNReal.ofReal (2 * L) * ENNReal.ofReal (2 * ctx.parameters.epsilon ^ upsilon) *
            HardSphere.collisionSphereMeasure d Set.univ *
            volume (Metric.closedBall (0 : Velocity d) L)) * tailBound) := by
  let radius : source.incidence.Edge → ℝ := fun edge =>
    originalLineTubeRadius d source wf.linePathWellFormed ctx.parameters.tau L
      (source.incidence.lineOfEdge edge)
  obtain ⟨tailBound, finite, uniform⟩ := exists_center_uniform_box_trace_bound
    next hd he ctx.parameters.tau L hL
    (generalCutOutput_free_isFull source wf S full)
    (radius ∘ originalFreeEdge source wf S full)
  refine ⟨tailBound, finite, ?_⟩
  intro alpha geometry choices orientations theta presentations event n other upsilon
  let center : source.incidence.Edge → Position d := fun edge => latticePosition
    (alpha (wf.linePathWellFormed.lineEnds.bottomEndOf (source.incidence.lineOfEdge edge)))
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  let goodEvent := event ∩ {input : Definition73RealAssociatedVariables d source.incidence |
    |input.2 site - input.2 (generalCutOutputAtomEquiv source wf S true other).val| ≤
      ctx.parameters.epsilon ^ upsilon}
  let boxed : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
    {output | (parameterProjection (.collisionKeep wf site kind shape free next) d theta,
        output) ∈ readbackGraph (.collisionKeep wf site kind shape free next)
          (geometry, choices) orientations full d ctx.parameters.epsilon presentations ∧
      output ∈ edgePositionBox source.incidence center radius ∧
      output.2 ∈ definition73RealAssociatedTimeDomain source.layers ctx.parameters.tau ∧
      (∀ edge : source.incidence.Edge, ‖(output.1 edge).2‖ ≤ L) ∧
      |output.2 site - output.2
        (generalCutOutputAtomEquiv source wf S true other).val| ≤
          ctx.parameters.epsilon ^ upsilon ∧ chart.symm output ∈ event}
  let child := canonicalFamily (awf)
  have tail := uniform (center ∘ originalFreeEdge source wf S full)
    choices orientations theta child Set.univ
  have step := ActualCExternalClockBox.collisionKeep_external_clock_box_graph_bound
    source wf site full kind shape free next geometry choices orientations hd he
    ctx.parameters.tau L hL other upsilon center radius presentations child event theta
  have bounded := step.trans (mul_le_mul' le_rfl
    (by simpa only [Set.mem_univ, and_true] using tail))
  have wholeBound : normalizedUnweightedTracePairing
      (.collisionKeep wf site kind shape free next) (geometry, choices) full d
      ctx.parameters.epsilon theta
      (fun obs => (originalCappedSector ctx source wf full lowest alpha
        (.collisionKeep wf site kind shape free next) (geometry, choices) orientations theta
        presentations goodEvent n L).indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤
      normalizedUnweightedTracePairing (.collisionKeep wf site kind shape free next)
        (geometry, choices) full d ctx.parameters.epsilon theta
        (fun obs => boxed.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) := by
    apply ActualUnweightedFluxDomination.normalizedUnweightedTracePairing_mono
      (.collisionKeep wf site kind shape free next) d ctx.parameters.epsilon
      full (geometry, choices) theta
    intro obs
    by_cases member : obs.2 ∈ originalCappedSector ctx source wf full lowest alpha
        (.collisionKeep wf site kind shape free next) (geometry, choices) orientations theta
        presentations goodEvent n L
    · have box : obs.2 ∈ edgePositionBox source.incidence center radius := by
        intro edge
        exact original_edge_position_fixed_tube_of_sector ctx source wf.linePathWellFormed
          lowest alpha presentations obs.2 member.1.1 member.2.1 member.2.2.1
          L hL member.2.2.2.1 edge
      have clock : |obs.2.2 site - obs.2.2
          (generalCutOutputAtomEquiv source wf S true other).val| ≤
            ctx.parameters.epsilon ^ upsilon := member.2.2.2.2.2.2
      have boxedMember : obs.2 ∈ boxed :=
        ⟨member.1, box, member.2.2.1, member.2.2.2.1, clock, member.2.2.2.2.2.1⟩
      rw [Set.indicator_of_mem member, Set.indicator_of_mem boxedMember]
    · rw [Set.indicator_of_notMem member]
      exact bot_le
  have compensated := capped_sector_trace_le_coefficient_mul_whole_trace
    ctx source wf full lowest labels initialLinks alpha gamma comparison ell highest layer
    h61 bolConstant horizonTime gradientBound standing horizon
    (.collisionKeep wf site kind shape free next) (geometry, choices) orientations theta
    presentations goodEvent n L
  exact compensated.trans (mul_le_mul' le_rfl (wholeBound.trans bounded))

end

end Boltzmann.Estimates.ActualCClockSectorGain
