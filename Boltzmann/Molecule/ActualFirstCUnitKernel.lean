module

public import Boltzmann.Molecule.ActualNormalCRecoveredStep
public import Boltzmann.Molecule.ActualOneFixedTopTimeWindowBound
public import Boltzmann.Molecule.Definition814GeneralCutRecoveredOutputCoordinates

/-!
# The actual FIRST-C kept kernel on the original clock/cap unit test

The original complete strict clock domain and ALL-original-edge speed cap
are pulled through the existing recovery at the SAME current free state.
An exact own-native fixed-top readback event is inserted, estimated by
the existing one-fixed-top theorem, then removed by that kernel's own
AE law. No source AE fact is moved to a different measure.

The actual copied fixed edge reads a free STAR anchor. Thus the original
cap bounds it without a regular-free-state premise. Child STAR coordinates
and the signed child clock are recovered pointwise. The existing top
estimate handles C clock reflection with unchanged window volume and
velocity norms. The bound keeps the single child epsilon factor,
unnormalized sphere mass, one velocity-ball volume and exactly one original
layer width. It is not an all-word gain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFirstCUnitKernel

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutAnchorFree
open GeneralCutRawStateRecovery GeneralCutRecoveredOutputCoordinates
open RetainedFixedTopDisintegration ActualNormalCNativeState
open ActualNativeFreeSpine ActualNormalCFixedReadback ActualNormalCRecoveredStep
open ActualTopCCopiedAnchor (copiedTop)
open scoped ENNReal NNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "S" => (Finset.univ.erase site)
local notation "A" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "B" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "bwf" => generalCutOutputData_wellFormed source wf S false

private theorem recovered_cap_top
    (full : source.IsFull) {d : ℕ} (L : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (A))
    (child : Definition73AllEdgeRealAssociatedVariables d (B))
    (readback : fixedTopReader child = copiedTop source wf site full state)
    (cap : ∀ edge : source.incidence.Edge,
      ‖((recoverOriginalCutPair source wf S d (state, child)).1 edge).2‖ ≤ L)
    (edge : (B).TopEnd) : ‖(child.1 edge.val).2‖ ≤ L := by
  by_cases fixed : edge.val ∈ (B).fixedEndEdges
  · let fixedEdge : FixedTopEdge (B) := ⟨edge, fixed⟩
    obtain ⟨edgeClass, _copy, _named, anchor⟩ :=
      ReviewerP814MixedTwoNativeInsertion.anchored_full_fixed_output_edge_reads_free_anchor
        source wf full S d (definition73RestrictStarPhase d (A) state.1, state.2)
        ⟨edge.val, fixed⟩
    let star := generalCutAnchorFreeStar source wf S edgeClass
    change copiedTop source wf site full state fixedEdge = state.1 star.val at anchor
    have recovered := recoverOriginalCutPair_free_star source wf S (state, child) star
    have bounded := cap (generalCutOutputOriginalStarSumEquiv source wf S (Sum.inl star)).val
    rw [recovered] at bounded
    have fixedRead := congrFun readback fixedEdge
    change child.1 edge.val = copiedTop source wf site full state fixedEdge at fixedRead
    rw [fixedRead, anchor]
    exact bounded
  · have starMember : edge.val ∈ (B).starEdges := by
      by_contra notStar
      exact fixed (((B).not_mem_starEdges_iff_mem_fixedEndEdges edge.val).mp notStar)
    let star : Definition73StarEdge (B) := ⟨edge.val, starMember⟩
    have recovered := recoverOriginalCutPair_fixed_star source wf S (state, child) star
    have bounded := cap (generalCutOutputOriginalStarSumEquiv source wf S (Sum.inr star)).val
    rw [recovered] at bounded
    exact bounded

/-- The original clock/cap unit test on one actual FIRST-C kept block is
bounded for EVERY current free state. No speed bound on that supplied
state or its copied tuple is assumed separately. All original clocks,
empty components and the child epsilon factor remain unchanged. -/
theorem stepKernel_original_clock_cap_unit_bound
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).PieceIsThree Finset.univ Finset.univ)
    (schedule : source.incidence.Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth) (L : ℝ) (nonnegative : 0 ≤ L)
    (state : Definition73AllEdgeRealAssociatedVariables d (A)) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B) epsilon) *
        (∫⁻ output,
          ({original : Definition73AllEdgeRealAssociatedVariables d source.incidence |
            original.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
              ∀ edge : source.incidence.Edge, ‖(original.1 edge).2‖ ≤ L}.indicator
                (fun _ => (1 : ℝ≥0∞))) output
          ∂stepKernel source wf site full kind shape (.inl ⟨schedule, first⟩) d epsilon state) ≤
      ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
        HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) L) := by
  classical
  let U : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
    {original | original.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
      ∀ edge : source.incidence.Edge, ‖(original.1 edge).2‖ ≤ L}
  have hU : MeasurableSet U := by
    apply MeasurableSet.inter
    · exact (measurableSet_definition73RealAssociatedTimeDomain source.layers tau).preimage
        measurable_snd
    · change MeasurableSet {original : Definition73AllEdgeRealAssociatedVariables d
        source.incidence | ∀ edge, ‖(original.1 edge).2‖ ≤ L}
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun edge => measurableSet_le
        (((measurable_pi_apply edge).comp measurable_fst).snd.norm) measurable_const
  let R := fun child : Definition73AllEdgeRealAssociatedVariables d (B) =>
    recoverOriginalCutPair source wf S d (state, child)
  have hR : Measurable R := (measurable_recoverOriginalCutPair source wf S d).comp
    (measurable_const.prodMk measurable_id)
  let good : Set (Definition73AllEdgeRealAssociatedVariables d (B)) :=
    {child | R child ∈ U ∧ fixedTopReader child = copiedTop source wf site full state}
  have hgood : MeasurableSet good := (hU.preimage hR).inter
    (measurableSet_eq_fun measurable_fixedTopReader measurable_const)
  let Q : Definition73AllEdgeRealAssociatedVariables d (B) → ℝ :=
    good.indicator (fun _ => 1)
  have hQ : Measurable Q := measurable_const.indicator hgood
  let family := nativePresentations source wf site full kind shape (canonicalFamily wf)
  let native := ActualTopCFixedState.nativeSchedule source wf site
  let one := fixed_one source wf site shape
  let atom := ActualTopCFixedState.nativeAtom source wf site shape
  let tstar : ℝ := ((source.layers.atomLayer site).val : ℝ) * (tau.1 : ℝ) - (tau.1 : ℝ) / 2
  let delta : ℝ := (tau.1 : ℝ) / 2
  have bounded : ∀ child, |Q child| ≤ 1 := by
    intro child
    by_cases member : child ∈ good <;> simp [Q, member]
  have support : ∀ child, Q child ≠ 0 →
      child.2 atom ∈ Set.Icc (tstar - delta) (tstar + delta) ∧
      (child.1 ((family atom).topEdgeAtSlot 0)).2 ∈ Metric.closedBall 0 L ∧
      (child.1 ((family atom).topEdgeAtSlot 1)).2 ∈ Metric.closedBall 0 L := by
    intro child nonzero
    have member : child ∈ good := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside _)
    have clock := recoverOriginalCutPair_fixed_time source wf S (state, child) atom
    rw [fixedAtom_original source wf site atom] at clock
    have timeBounds := (mem_definition73RealAssociatedTimeDomain_iff.mp member.1.1).1 site
    change ((source.layers.atomLayer site).val - 1 : ℝ) * (tau.1 : ℝ) <
        (R child).2 site ∧ (R child).2 site <
          (source.layers.atomLayer site).val * (tau.1 : ℝ) at timeBounds
    change (R child).2 site = child.2 atom at clock
    rw [clock] at timeBounds
    have capTop := recovered_cap_top source wf site full L state child member.2 member.1.2
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [tstar, delta]
      constructor <;> linarith [timeBounds.1, timeBounds.2]
    · have firstCap := capTop ⟨(family atom).topEdgeAtSlot 0,
        (ActualTopCNativeGeometry.topShape source wf site full kind shape
          (canonicalFamily wf) atom _).mpr (Or.inl rfl)⟩
      simpa only [Metric.mem_closedBall, dist_zero_right] using firstCap
    · have second := capTop ⟨(family atom).topEdgeAtSlot 1,
        (ActualTopCNativeGeometry.topShape source wf site full kind shape
          (canonicalFamily wf) atom _).mpr (Or.inr rfl)⟩
      simpa only [Metric.mem_closedBall, dist_zero_right] using second
  have estimate := ActualOneFixedTopTimeWindowBound.retainedFixedTop_bound_of_original_time_support
    hd native (bwf).linePathWellFormed family one
    (ActualTopCNativeGeometry.topShape source wf site full kind shape (canonicalFamily wf) atom)
    (ActualTopCNativeGeometry.fixedShape source wf site full kind shape schedule first
      (canonicalFamily wf) atom)
    he (copiedTop source wf site full state) Q hQ 1 tstar delta L L
    (by norm_num) (by dsimp only [delta]; positivity)
    nonnegative nonnegative bounded support
  have read :
      (∫⁻ output, U.indicator (fun _ => (1 : ℝ≥0∞)) output
        ∂stepKernel source wf site full kind shape (.inl ⟨schedule, first⟩) d epsilon state) =
      ∫⁻ child, U.indicator (fun _ => (1 : ℝ≥0∞)) (R child)
        ∂retainedFixedTopKernel native (bwf).linePathWellFormed family epsilon
          (copiedTop source wf site full state) := by
    unfold stepKernel
    rw [Kernel.lintegral_map _ (measurable_recoverOriginalCutPair source wf S d)
      state (measurable_const.indicator hU)]
    exact Kernel.lintegral_id_prod
      ((measurable_const.indicator hU).comp (measurable_recoverOriginalCutPair source wf S d))
      _ state
  have inserted :
      (∫⁻ child, U.indicator (fun _ => (1 : ℝ≥0∞)) (R child)
        ∂retainedFixedTopKernel native (bwf).linePathWellFormed family epsilon
          (copiedTop source wf site full state)) =
      ∫⁻ child, ENNReal.ofReal |Q child|
        ∂retainedFixedTopKernel native (bwf).linePathWellFormed family epsilon
          (copiedTop source wf site full state) := by
    apply lintegral_congr_ae
    filter_upwards [retainedFixedTopKernel_ae_readback native (bwf).linePathWellFormed
      family epsilon (copiedTop source wf site full state)] with child fixedRead
    by_cases member : R child ∈ U <;>
      simp [Q, good, fixedRead, member]
  have window : volume (Set.Icc (tstar - delta) (tstar + delta)) =
      ENNReal.ofReal (tau.1 : ℝ) := by
    rw [Real.volume_Icc]
    congr 1
    dsimp only [tstar, delta]
    ring
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B) epsilon) *
    (∫⁻ output, U.indicator (fun _ => (1 : ℝ≥0∞)) output
      ∂stepKernel source wf site full kind shape (.inl ⟨schedule, first⟩) d epsilon state) ≤ _
  rw [read, inserted]
  have twice : L + L = 2 * L := by ring
  simpa only [ENNReal.ofReal_one, one_mul, window, twice] using estimate.1

end

end Boltzmann.Molecule.ActualFirstCUnitKernel
