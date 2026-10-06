module

public import Boltzmann.Molecule.ActualNativeFreeSpine
public import Boltzmann.Molecule.Definition92ActualOneFixedTimeWindowBound
public import Boltzmann.Molecule.ActualOneFixedTopTimeWindowBound
public import Boltzmann.Molecule.Definition814GeneralCutRecoveredOutputCoordinates

/-!
# The actual normal-O kept kernel on the original clock/cap unit test

Use the SAME chosen family and side as normalStepKernel, at its actual
copied tuple and complete original recovery. Its own native readback law
supplies fixed coordinates; STAR recovery supplies the original speed cap.
The original strict clocks, signed child time and all free empty components
remain. This is one kept-block estimate for (9.77), not a word norm product.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalOUnitKernel

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutAnchorFree
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open GeneralCutRawStateRecovery GeneralCutRecoveredOutputCoordinates ActualNativeFreeSpine
open ReviewerP814MixedTwoNativeInsertion ReviewerP814MixedTwoAnchorReadback
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open scoped ENNReal NNReal

noncomputable section

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "wf" => deletion.sourceWellFormed
local notation "site" => deletion.site.atom
local notation "S" => (Finset.univ.erase site)
local notation "A" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "B" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "awf" => generalCutOutputData_wellFormed source wf S true
local notation "bwf" => generalCutOutputData_wellFormed source wf S false

private def copied (full : source.IsFull) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d (A)) :
    Definition73FixedPhaseConfiguration d (B) :=
  generalCutOutputFixedParameters source wf S d false
    (generalCutAnchoredParameters source wf S d (full_original_fixed source full d)
      (definition73RestrictStarPhase d (A) state.1, state.2))

private theorem recovered_cap (full : source.IsFull) {d : ℕ} (L : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (A))
    (child : Definition73AllEdgeRealAssociatedVariables d (B))
    (readback : definition73RestrictFixedPhase d (B) child.1 = copied deletion full d state)
    (cap : ∀ edge : source.incidence.Edge,
      ‖((recoverOriginalCutPair source wf S d (state, child)).1 edge).2‖ ≤ L)
    (edge : (B).Edge) : ‖(child.1 edge).2‖ ≤ L := by
  by_cases fixed : edge ∈ (B).fixedEndEdges
  · obtain ⟨edgeClass, _copy, _named, anchor⟩ :=
      anchored_full_fixed_output_edge_reads_free_anchor source wf full S d
        (definition73RestrictStarPhase d (A) state.1, state.2) ⟨edge, fixed⟩
    let star := generalCutAnchorFreeStar source wf S edgeClass
    change copied deletion full d state ⟨edge, fixed⟩ = state.1 star.val at anchor
    have recovered := recoverOriginalCutPair_free_star source wf S (state, child) star
    have bounded := cap (generalCutOutputOriginalStarSumEquiv source wf S (Sum.inl star)).val
    rw [recovered] at bounded
    have fixedRead := congrFun readback ⟨edge, fixed⟩
    change child.1 edge = copied deletion full d state ⟨edge, fixed⟩ at fixedRead
    rw [fixedRead, anchor]
    exact bounded
  · have starMember : edge ∈ (B).starEdges := by
      by_contra notStar
      exact fixed (((B).not_mem_starEdges_iff_mem_fixedEndEdges edge).mp notStar)
    let star : Definition73StarEdge (B) := ⟨edge, starMember⟩
    have recovered := recoverOriginalCutPair_fixed_star source wf S (state, child) star
    have bounded := cap (generalCutOutputOriginalStarSumEquiv source wf S (Sum.inr star)).val
    rw [recovered] at bounded
    exact bounded

/-- The genuine witness-chosen normal-O kept block is bounded at EVERY
current free state, with one child epsilon factor and no source-AE premise. -/
theorem normalStepKernel_original_clock_cap_unit_bound
    (full : source.IsFull) (shape : (B).PieceIsThree Finset.univ Finset.univ)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth) (L : ℝ) (nonnegative : 0 ≤ L)
    (state : Definition73AllEdgeRealAssociatedVariables d (A)) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B) epsilon) *
        (∫⁻ output,
          ({original : Definition73AllEdgeRealAssociatedVariables d source.incidence |
            original.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
              ∀ edge : source.incidence.Edge, ‖(original.1 edge).2‖ ≤ L}.indicator
                (fun _ => (1 : ℝ≥0∞))) output
          ∂normalStepKernel deletion full shape d epsilon state) ≤
      ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
        HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) L) := by
  classical
  let witnesses := ActualNormalThreeNativeSource.exists_original_eq_free_native
    deletion full shape (canonicalSchedule wf) (canonicalSchedule deletion.targetWellFormed)
      (canonicalSchedule awf) (canonicalFamily wf) (canonicalFamily deletion.targetWellFormed)
      (canonicalFamily awf)
  let pB := witnesses.choose_spec.choose
  let side := witnesses.choose_spec.choose_spec.choose_spec.choose
  have info := witnesses.choose_spec.choose_spec.choose_spec.choose_spec
  let one := info.1
  let schedule := canonicalSchedule bwf
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  have onlyAtom (other : (B).Atom) : other = atom := by
    obtain ⟨sole, all, _degree⟩ := shape
    have same (a : (B).Atom) : a = sole :=
      Finset.mem_singleton.mp (all ▸ Finset.mem_univ a)
    exact (same other).trans (same atom).symm
  have fixedShape : ∀ edge : (B).Edge, edge ∈ (B).fixedEndEdges ↔ edge =
      match side with
      | .bottom => (pB atom).bottomEdgeAtSlot 0
      | .top => (pB atom).topEdgeAtSlot 0 := by
    intro edge
    have fact := info.2.2.2.1 edge
    split at fact
    · have hs : side = .bottom := by assumption
      change edge ∈ (B).fixedEndEdges ↔
        edge = (pB witnesses.choose).bottomEdgeAtSlot 0 at fact
      rw [onlyAtom witnesses.choose] at fact
      simpa only [hs] using fact
    · have hs : side = .top := by assumption
      change edge ∈ (B).fixedEndEdges ↔
        edge = (pB witnesses.choose).topEdgeAtSlot 0 at fact
      rw [onlyAtom witnesses.choose] at fact
      simpa only [hs] using fact
  have noEmpty := fixed_output_no_empty source wf S
  have bottomShape := OrientedTwoAtomCutCarriers.single_atom_bottom_shape
    (bwf).linePathWellFormed (bwf).parentAcyclic atom onlyAtom noEmpty (pB atom)
  have topShape (edge : (B).Edge) : (B).IsTopEnd edge ↔
      edge = (pB atom).topEdgeAtSlot 0 ∨ edge = (pB atom).topEdgeAtSlot 1 := by
    have notBond (other : (B).Edge) : (B).edgeForm other ≠ .bond := by
      intro form
      let bond : (B).BondEdge := ⟨other, form⟩
      have parent : (B).Parent ((bwf).linePathWellFormed.bondOrientation.parentAtom bond)
          ((bwf).linePathWellFormed.bondOrientation.childAtom bond) :=
        ⟨other, (bwf).linePathWellFormed.bondOrientation.parentVia_endpoints bond⟩
      exact (bwf).parentAcyclic.parent_ne parent ((onlyAtom _).trans (onlyAtom _).symm)
    have endMember (other : (B).Edge) : other ∈ (B).endEdges := by
      rw [(B).mem_endEdges]
      cases form : (B).edgeForm other with
      | bond => exact False.elim (notBond other form)
      | nonemptyEnd status => cases status <;> simp
      | emptyEnd => simp
    constructor
    · intro top
      rcases (((B).isTopEnd_iff edge).mp top).2 with empty | ⟨port, member, atSide⟩
      · exact False.elim (noEmpty edge empty)
      · have portMember := ((B).mem_topPortsAt atom port).mpr ⟨onlyAtom _, atSide⟩
        have incident := ((B).mem_portsOfEdge edge port).mp member
        rcases (pB atom).top_exhaustive port portMember with first | second
        · exact Or.inl (incident.symm.trans (congrArg (B).portEdge first))
        · exact Or.inr (incident.symm.trans (congrArg (B).portEdge second))
    · rintro (rfl | rfl)
      all_goals
        exact ((B).isTopEnd_iff _).mpr ⟨endMember _, Or.inr ⟨_,
          ((B).mem_portsOfEdge _ _).mpr rfl,
          (((B).mem_topPortsAt atom _).mp ((pB atom).topPortAtSlot_mem _)).2⟩⟩
  let nativeAt : Side → Kernel (Definition73FixedPhaseConfiguration d (B))
      (Definition73AllEdgeRealAssociatedVariables d (B)) := fun selected => match selected with
    | .bottom => (retainedFixedBottomKernel schedule pB epsilon).comap
        (fun fixed (edge : FixedBottomEdge (B)) => fixed ⟨edge.1.val, edge.property⟩)
        (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
    | .top => (retainedFixedTopKernel schedule (bwf).linePathWellFormed pB epsilon).comap
        (fun fixed (edge : FixedTopEdge (B)) => fixed ⟨edge.1.val, edge.property⟩)
        (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
  let native := nativeAt side
  letI : IsSFiniteKernel native := by
    cases hside : side with
    | bottom =>
        letI := isSFiniteKernel_retainedFixedBottomKernel (d := d) schedule pB epsilon
        simp only [native, nativeAt, hside]
        infer_instance
    | top =>
        letI := isSFiniteKernel_retainedFixedTopKernel (d := d) schedule (bwf).linePathWellFormed pB epsilon
        simp only [native, nativeAt, hside]
        infer_instance
  let U : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
    {original | original.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
      ∀ edge : source.incidence.Edge, ‖(original.1 edge).2‖ ≤ L}
  have hU : MeasurableSet U := by
    apply MeasurableSet.inter
    · exact (measurableSet_definition73RealAssociatedTimeDomain source.layers tau).preimage
        measurable_snd
    · change MeasurableSet {original : Definition73AllEdgeRealAssociatedVariables d
        source.incidence | ∀ edge, ‖(original.1 edge).2‖ ≤ L}
      simp only [Set.setOf_forall]
      exact MeasurableSet.iInter fun edge => measurableSet_le
        (((measurable_pi_apply edge).comp measurable_fst).snd.norm) measurable_const
  let R := fun child : Definition73AllEdgeRealAssociatedVariables d (B) =>
    recoverOriginalCutPair source wf S d (state, child)
  have hR : Measurable R := (measurable_recoverOriginalCutPair source wf S d).comp
    (measurable_const.prodMk measurable_id)
  let good : Set (Definition73AllEdgeRealAssociatedVariables d (B)) :=
    {child | R child ∈ U ∧
      definition73RestrictFixedPhase d (B) child.1 = copied deletion full d state}
  have hgood : MeasurableSet good := (hU.preimage hR).inter
    (measurableSet_eq_fun ((measurable_definition73RestrictFixedPhase d (B)).comp
      measurable_fst) measurable_const)
  let Q : Definition73AllEdgeRealAssociatedVariables d (B) → ℝ := good.indicator (fun _ => 1)
  have hQ : Measurable Q := measurable_const.indicator hgood
  let tstar : ℝ := ((source.layers.atomLayer site).val : ℝ) * (tau.1 : ℝ) - (tau.1 : ℝ) / 2
  let delta : ℝ := (tau.1 : ℝ) / 2
  have bounded : ∀ child, |Q child| ≤ 1 := by
    intro child
    by_cases member : child ∈ good <;> simp [Q, member]
  have support : ∀ child, Q child ≠ 0 →
      child.2 atom ∈ Set.Icc (tstar - delta) (tstar + delta) ∧
      ∀ edge : (B).Edge, (child.1 edge).2 ∈ Metric.closedBall 0 L := by
    intro child nonzero
    have member : child ∈ good := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside _)
    have clock := recoverOriginalCutPair_fixed_time source wf S (state, child) atom
    rw [fixed_atom_is_deleted_site deletion atom] at clock
    have timeBounds := (mem_definition73RealAssociatedTimeDomain_iff.mp member.1.1).1 site
    change ((source.layers.atomLayer site).val - 1 : ℝ) * (tau.1 : ℝ) <
        (R child).2 site ∧ (R child).2 site <
          (source.layers.atomLayer site).val * (tau.1 : ℝ) at timeBounds
    change (R child).2 site = child.2 atom at clock
    rw [clock] at timeBounds
    constructor
    · dsimp only [tstar, delta]
      constructor <;> linarith [timeBounds.1, timeBounds.2]
    · intro edge
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        recovered_cap deletion full L state child member.2 member.1.2 edge
  have aeRead : ∀ᵐ child ∂native (copied deletion full d state),
      definition73RestrictFixedPhase d (B) child.1 = copied deletion full d state := by
    cases hside : side with
    | bottom =>
        simp only [native, nativeAt, hside, Kernel.comap_apply]
        filter_upwards [retainedFixedBottomKernel_ae_readback schedule (bwf).linePathWellFormed
          pB epsilon (fun edge => copied deletion full d state ⟨edge.1.val, edge.property⟩)]
          with child fixedRead
        funext edge
        have slot : edge.val = (pB atom).bottomEdgeAtSlot 0 := by
          simpa only [hside] using (fixedShape edge.val).mp edge.property
        exact congrFun fixedRead ⟨⟨edge.val, (bottomShape _).mpr (Or.inl slot)⟩, edge.property⟩
    | top =>
        simp only [native, nativeAt, hside, Kernel.comap_apply]
        filter_upwards [retainedFixedTopKernel_ae_readback schedule (bwf).linePathWellFormed
          pB epsilon (fun edge => copied deletion full d state ⟨edge.1.val, edge.property⟩)]
          with child fixedRead
        funext edge
        have slot : edge.val = (pB atom).topEdgeAtSlot 0 := by
          simpa only [hside] using (fixedShape edge.val).mp edge.property
        exact congrFun fixedRead ⟨⟨edge.val, (topShape _).mpr (Or.inl slot)⟩, edge.property⟩
  have window : volume (Set.Icc (tstar - delta) (tstar + delta)) =
      ENNReal.ofReal (tau.1 : ℝ) := by
    rw [Real.volume_Icc]
    congr 1
    dsimp only [tstar, delta]
    ring
  have twice : L + L = 2 * L := by ring
  have estimate : ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B) epsilon) *
      (∫⁻ child, ENNReal.ofReal |Q child| ∂native (copied deletion full d state)) ≤
        ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
          HardSphere.collisionSphereMeasure d Set.univ *
          volume (Metric.closedBall (0 : Velocity d) L) := by
    cases hside : side with
    | bottom =>
        have fixedB : ∀ edge : (B).Edge, edge ∈ (B).fixedEndEdges ↔
            edge = (pB atom).bottomEdgeAtSlot 0 := by simpa only [hside] using fixedShape
        have bound := ActualOneFixedTimeWindowBound.retainedFixedBottom_bound_of_original_time_support
          hd schedule (bwf).linePathWellFormed pB one bottomShape fixedB he
          (fun edge => copied deletion full d state ⟨edge.1.val, edge.property⟩) Q hQ
          1 tstar delta L L (by norm_num) (by dsimp only [delta]; positivity)
          nonnegative nonnegative bounded
          (fun child h => ⟨(support child h).1, (support child h).2 _, (support child h).2 _⟩)
        simpa only [native, nativeAt, hside, Kernel.comap_apply, ENNReal.ofReal_one, one_mul,
          window, twice] using bound.1
    | top =>
        have fixedT : ∀ edge : (B).Edge, edge ∈ (B).fixedEndEdges ↔
            edge = (pB atom).topEdgeAtSlot 0 := by simpa only [hside] using fixedShape
        have bound := ActualOneFixedTopTimeWindowBound.retainedFixedTop_bound_of_original_time_support
          hd schedule (bwf).linePathWellFormed pB one topShape fixedT he
          (fun edge => copied deletion full d state ⟨edge.1.val, edge.property⟩) Q hQ
          1 tstar delta L L (by norm_num) (by dsimp only [delta]; positivity)
          nonnegative nonnegative bounded
          (fun child h => ⟨(support child h).1, (support child h).2 _, (support child h).2 _⟩)
        simpa only [native, nativeAt, hside, Kernel.comap_apply, ENNReal.ofReal_one, one_mul,
          window, twice] using bound.1
  have hcopied : Measurable (copied deletion full d) :=
    (measurable_generalCutOutputFixedParameters source wf S d false).comp
      ((measurable_generalCutAnchoredParameters source wf S d (full_original_fixed source full d)).comp
        (((measurable_definition73RestrictStarPhase d (A)).comp measurable_fst).prodMk measurable_snd))
  have read : (∫⁻ output, U.indicator (fun _ => (1 : ℝ≥0∞)) output
      ∂normalStepKernel deletion full shape d epsilon state) =
      ∫⁻ child, U.indicator (fun _ => (1 : ℝ≥0∞)) (R child)
        ∂native (copied deletion full d state) := by
    change (∫⁻ output, U.indicator (fun _ => (1 : ℝ≥0∞)) output
      ∂((Kernel.id.prod (native.comap (copied deletion full d) hcopied)).map
        (recoverOriginalCutPair source wf S d)) state) = _
    rw [Kernel.lintegral_map _ (measurable_recoverOriginalCutPair source wf S d)
      state (measurable_const.indicator hU)]
    exact Kernel.lintegral_id_prod
      ((measurable_const.indicator hU).comp (measurable_recoverOriginalCutPair source wf S d))
      _ state
  have inserted : (∫⁻ child, U.indicator (fun _ => (1 : ℝ≥0∞)) (R child)
      ∂native (copied deletion full d state)) =
      ∫⁻ child, ENNReal.ofReal |Q child| ∂native (copied deletion full d state) := by
    apply lintegral_congr_ae
    filter_upwards [aeRead] with child fixedRead
    by_cases member : R child ∈ U <;> simp [Q, good, fixedRead, member]
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B) epsilon) *
    (∫⁻ output, U.indicator (fun _ => (1 : ℝ≥0∞)) output
      ∂normalStepKernel deletion full shape d epsilon state) ≤ _
  rw [read, inserted]
  exact estimate

end

end Boltzmann.Molecule.ActualNormalOUnitKernel
