module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBGlobal
public import Boltzmann.Molecule.MixedFixedRootCompositionSteps

/-!
# The one-step law of a two-sided `{33B}` cut with a leaf kernel

Locked arXiv:2408.07818v3, Definition 8.12 and Proposition 8.14 (printed
pp. 71–73) at a cut whose fixed output is a two-atom C–C `{33B}` leaf with one
fixed TOP end and one fixed BOTTOM end, and Proposition 9.3(2) with its
cases (pp. 79–82).

`TwoSidedCutE` is the incidence-fact record of `TwoSidedCut`, keyed on the
two fixed ends of the leaf instead of a serial geometry, so that it serves
every case of Proposition 9.3(2), including the printed Case 3. No measure or
law is a field.

`TwoSidedCutE.source`: let the leaf carry an s-finite kernel from the ordered
boundary pair (fixed top, fixed bottom) to the leaf state that

* reads only leaf states carrying the prescribed fixed tuple
  (`congr`, the fixed-tuple readback), and
* integrates the leaf's raw bottom law over the leaf's inherited bottoms at
  EVERY prescribed fixed bottom, for every measurable test supported in a set
  `support` of leaf states (`fiber`, the every-bottom leaf law; `support` is
  everything in the serial cases and the (9.23) separated set in Case 3).

Then for every measurable test `Q` that vanishes at every recovered parent
state whose leaf part leaves `support` (only consistent pairs are read:
a regular free state and a leaf carrying its copied boundary), the parent's
source integral equals the free output's source integral of the leaf kernel
at the Definition 8.12 copied boundary of the SAME free state, with the
complete parent state recovered before `Q`. The proof is pointwise in the
inherited bottoms and uses the exact Dirac/zero form of all raw laws.

`TwoSidedCutE.stepLaw`: the normalized form, with the leaf kernel as a
`recoveredStepKernel` (`KeptStep`-style): `ε(M) ∫ Q dμ_M = ε(M₁) ∫ ε(M₂) ∫ Q dK dμ_{M₁}`.

## Nonclaims

The incidence facts, the leaf kernels and their laws are produced
separately; nothing here assumes them. No estimate and no signed statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open GeneralCutRawStateRecovery MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

variable {d : ℕ}

/-! ## The incidence facts, keyed on the two fixed ends -/

section Cut

variable (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)

local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "awf" => generalCutOutputData_wellFormed data wf selection true
local notation "bwf" => generalCutOutputData_wellFormed data wf selection false
local notation "OutT" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "OutF" => MoleculeData.incidence (generalCutOutputData data wf selection false)

/-- The literal incidence facts of a two-sided `{33B}` cut whose leaf has the
fixed top `topEdge` and the fixed bottom `bottomEdge` (the fields of
`TwoSidedCut`). Every field is a combinatorial or regular-contact statement
about the SAME cut; none is a source law. -/
structure TwoSidedCutE (full : data.IsFull) (topEdge : (OutF).Edge) (bottomEdge : (OutF).BottomEnd)
    (topFixed : topEdge ∈ (OutF).fixedEndEdges)
    (bottomFixed : bottomEdge.1 ∈ (OutF).fixedEndEdges) : Type where
  /-- The new bottom end of the free output. -/
  freeBottom : (OutT).BottomEnd
  /-- The parent's bottom ends are the other bottom ends of the outputs. -/
  bottomSplit : data.incidence.BottomEnd ≃
    {edge : (OutT).BottomEnd // edge ≠ freeBottom} ⊕
      {edge : (OutF).BottomEnd // edge ≠ bottomEdge}
  readFree : ∀ {d : ℕ} (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (edge : {edge : (OutT).BottomEnd // edge ≠ freeBottom}),
    (generalCutOutputState data wf selection true
        (generalCutOriginalState hp ha selection state)).1 edge.1.1 =
      state.1 (bottomSplit.symm (Sum.inl edge)).1
  readLeaf : ∀ {d : ℕ} (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (edge : {edge : (OutF).BottomEnd // edge ≠ bottomEdge}),
    (generalCutOutputState data wf selection false
        (generalCutOriginalState hp ha selection state)).1 edge.1.1 =
      state.1 (bottomSplit.symm (Sum.inr edge)).1
  recoverFree : ∀ {d : ℕ} (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (fixed : Definition73AllEdgeRealAssociatedVariables d (OutF))
    (edge : {edge : (OutT).BottomEnd // edge ≠ freeBottom}),
    (recoverOriginalCutPair data wf selection d (free, fixed)).1
        (bottomSplit.symm (Sum.inl edge)).1 = free.1 edge.1.1
  recoverLeaf : ∀ {d : ℕ} (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (fixed : Definition73AllEdgeRealAssociatedVariables d (OutF))
    (edge : {edge : (OutF).BottomEnd // edge ≠ bottomEdge}),
    (recoverOriginalCutPair data wf selection d (free, fixed)).1
        (bottomSplit.symm (Sum.inr edge)).1 = fixed.1 edge.1.1
  copiedTop : ∀ {d : ℕ} (epsilon : ℝ) (free : Definition73AllEdgeRealAssociatedVariables d (OutT)),
    (∀ atom, free ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) →
    copiedBoundary data wf selection full d free ⟨topEdge, topFixed⟩ = free.1 freeBottom.1
  causal : ∀ {d : ℕ} (epsilon : ℝ)
    (first second : Definition73AllEdgeRealAssociatedVariables d (OutT)),
    (∀ atom, first ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) →
    (∀ atom, second ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) →
    (∀ edge : {edge : (OutT).BottomEnd // edge ≠ freeBottom},
      first.1 edge.1.1 = second.1 edge.1.1) →
    copiedBoundary data wf selection full d first ⟨bottomEdge.1, bottomFixed⟩ =
      copiedBoundary data wf selection full d second ⟨bottomEdge.1, bottomFixed⟩
  reverse : ∀ {d : ℕ} (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (fixed : Definition73AllEdgeRealAssociatedVariables d (OutF)),
    (∀ atom, free ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) →
    (∀ atom, fixed ∈ (canonicalFamily bwf atom).definition73RegularContactStateSet epsilon) →
    (∀ edge : Definition73FixedEdge (OutF),
      fixed.1 edge.val = copiedBoundary data wf selection full d free edge) →
    ∀ atom, recoverOriginalCutPair data wf selection d (free, fixed) ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon

end Cut

/-- The serial record, read at the geometry's two fixed ends. -/
def TwoSidedCut.toE {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom} {full : data.IsFull}
    {g : Geometry (Out data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false)}
    (cut : TwoSidedCut data wf selection full g) :
    TwoSidedCutE data wf selection full g.topEdge g.bottomEdge g.topEdge_fixed
      g.bottomEdge_fixed where
  freeBottom := cut.freeBottom
  bottomSplit := cut.bottomSplit
  readFree := cut.readFree
  readLeaf := cut.readLeaf
  recoverFree := cut.recoverFree
  recoverLeaf := cut.recoverLeaf
  copiedTop := cut.copiedTop
  causal := cut.causal
  reverse := cut.reverse

/-! ## The one-step law from the incidence facts and a leaf kernel -/

section Law

variable {data : MoleculeData} {wf : data.WellFormed} {selection : Finset data.incidence.Atom}
  {full : data.IsFull}
  {topEdge : (generalCutOutputData data wf selection false).incidence.Edge}
  {bottomEdge : (generalCutOutputData data wf selection false).incidence.BottomEnd}
  {topFixed : topEdge ∈ (generalCutOutputData data wf selection false).incidence.fixedEndEdges}
  {bottomFixed : bottomEdge.1 ∈
    (generalCutOutputData data wf selection false).incidence.fixedEndEdges}

local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "awf" => generalCutOutputData_wellFormed data wf selection true
local notation "bwf" => generalCutOutputData_wellFormed data wf selection false
local notation "OutT" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "OutF" => MoleculeData.incidence (generalCutOutputData data wf selection false)

/-- Reassemble a parent bottom tuple from the inherited free and leaf parts. -/
def TwoSidedCutE.merge
    (cut : TwoSidedCutE data wf selection full topEdge bottomEdge topFixed bottomFixed)
    (pair : ({edge : (OutT).BottomEnd // edge ≠ cut.freeBottom} → PhasePoint d) ×
      ({edge : (OutF).BottomEnd // edge ≠ bottomEdge} → PhasePoint d)) :
    Definition73BottomEndPhaseConfiguration d data.incidence :=
  fun edge => Sum.elim pair.1 pair.2 (cut.bottomSplit edge)

theorem TwoSidedCutE.measurable_merge
    (cut : TwoSidedCutE data wf selection full topEdge bottomEdge topFixed bottomFixed) :
    Measurable (cut.merge (d := d)) := by
  apply Measurable.of_eval
  intro edge
  unfold TwoSidedCutE.merge
  rcases cut.bottomSplit edge with first | second
  · exact (measurable_pi_apply first).comp measurable_fst
  · exact (measurable_pi_apply second).comp measurable_snd

theorem TwoSidedCutE.measurePreserving_merge
    (cut : TwoSidedCutE data wf selection full topEdge bottomEdge topFixed bottomFixed) :
    MeasurePreserving (cut.merge (d := d)) ((volume : Measure
      ({edge : (OutT).BottomEnd // edge ≠ cut.freeBottom} → PhasePoint d)).prod volume) volume := by
  refine ⟨cut.measurable_merge, ?_⟩
  symm
  refine Measure.pi_eq (fun sets measurableSets => ?_)
  rw [Measure.map_apply cut.measurable_merge (MeasurableSet.univ_pi measurableSets)]
  have preimage : cut.merge (d := d) ⁻¹' Set.pi Set.univ sets =
      Set.pi Set.univ (fun first => sets (cut.bottomSplit.symm (Sum.inl first))) ×ˢ
        Set.pi Set.univ (fun second => sets (cut.bottomSplit.symm (Sum.inr second))) := by
    ext pair
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, TwoSidedCutE.merge]
    constructor
    · intro inside
      refine ⟨fun first => ?_, fun second => ?_⟩
      · have := inside (cut.bottomSplit.symm (Sum.inl first))
        simpa only [Equiv.apply_symm_apply, Sum.elim_inl] using this
      · have := inside (cut.bottomSplit.symm (Sum.inr second))
        simpa only [Equiv.apply_symm_apply, Sum.elim_inr] using this
    · rintro ⟨firstInside, secondInside⟩ edge
      obtain ⟨part, rfl⟩ := cut.bottomSplit.symm.surjective edge
      rcases part with first | second
      · simpa only [Equiv.apply_symm_apply, Sum.elim_inl] using firstInside first
      · simpa only [Equiv.apply_symm_apply, Sum.elim_inr] using secondInside second
  rw [preimage, Measure.prod_prod, volume_pi_pi, volume_pi_pi,
    ← Fintype.prod_sum_type (fun part => (volume : Measure (PhasePoint d))
      (sets (cut.bottomSplit.symm part)))]
  exact @Fintype.prod_equiv _ _ _ (instFintypeSum _ _) _ _ cut.bottomSplit.symm
    (fun part => (volume : Measure (PhasePoint d)) (sets (cut.bottomSplit.symm part)))
    (fun edge => (volume : Measure (PhasePoint d)) (sets edge)) (fun _ => rfl)

/-- A parent state's free output carries the inherited bottoms. -/
theorem TwoSidedCutE.free_bottoms
    (cut : TwoSidedCutE data wf selection full topEdge bottomEdge topFixed bottomFixed)
    {state : Definition73AllEdgeRealAssociatedVariables d data.incidence}
    {pair : ({edge : (OutT).BottomEnd // edge ≠ cut.freeBottom} → PhasePoint d) ×
      ({edge : (OutF).BottomEnd // edge ≠ bottomEdge} → PhasePoint d)}
    (reads : definition73BottomEndPhaseRestriction state.1 = cut.merge pair) :
    definition73BottomEndPhaseRestriction (generalCutOutputState data wf selection true
        (generalCutOriginalState hp ha selection state)).1 =
      joinAt cut.freeBottom ((generalCutOutputState data wf selection true
        (generalCutOriginalState hp ha selection state)).1 cut.freeBottom.1, pair.1) := by
  funext edge
  by_cases h : edge = cut.freeBottom
  · subst h
    rw [joinAt_self]
    rfl
  · simp only [joinAt, dite_eq_right h]
    change (generalCutOutputState data wf selection true
      (generalCutOriginalState hp ha selection state)).1 (⟨edge, h⟩ :
        {edge : (OutT).BottomEnd // edge ≠ cut.freeBottom}).1.1 = _
    rw [cut.readFree state ⟨edge, h⟩]
    have read := congrFun reads (cut.bottomSplit.symm (Sum.inl ⟨edge, h⟩))
    simp only [definition73BottomEndPhaseRestriction, TwoSidedCutE.merge,
      Equiv.apply_symm_apply, Sum.elim_inl] at read
    exact read

/-- A parent state's leaf output carries the leaf's inherited bottoms. -/
theorem TwoSidedCutE.leaf_bottoms
    (cut : TwoSidedCutE data wf selection full topEdge bottomEdge topFixed bottomFixed)
    {state : Definition73AllEdgeRealAssociatedVariables d data.incidence}
    {pair : ({edge : (OutT).BottomEnd // edge ≠ cut.freeBottom} → PhasePoint d) ×
      ({edge : (OutF).BottomEnd // edge ≠ bottomEdge} → PhasePoint d)}
    (reads : definition73BottomEndPhaseRestriction state.1 = cut.merge pair) :
    definition73BottomEndPhaseRestriction (generalCutOutputState data wf selection false
        (generalCutOriginalState hp ha selection state)).1 =
      joinAt bottomEdge ((generalCutOutputState data wf selection false
        (generalCutOriginalState hp ha selection state)).1 bottomEdge.1, pair.2) := by
  funext edge
  by_cases h : edge = bottomEdge
  · subst h
    rw [joinAt_self]
    rfl
  · simp only [joinAt, dite_eq_right h]
    change (generalCutOutputState data wf selection false
      (generalCutOriginalState hp ha selection state)).1 (⟨edge, h⟩ :
        {edge : (OutF).BottomEnd // edge ≠ bottomEdge}).1.1 = _
    rw [cut.readLeaf state ⟨edge, h⟩]
    have read := congrFun reads (cut.bottomSplit.symm (Sum.inr ⟨edge, h⟩))
    simp only [definition73BottomEndPhaseRestriction, TwoSidedCutE.merge,
      Equiv.apply_symm_apply, Sum.elim_inr] at read
    exact read

/-- The recovered parent state carries the merged bottoms. -/
theorem TwoSidedCutE.recover_bottoms
    (cut : TwoSidedCutE data wf selection full topEdge bottomEdge topFixed bottomFixed)
    {free : Definition73AllEdgeRealAssociatedVariables d OutT}
    {fixed : Definition73AllEdgeRealAssociatedVariables d OutF}
    {t beta : PhasePoint d}
    {pair : ({edge : (OutT).BottomEnd // edge ≠ cut.freeBottom} → PhasePoint d) ×
      ({edge : (OutF).BottomEnd // edge ≠ bottomEdge} → PhasePoint d)}
    (freeReads : definition73BottomEndPhaseRestriction free.1 =
      joinAt cut.freeBottom (t, pair.1))
    (fixedReads : definition73BottomEndPhaseRestriction fixed.1 =
      joinAt bottomEdge (beta, pair.2)) :
    definition73BottomEndPhaseRestriction
        (recoverOriginalCutPair data wf selection d (free, fixed)).1 = cut.merge pair := by
  funext edge
  obtain ⟨part, rfl⟩ := cut.bottomSplit.symm.surjective edge
  rcases part with first | second
  · change (recoverOriginalCutPair data wf selection d (free, fixed)).1
        (cut.bottomSplit.symm (Sum.inl first)).1 = _
    rw [cut.recoverFree free fixed first]
    have read := congrFun freeReads first.1
    simp only [definition73BottomEndPhaseRestriction, joinAt, dite_eq_right first.2] at read
    simp only [TwoSidedCutE.merge, Equiv.apply_symm_apply, Sum.elim_inl]
    exact read
  · change (recoverOriginalCutPair data wf selection d (free, fixed)).1
        (cut.bottomSplit.symm (Sum.inr second)).1 = _
    rw [cut.recoverLeaf free fixed second]
    have read := congrFun fixedReads second.1
    simp only [definition73BottomEndPhaseRestriction, joinAt, dite_eq_right second.2] at read
    simp only [TwoSidedCutE.merge, Equiv.apply_symm_apply, Sum.elim_inr]
    exact read

/-- The ordered pair (fixed top, fixed bottom) of a fixed tuple of the leaf. -/
def endsReader (topFixed : topEdge ∈ (OutF).fixedEndEdges)
    (bottomFixed : bottomEdge.1 ∈ (OutF).fixedEndEdges)
    (fixed : Definition73FixedPhaseConfiguration d OutF) : PhasePoint d × PhasePoint d :=
  (fixed ⟨topEdge, topFixed⟩, fixed ⟨bottomEdge.1, bottomFixed⟩)

theorem measurable_endsReader (topFixed : topEdge ∈ (OutF).fixedEndEdges)
    (bottomFixed : bottomEdge.1 ∈ (OutF).fixedEndEdges) :
    Measurable (endsReader (d := d) topFixed bottomFixed) :=
  (measurable_pi_apply _).prodMk (measurable_pi_apply _)

/-- **The `{33B}` step kernel** (`KeptStep`-style): the leaf kernel read at the
ordered pair of the Definition 8.12 copied boundary of the CURRENT free
state, with the complete parent state recovered from both outputs. -/
def twoSidedStepKernel (full : data.IsFull) (topFixed : topEdge ∈ (OutF).fixedEndEdges)
    (bottomFixed : bottomEdge.1 ∈ (OutF).fixedEndEdges)
    (kernel : Kernel (PhasePoint d × PhasePoint d)
      (Definition73AllEdgeRealAssociatedVariables d OutF)) :
    Kernel (Definition73AllEdgeRealAssociatedVariables d OutT)
      (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  recoveredStepKernel data wf selection full d
    (kernel.comap (endsReader topFixed bottomFixed) (measurable_endsReader topFixed bottomFixed))

instance isSFiniteKernel_twoSidedStepKernel (full : data.IsFull)
    (topFixed : topEdge ∈ (OutF).fixedEndEdges)
    (bottomFixed : bottomEdge.1 ∈ (OutF).fixedEndEdges)
    (kernel : Kernel (PhasePoint d × PhasePoint d)
      (Definition73AllEdgeRealAssociatedVariables d OutF)) [IsSFiniteKernel kernel] :
    IsSFiniteKernel (twoSidedStepKernel full topFixed bottomFixed kernel) := by
  unfold twoSidedStepKernel
  infer_instance

/-- The step kernel integrates `Q` as the leaf kernel at the copied boundary
of the same free state, after recovering the parent state. -/
theorem lintegral_twoSidedStepKernel (full : data.IsFull)
    (topFixed : topEdge ∈ (OutF).fixedEndEdges)
    (bottomFixed : bottomEdge.1 ∈ (OutF).fixedEndEdges)
    (kernel : Kernel (PhasePoint d × PhasePoint d)
      (Definition73AllEdgeRealAssociatedVariables d OutF)) [IsSFiniteKernel kernel]
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q)
    (free : Definition73AllEdgeRealAssociatedVariables d OutT) :
    ∫⁻ output, Q output ∂twoSidedStepKernel full topFixed bottomFixed kernel free =
      ∫⁻ leaf, Q (recoverOriginalCutPair data wf selection d (free, leaf))
        ∂kernel (copiedBoundary data wf selection full d free ⟨topEdge, topFixed⟩,
          copiedBoundary data wf selection full d free ⟨bottomEdge.1, bottomFixed⟩) := by
  unfold twoSidedStepKernel
  rw [lintegral_recoveredStepKernel data wf selection full d _ free hQ, Kernel.comap_apply]
  rfl

/-- **Pointwise in the inherited bottoms**: the parent's raw law integrated
over the leaf's inherited bottoms equals the free output's raw law of the
step kernel integrated over the new free bottom. The leaf enters only
through the readback `kernelCongr` and the every-bottom law `fiber`, and the
test only through its values at consistent recovered pairs (`supportQ`). -/
theorem TwoSidedCutE.inherited_identity
    (cut : TwoSidedCutE data wf selection full topEdge bottomEdge topFixed bottomFixed)
    (fixedCases : ∀ edge, edge ∈ (OutF).fixedEndEdges → edge = topEdge ∨ edge = bottomEdge.1)
    (kernel : Kernel (PhasePoint d × PhasePoint d)
      (Definition73AllEdgeRealAssociatedVariables d OutF)) [IsSFiniteKernel kernel]
    (support : Set (Definition73AllEdgeRealAssociatedVariables d OutF)) {epsilon : ℝ}
    (kernelCongr : ∀ (pair : PhasePoint d × PhasePoint d)
      (P P' : Definition73AllEdgeRealAssociatedVariables d OutF → ℝ≥0∞),
      Measurable P → Measurable P' →
      (∀ leaf : Definition73AllEdgeRealAssociatedVariables d OutF,
        leaf.1 topEdge = pair.1 → leaf.1 bottomEdge.1 = pair.2 → P leaf = P' leaf) →
      ∫⁻ leaf, P leaf ∂kernel pair = ∫⁻ leaf, P' leaf ∂kernel pair)
    (fiber : ∀ (beta : PhasePoint d)
      (P : Definition73AllEdgeRealAssociatedVariables d OutF → ℝ≥0∞), Measurable P →
      (∀ leaf, leaf ∉ support → P leaf = 0) →
      ∫⁻ rest, ∫⁻ leaf, P leaf
          ∂(canonicalSchedule bwf).definition73RawBottomBoundaryKernel (canonicalFamily bwf)
            epsilon (joinAt bottomEdge (beta, rest)) =
        ∫⁻ t, ∫⁻ leaf, P leaf ∂kernel (t, beta))
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q)
    (supportQ : ∀ (free : Definition73AllEdgeRealAssociatedVariables d OutT)
      (leaf : Definition73AllEdgeRealAssociatedVariables d OutF),
      (∀ atom, free ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) →
      leaf.1 topEdge = free.1 cut.freeBottom.1 →
      leaf.1 bottomEdge.1 =
        copiedBoundary data wf selection full d free ⟨bottomEdge.1, bottomFixed⟩ →
      leaf ∉ support → Q (recoverOriginalCutPair data wf selection d (free, leaf)) = 0)
    (inherited : {edge : (OutT).BottomEnd // edge ≠ cut.freeBottom} → PhasePoint d) :
    ∫⁻ leafBottoms, ∫⁻ state, Q state
        ∂(canonicalSchedule wf).definition73RawBottomBoundaryKernel (canonicalFamily wf) epsilon
          (cut.merge (inherited, leafBottoms)) =
      ∫⁻ t, ∫⁻ free, ∫⁻ output, Q output ∂twoSidedStepKernel full topFixed bottomFixed kernel free
        ∂(canonicalSchedule awf).definition73RawBottomBoundaryKernel (canonicalFamily awf) epsilon
          (joinAt cut.freeBottom (t, inherited)) := by
  have recoverMeasurable := measurable_recoverOriginalCutPair data wf selection (d := d)
  simp only [lintegral_twoSidedStepKernel full topFixed bottomFixed kernel hQ]
  by_cases someFree : ∃ (t0 : PhasePoint d) (free0 : Definition73AllEdgeRealAssociatedVariables d OutT),
      definition73BottomEndPhaseRestriction free0.1 = joinAt cut.freeBottom (t0, inherited) ∧
        ∀ atom, free0 ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon
  · obtain ⟨t0, free0, reads0, regular0⟩ := someFree
    let beta0 := copiedBoundary data wf selection full d free0 ⟨bottomEdge.1, bottomFixed⟩
    -- the copied bottom of every regular free state with these inherited bottoms
    have causalAt : ∀ (t : PhasePoint d) (free : Definition73AllEdgeRealAssociatedVariables d OutT),
        definition73BottomEndPhaseRestriction free.1 = joinAt cut.freeBottom (t, inherited) →
        (∀ atom, free ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) →
        copiedBoundary data wf selection full d free ⟨bottomEdge.1, bottomFixed⟩ = beta0 := by
      intro t free reads regular
      apply cut.causal epsilon free free0 regular regular0
      intro edge
      have first := congrFun reads edge.1
      have second := congrFun reads0 edge.1
      simp only [definition73BottomEndPhaseRestriction] at first second
      rw [first, second, joinAt_ne _ _ edge.2, joinAt_ne _ _ edge.2]
    have topRead : ∀ (t : PhasePoint d) (free : Definition73AllEdgeRealAssociatedVariables d OutT),
        definition73BottomEndPhaseRestriction free.1 = joinAt cut.freeBottom (t, inherited) →
        free.1 cut.freeBottom.1 = t := by
      intro t free reads
      have read := congrFun reads cut.freeBottom
      simp only [definition73BottomEndPhaseRestriction] at read
      rw [joinAt_self] at read
      exact read
    let inner : Definition73AllEdgeRealAssociatedVariables d OutF → ℝ≥0∞ := fun leaf =>
      ∫⁻ free, Q (recoverOriginalCutPair data wf selection d (free, leaf))
        ∂(canonicalSchedule awf).definition73RawBottomBoundaryKernel (canonicalFamily awf) epsilon
          (joinAt cut.freeBottom (leaf.1 topEdge, inherited))
    let onBottom : Set (Definition73AllEdgeRealAssociatedVariables d OutF) :=
      {leaf | leaf.1 bottomEdge.1 = beta0}
    let P : Definition73AllEdgeRealAssociatedVariables d OutF → ℝ≥0∞ := onBottom.indicator inner
    have innerMeasurable : Measurable inner := by
      have joinMeasurable : Measurable (fun leaf : Definition73AllEdgeRealAssociatedVariables d OutF =>
          joinAt cut.freeBottom (leaf.1 topEdge, inherited)) :=
        (measurable_joinAt cut.freeBottom).comp
          (((measurable_pi_apply topEdge).comp measurable_fst).prodMk measurable_const)
      have body : Measurable (fun pair : Definition73AllEdgeRealAssociatedVariables d OutF ×
          Definition73AllEdgeRealAssociatedVariables d OutT =>
          Q (recoverOriginalCutPair data wf selection d (pair.2, pair.1))) :=
        hQ.comp (recoverMeasurable.comp (measurable_snd.prodMk measurable_fst))
      haveI := (canonicalSchedule awf).isSFiniteKernel_definition73RawBottomBoundaryKernel (d := d)
        (canonicalFamily awf) epsilon
      exact body.lintegral_kernel_prod_right'
        (κ := ((canonicalSchedule awf).definition73RawBottomBoundaryKernel (canonicalFamily awf)
          epsilon).comap _ joinMeasurable)
    have onBottomMeasurable : MeasurableSet onBottom := by
      have reader : Measurable (fun leaf : Definition73AllEdgeRealAssociatedVariables d OutF =>
          leaf.1 bottomEdge.1) := (measurable_pi_apply bottomEdge.1).comp measurable_fst
      exact reader (measurableSet_singleton beta0)
    have hP : Measurable P := innerMeasurable.indicator onBottomMeasurable
    -- the leaf test vanishes off the leaf support
    have supportP : ∀ leaf, leaf ∉ support → P leaf = 0 := by
      intro leaf outside
      refine Set.indicator_apply_eq_zero.mpr fun onB => ?_
      by_cases someFreeAt : ∃ free : Definition73AllEdgeRealAssociatedVariables d OutT,
          definition73BottomEndPhaseRestriction free.1 =
            joinAt cut.freeBottom (leaf.1 topEdge, inherited) ∧
          ∀ atom, free ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon
      · obtain ⟨free, readsFree, regularFree⟩ := someFreeAt
        change ∫⁻ free, Q (recoverOriginalCutPair data wf selection d (free, leaf))
          ∂(canonicalSchedule awf).definition73RawBottomBoundaryKernel (canonicalFamily awf)
            epsilon (joinAt cut.freeBottom (leaf.1 topEdge, inherited)) = 0
        rw [(canonicalSchedule awf).definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
          (awf).linePathWellFormed (canonicalFamily awf) epsilon _ free readsFree regularFree,
          lintegral_dirac]
        refine supportQ free leaf regularFree (topRead _ free readsFree).symm ?_ outside
        rw [causalAt _ free readsFree regularFree]
        exact onB
      · change ∫⁻ free, Q (recoverOriginalCutPair data wf selection d (free, leaf))
          ∂(canonicalSchedule awf).definition73RawBottomBoundaryKernel (canonicalFamily awf)
            epsilon (joinAt cut.freeBottom (leaf.1 topEdge, inherited)) = 0
        rw [(canonicalSchedule awf).definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
          (awf).linePathWellFormed (canonicalFamily awf) epsilon _ someFreeAt,
          lintegral_zero_measure]
    -- step 1: the parent's raw law is the leaf's raw law at the copied bottom
    have step1 : ∀ leafBottoms, ∫⁻ state, Q state
        ∂(canonicalSchedule wf).definition73RawBottomBoundaryKernel (canonicalFamily wf) epsilon
          (cut.merge (inherited, leafBottoms)) =
        ∫⁻ leaf, P leaf
          ∂(canonicalSchedule bwf).definition73RawBottomBoundaryKernel (canonicalFamily bwf) epsilon
            (joinAt bottomEdge (beta0, leafBottoms)) := by
      intro leafBottoms
      by_cases someParent : ∃ state : Definition73AllEdgeRealAssociatedVariables d data.incidence,
          definition73BottomEndPhaseRestriction state.1 = cut.merge (inherited, leafBottoms) ∧
            ∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon
      · obtain ⟨state, readsState, regularState⟩ := someParent
        rw [(canonicalSchedule wf).definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
          hp (canonicalFamily wf) epsilon _ state readsState regularState, lintegral_dirac]
        obtain ⟨regularFree, regularLeaf, copied⟩ := original_regular_outputs data wf selection full
          (canonicalFamily wf) (canonicalFamily awf) (canonicalFamily bwf) epsilon state
          regularState
        have freeReads := cut.free_bottoms readsState
        have leafReads := cut.leaf_bottoms readsState
        have bottomValue : (generalCutOutputState data wf selection false
            (generalCutOriginalState hp ha selection state)).1 bottomEdge.1 = beta0 :=
          (copied ⟨bottomEdge.1, bottomFixed⟩).trans (causalAt _ _ freeReads regularFree)
        have topValue : (generalCutOutputState data wf selection false
            (generalCutOriginalState hp ha selection state)).1 topEdge =
            (generalCutOutputState data wf selection true
              (generalCutOriginalState hp ha selection state)).1 cut.freeBottom.1 :=
          (copied ⟨topEdge, topFixed⟩).trans (cut.copiedTop epsilon _ regularFree)
        rw [bottomValue] at leafReads
        rw [(canonicalSchedule bwf).definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
          (bwf).linePathWellFormed (canonicalFamily bwf) epsilon _ _ leafReads regularLeaf,
          lintegral_dirac]
        change Q state = onBottom.indicator inner _
        rw [Set.indicator_of_mem (show _ ∈ onBottom from bottomValue)]
        change Q state = ∫⁻ free, Q (recoverOriginalCutPair data wf selection d (free, _))
          ∂(canonicalSchedule awf).definition73RawBottomBoundaryKernel (canonicalFamily awf)
            epsilon (joinAt cut.freeBottom (_, inherited))
        rw [topValue,
          (canonicalSchedule awf).definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
            (awf).linePathWellFormed (canonicalFamily awf) epsilon _ _ freeReads regularFree,
          lintegral_dirac]
        exact congrArg Q (recoverOriginalCutPair_read data wf selection d state).symm
      · rw [(canonicalSchedule wf).definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
          hp (canonicalFamily wf) epsilon _ someParent, lintegral_zero_measure]
        symm
        by_cases someLeaf : ∃ leaf : Definition73AllEdgeRealAssociatedVariables d OutF,
            definition73BottomEndPhaseRestriction leaf.1 = joinAt bottomEdge (beta0, leafBottoms) ∧
              ∀ atom, leaf ∈ (canonicalFamily bwf atom).definition73RegularContactStateSet epsilon
        · obtain ⟨leaf, readsLeaf, regularLeaf⟩ := someLeaf
          rw [(canonicalSchedule bwf).definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
            (bwf).linePathWellFormed (canonicalFamily bwf) epsilon _ leaf readsLeaf regularLeaf,
            lintegral_dirac]
          refine Set.indicator_apply_eq_zero.mpr fun _ => ?_
          by_cases someFreeAt : ∃ free : Definition73AllEdgeRealAssociatedVariables d OutT,
              definition73BottomEndPhaseRestriction free.1 =
                joinAt cut.freeBottom (leaf.1 topEdge, inherited) ∧
              ∀ atom, free ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon
          · exfalso
            obtain ⟨free, readsFree, regularFree⟩ := someFreeAt
            apply someParent
            refine ⟨recoverOriginalCutPair data wf selection d (free, leaf),
              cut.recover_bottoms readsFree readsLeaf,
              cut.reverse epsilon free leaf regularFree regularLeaf ?_⟩
            rintro ⟨edge, fixedEdge⟩
            rcases fixedCases edge fixedEdge with top | bottom
            · have same : (⟨edge, fixedEdge⟩ : Definition73FixedEdge OutF) =
                  ⟨topEdge, topFixed⟩ := Subtype.ext top
              rw [same, cut.copiedTop epsilon free regularFree, topRead _ free readsFree]
            · have same : (⟨edge, fixedEdge⟩ : Definition73FixedEdge OutF) =
                  ⟨bottomEdge.1, bottomFixed⟩ := Subtype.ext bottom
              rw [same]
              have read := congrFun readsLeaf bottomEdge
              simp only [definition73BottomEndPhaseRestriction] at read
              rw [joinAt_self] at read
              change leaf.1 bottomEdge.1 = _
              rw [read]
              exact (causalAt _ free readsFree regularFree).symm
          · change ∫⁻ free, Q (recoverOriginalCutPair data wf selection d (free, leaf))
              ∂(canonicalSchedule awf).definition73RawBottomBoundaryKernel (canonicalFamily awf)
                epsilon (joinAt cut.freeBottom (leaf.1 topEdge, inherited)) = 0
            rw [(canonicalSchedule awf).definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
              (awf).linePathWellFormed (canonicalFamily awf) epsilon _ someFreeAt,
              lintegral_zero_measure]
        · rw [(canonicalSchedule bwf).definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
            (bwf).linePathWellFormed (canonicalFamily bwf) epsilon _ someLeaf,
            lintegral_zero_measure]
    -- step 3: the kernel at (t, beta0) is the free raw law of the step value
    have step3 : ∀ t : PhasePoint d, ∫⁻ leaf, P leaf ∂kernel (t, beta0) =
        ∫⁻ free, ∫⁻ leaf, Q (recoverOriginalCutPair data wf selection d (free, leaf))
          ∂kernel (copiedBoundary data wf selection full d free ⟨topEdge, topFixed⟩,
            copiedBoundary data wf selection full d free ⟨bottomEdge.1, bottomFixed⟩)
          ∂(canonicalSchedule awf).definition73RawBottomBoundaryKernel (canonicalFamily awf) epsilon
            (joinAt cut.freeBottom (t, inherited)) := by
      intro t
      have reading : ∫⁻ leaf, P leaf ∂kernel (t, beta0) =
          ∫⁻ leaf, (∫⁻ free, Q (recoverOriginalCutPair data wf selection d (free, leaf))
            ∂(canonicalSchedule awf).definition73RawBottomBoundaryKernel (canonicalFamily awf)
              epsilon (joinAt cut.freeBottom (t, inherited))) ∂kernel (t, beta0) := by
        have innerAt : Measurable (fun leaf : Definition73AllEdgeRealAssociatedVariables d OutF =>
            ∫⁻ free, Q (recoverOriginalCutPair data wf selection d (free, leaf))
              ∂(canonicalSchedule awf).definition73RawBottomBoundaryKernel (canonicalFamily awf)
                epsilon (joinAt cut.freeBottom (t, inherited))) := by
          have body : Measurable (fun pair : Definition73AllEdgeRealAssociatedVariables d OutF ×
              Definition73AllEdgeRealAssociatedVariables d OutT =>
              Q (recoverOriginalCutPair data wf selection d (pair.2, pair.1))) :=
            hQ.comp (recoverMeasurable.comp (measurable_snd.prodMk measurable_fst))
          haveI := (canonicalSchedule awf).isSFiniteKernel_definition73RawBottomBoundaryKernel
            (d := d) (canonicalFamily awf) epsilon
          exact body.lintegral_kernel_prod_right'
            (κ := ((canonicalSchedule awf).definition73RawBottomBoundaryKernel (canonicalFamily awf)
              epsilon).comap (fun _ => joinAt cut.freeBottom (t, inherited)) measurable_const)
        apply kernelCongr (t, beta0) _ _ hP innerAt
        intro leaf topIs bottomIs
        change onBottom.indicator inner leaf = _
        rw [Set.indicator_of_mem (show leaf ∈ onBottom from bottomIs)]
        change ∫⁻ free, Q (recoverOriginalCutPair data wf selection d (free, leaf))
          ∂(canonicalSchedule awf).definition73RawBottomBoundaryKernel (canonicalFamily awf)
            epsilon (joinAt cut.freeBottom (leaf.1 topEdge, inherited)) = _
        rw [topIs]
      rw [reading]
      by_cases someFreeAt : ∃ free : Definition73AllEdgeRealAssociatedVariables d OutT,
          definition73BottomEndPhaseRestriction free.1 = joinAt cut.freeBottom (t, inherited) ∧
            ∀ atom, free ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon
      · obtain ⟨free, readsFree, regularFree⟩ := someFreeAt
        rw [(canonicalSchedule awf).definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
          (awf).linePathWellFormed (canonicalFamily awf) epsilon _ free readsFree regularFree]
        simp only [lintegral_dirac]
        rw [cut.copiedTop epsilon free regularFree, topRead _ free readsFree,
          causalAt t free readsFree regularFree]
      · rw [(canonicalSchedule awf).definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
          (awf).linePathWellFormed (canonicalFamily awf) epsilon _ someFreeAt]
        simp only [lintegral_zero_measure, lintegral_zero]
    calc _ = ∫⁻ leafBottoms, ∫⁻ leaf, P leaf
          ∂(canonicalSchedule bwf).definition73RawBottomBoundaryKernel (canonicalFamily bwf) epsilon
            (joinAt bottomEdge (beta0, leafBottoms)) := lintegral_congr step1
      _ = ∫⁻ t, ∫⁻ leaf, P leaf ∂kernel (t, beta0) := fiber beta0 P hP supportP
      _ = _ := lintegral_congr step3
  · have zeroRight : ∀ t : PhasePoint d, ∫⁻ free, ∫⁻ leaf,
        Q (recoverOriginalCutPair data wf selection d (free, leaf))
          ∂kernel (copiedBoundary data wf selection full d free ⟨topEdge, topFixed⟩,
            copiedBoundary data wf selection full d free ⟨bottomEdge.1, bottomFixed⟩)
        ∂(canonicalSchedule awf).definition73RawBottomBoundaryKernel (canonicalFamily awf)
          epsilon (joinAt cut.freeBottom (t, inherited)) = 0 := by
      intro t
      rw [(canonicalSchedule awf).definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
        (awf).linePathWellFormed (canonicalFamily awf) epsilon _
          (fun present => someFree ⟨t, present⟩), lintegral_zero_measure]
    have zeroLeft : ∀ leafBottoms, ∫⁻ state, Q state
        ∂(canonicalSchedule wf).definition73RawBottomBoundaryKernel (canonicalFamily wf) epsilon
          (cut.merge (inherited, leafBottoms)) = 0 := by
      intro leafBottoms
      by_cases someParent : ∃ state : Definition73AllEdgeRealAssociatedVariables d data.incidence,
          definition73BottomEndPhaseRestriction state.1 = cut.merge (inherited, leafBottoms) ∧
            ∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon
      · exfalso
        obtain ⟨state, readsState, regularState⟩ := someParent
        obtain ⟨regularFree, _, _⟩ := original_regular_outputs data wf selection full
          (canonicalFamily wf) (canonicalFamily awf) (canonicalFamily bwf) epsilon state
          regularState
        exact someFree ⟨_, _, cut.free_bottoms readsState, regularFree⟩
      · rw [(canonicalSchedule wf).definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
          hp (canonicalFamily wf) epsilon _ someParent, lintegral_zero_measure]
    simp only [zeroLeft, zeroRight, lintegral_zero]

/-- **The unnormalized source identity of a two-sided `{33B}` cut.** -/
theorem TwoSidedCutE.source
    (cut : TwoSidedCutE data wf selection full topEdge bottomEdge topFixed bottomFixed)
    (fixedCases : ∀ edge, edge ∈ (OutF).fixedEndEdges → edge = topEdge ∨ edge = bottomEdge.1)
    (kernel : Kernel (PhasePoint d × PhasePoint d)
      (Definition73AllEdgeRealAssociatedVariables d OutF)) [IsSFiniteKernel kernel]
    (support : Set (Definition73AllEdgeRealAssociatedVariables d OutF)) {epsilon : ℝ}
    (kernelCongr : ∀ (pair : PhasePoint d × PhasePoint d)
      (P P' : Definition73AllEdgeRealAssociatedVariables d OutF → ℝ≥0∞),
      Measurable P → Measurable P' →
      (∀ leaf : Definition73AllEdgeRealAssociatedVariables d OutF,
        leaf.1 topEdge = pair.1 → leaf.1 bottomEdge.1 = pair.2 → P leaf = P' leaf) →
      ∫⁻ leaf, P leaf ∂kernel pair = ∫⁻ leaf, P' leaf ∂kernel pair)
    (fiber : ∀ (beta : PhasePoint d)
      (P : Definition73AllEdgeRealAssociatedVariables d OutF → ℝ≥0∞), Measurable P →
      (∀ leaf, leaf ∉ support → P leaf = 0) →
      ∫⁻ rest, ∫⁻ leaf, P leaf
          ∂(canonicalSchedule bwf).definition73RawBottomBoundaryKernel (canonicalFamily bwf)
            epsilon (joinAt bottomEdge (beta, rest)) =
        ∫⁻ t, ∫⁻ leaf, P leaf ∂kernel (t, beta))
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q)
    (supportQ : ∀ (free : Definition73AllEdgeRealAssociatedVariables d OutT)
      (leaf : Definition73AllEdgeRealAssociatedVariables d OutF),
      (∀ atom, free ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) →
      leaf.1 topEdge = free.1 cut.freeBottom.1 →
      leaf.1 bottomEdge.1 =
        copiedBoundary data wf selection full d free ⟨bottomEdge.1, bottomFixed⟩ →
      leaf ∉ support → Q (recoverOriginalCutPair data wf selection d (free, leaf)) = 0) :
    ∫⁻ state, Q state ∂actualSource data wf d epsilon =
      ∫⁻ free, ∫⁻ output, Q output ∂twoSidedStepKernel full topFixed bottomFixed kernel free
        ∂actualSource (Out data wf selection true) awf d epsilon := by
  have stepMeasurable : Measurable (fun free : Definition73AllEdgeRealAssociatedVariables d OutT =>
      ∫⁻ output, Q output ∂twoSidedStepKernel full topFixed bottomFixed kernel free) :=
    hQ.lintegral_kernel
  unfold actualSource
  rw [(canonicalSchedule wf).lintegral_definition73ScheduledRegularJointMeasure
      (canonicalFamily wf) epsilon hQ,
    (canonicalSchedule awf).lintegral_definition73ScheduledRegularJointMeasure
      (canonicalFamily awf) epsilon stepMeasurable]
  have leftMeasurable := hQ.lintegral_kernel
    (κ := (canonicalSchedule wf).definition73RawBottomBoundaryKernel (canonicalFamily wf) epsilon)
  have rightMeasurable := stepMeasurable.lintegral_kernel
    (κ := (canonicalSchedule awf).definition73RawBottomBoundaryKernel (canonicalFamily awf)
      epsilon)
  have leftComposed : Measurable (fun pair => ∫⁻ state, Q state
      ∂(canonicalSchedule wf).definition73RawBottomBoundaryKernel (canonicalFamily wf) epsilon
        (cut.merge pair)) := leftMeasurable.comp cut.measurable_merge
  have rightComposed : Measurable (fun pair => ∫⁻ free,
      ∫⁻ output, Q output ∂twoSidedStepKernel full topFixed bottomFixed kernel free
      ∂(canonicalSchedule awf).definition73RawBottomBoundaryKernel (canonicalFamily awf) epsilon
        (joinAt cut.freeBottom pair)) :=
    rightMeasurable.comp (measurable_joinAt cut.freeBottom)
  rw [← cut.measurePreserving_merge.lintegral_comp leftMeasurable,
    lintegral_prod _ leftComposed.aemeasurable,
    ← (measurePreserving_joinAt cut.freeBottom).lintegral_comp rightMeasurable,
    lintegral_prod_symm _ rightComposed.aemeasurable]
  exact lintegral_congr fun inherited => cut.inherited_identity fixedCases kernel support
    kernelCongr fiber hQ supportQ inherited

/-- **The normalized one-step law of a two-sided `{33B}` cut**
(`KeptStepLaw`-shaped): the parent's normalized full source equals the free
output's normalized full source of the leaf's normalized step kernel. -/
theorem TwoSidedCutE.stepLaw
    (cut : TwoSidedCutE data wf selection full topEdge bottomEdge topFixed bottomFixed)
    (fixedCases : ∀ edge, edge ∈ (OutF).fixedEndEdges → edge = topEdge ∨ edge = bottomEdge.1)
    (kernel : Kernel (PhasePoint d × PhasePoint d)
      (Definition73AllEdgeRealAssociatedVariables d OutF)) [IsSFiniteKernel kernel]
    (support : Set (Definition73AllEdgeRealAssociatedVariables d OutF)) {epsilon : ℝ}
    (he : 0 < epsilon)
    (kernelCongr : ∀ (pair : PhasePoint d × PhasePoint d)
      (P P' : Definition73AllEdgeRealAssociatedVariables d OutF → ℝ≥0∞),
      Measurable P → Measurable P' →
      (∀ leaf : Definition73AllEdgeRealAssociatedVariables d OutF,
        leaf.1 topEdge = pair.1 → leaf.1 bottomEdge.1 = pair.2 → P leaf = P' leaf) →
      ∫⁻ leaf, P leaf ∂kernel pair = ∫⁻ leaf, P' leaf ∂kernel pair)
    (fiber : ∀ (beta : PhasePoint d)
      (P : Definition73AllEdgeRealAssociatedVariables d OutF → ℝ≥0∞), Measurable P →
      (∀ leaf, leaf ∉ support → P leaf = 0) →
      ∫⁻ rest, ∫⁻ leaf, P leaf
          ∂(canonicalSchedule bwf).definition73RawBottomBoundaryKernel (canonicalFamily bwf)
            epsilon (joinAt bottomEdge (beta, rest)) =
        ∫⁻ t, ∫⁻ leaf, P leaf ∂kernel (t, beta))
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q)
    (supportQ : ∀ (free : Definition73AllEdgeRealAssociatedVariables d OutT)
      (leaf : Definition73AllEdgeRealAssociatedVariables d OutF),
      (∀ atom, free ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon) →
      leaf.1 topEdge = free.1 cut.freeBottom.1 →
      leaf.1 bottomEdge.1 =
        copiedBoundary data wf selection full d free ⟨bottomEdge.1, bottomFixed⟩ →
      leaf ∉ support → Q (recoverOriginalCutPair data wf selection d (free, leaf)) = 0) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, Q state ∂actualSource data wf d epsilon) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d OutT epsilon) *
        ∫⁻ state, ENNReal.ofReal (definition73AssociatedEpsilonFactor d OutF epsilon) *
          ∫⁻ output, Q output ∂twoSidedStepKernel full topFixed bottomFixed kernel state
          ∂actualSource (Out data wf selection true) awf d epsilon := by
  rw [cut.source fixedCases kernel support kernelCongr fiber hQ supportQ]
  exact normalized_cut_factor data wf selection d he _

end Law

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
