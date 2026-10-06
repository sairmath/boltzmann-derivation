module

public import Boltzmann.Estimates.Section92ActualThirtyThreeAFoldSupport
public import Boltzmann.Estimates.Section92ActualThirtyThreeAFoldEvent
public import Boltzmann.Estimates.Section92ActualThirtyThreeAFoldEventO
public import Boltzmann.Estimates.Section92ActualThirtyThreeATubeVolumeUniform

/-!
# The `{33A}` node transfer cost at the `{3}` step: tube plus near window

Locked arXiv:2408.07818v3: Proposition 9.3(1), (9.22) and (9.25)--(9.29),
printed pp. 78--79; Definition 9.4(3b), (9.47), printed p. 83; Proposition
9.1(1)--(2), (9.2)--(9.5), printed pp. 75--76; the per-molecule bound (9.78),
printed p. 89.

A good `{33A}` component `{m, n}` is folded as the `{2}` atom `n` and then
the `{3}` atom `m`.  At the node of `m` the support of the lift is the event
`farEvent ∪ nearEvent` of the node's parent states:

* `farEvent`: read through the actual fixed and free readers of the cut at
  `m`, every velocity of the fixed child is capped by `R`, the copied line
  `e₇` (a free-output edge) has velocity `≤ R`, the clock of `m` is
  `≤ T` in absolute value, and the line of the bond `e` of `m` meets the line
  `e₇` within `ε` at a clock `s` of `n` with `|s| ≤ T`, together with the
  alternative (9.22) `ε^(1-υ) ≤ max |x₁ - x₇| |v₁ - v₇| ∨ ε^υ ≤ |t_m - s|`
  (`x₁, v₁` the fixed end of `m`);
* `nearEvent`: the clock of `m` lies in `(c - r, c + r)` (distinct layers).

The node's own chart child is identified with the tube estimate's chart
(`chart_slots`): the fixed side of the chart presentation carries the fixed
end and the partner `chartPartner sign ε z₁ θ`, the other side the
Definition 7.3 output; so the child's bond edge at slot `slot` is
`bondPhase kind sign slot ε z₁ θ` (C top-first: `.plus`; C bottom-last and
both O sides: `.minus`).  A chart point whose parent is in `farEvent` is in
`contactEvent` (`mem_contactEvent_of_far`); in `nearEvent` its clock is in
the near window.  The event chart integral is then at most the tube bound
of `Section92ActualThirtyThreeATubeVolume` plus the near window:

  `ofReal (ε^υ |log ε|^K) + ofReal (2 r) · collisionLocalizationMass γ d`,
  `K = (d+1) max 0 Cstar + 3`,

and `thirtyThreeA_normal_c_node_cost` / `thirtyThreeA_normal_o_three_node_cost`
give HUB's per-node format with that cost times the previous constant.

Nonclaims: the identification of the bond with a chart slot (`bondIsSlot`)
is a combinatorial input; the derivation of the node event from the
`{2}` contact and Definition 9.4(3b) is in `..._node_event`.  No fold over a
whole word, no rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualThirtyThreeANodeCost

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MixedFixedRootComposition MixedFixedRootComposition.Blocks ActualNativeFreeSpine
open ActualNormalCNativeState ActualTopCCopiedAnchor
open GeneralCutRawStateRecovery ActualNormalThreeAngularChart
open RawIncidence.OvSegment.GeneralCutPhaseReader RawIncidence.OvSegment.GeneralCutFixedData
open RawIncidence.OvSegment.GeneralCutOriginalFactors MoleculeData.GeneralCutOutputVolume
open GeneralCutOutputAtomKernel
open Section92ActualCanonicalPrefixJoint
open Section92ActualThirtyThreeAFoldSupport
open Section92ActualThirtyThreeAFoldEvent
open Section92ActualThirtyThreeATubeVolume
open scoped ENNReal InnerProductSpace

noncomputable section

/-! ## The cut readers read original values -/

section Readers

variable (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)

/-- Every whole-cut phase is the phase of an original edge: a star edge reads
its own label, a fixed copy reads the anchor bond of its class. -/
theorem cutPhase_exists_original {d : ℕ}
    (source : Definition73AllEdgePhaseConfiguration d data.incidence)
    (edge : (generalCutData data wf selection).incidence.Edge) :
    ∃ original : data.incidence.Edge,
      generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic selection d source edge =
        source original := by
  by_cases star : edge ∈ (generalCutData data wf selection).incidence.starEdges
  · exact ⟨_, generalCutPhaseReader_star wf.linePathWellFormed wf.parentAcyclic selection d
      source ⟨edge, star⟩⟩
  · have fixedMem : edge ∈ (generalCutData data wf selection).incidence.fixedEndEdges := by
      rw [RawIncidence.mem_starEdges] at star
      rw [RawIncidence.mem_fixedEndEdges]
      cases form : (generalCutData data wf selection).incidence.edgeForm edge with
      | bond => exact absurd (Or.inl form) star
      | nonemptyEnd status =>
          cases status with
          | fixed => rfl
          | free => exact absurd (Or.inr (Or.inl form)) star
      | emptyEnd => exact absurd (Or.inr (Or.inr form)) star
    have read := generalCutPhaseReader_fixed wf.linePathWellFormed wf.parentAcyclic selection d
      source ⟨edge, fixedMem⟩
    rcases block : generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic selection
        ⟨edge, fixedMem⟩ with original | copy
    · rw [block] at read
      exact ⟨original.val, read⟩
    · rw [block] at read
      exact ⟨_, read⟩

/-- Velocity caps on every original edge give the same caps on every edge
of either output of the cut, read by the actual output reader. -/
theorem output_caps {d : ℕ} (side : Bool) (Rcap : ℝ)
    (parent : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (caps : ∀ edge, ‖(parent.1 edge).2‖ ≤ Rcap)
    (edge : (generalCutOutputData data wf selection side).incidence.Edge) :
    ‖((generalCutOutputState data wf selection side
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection parent)).1
        edge).2‖ ≤ Rcap := by
  obtain ⟨original, read⟩ := cutPhase_exists_original data wf selection parent.1
    (generalCutOutputEdgeEquiv data wf selection side edge).val
  rw [generalCutOutputState_phase]
  change ‖(generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic selection d parent.1
    (generalCutOutputEdgeEquiv data wf selection side edge).val).2‖ ≤ Rcap
  rw [read]
  exact caps original

/-- An output star edge is read at its original label. -/
theorem output_star_read {d : ℕ} (side : Bool)
    (parent : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (edge : Definition73StarEdge (generalCutOutputData data wf selection side).incidence) :
    (generalCutOutputState data wf selection side
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection parent)).1
        edge.val =
      parent.1 (generalCutOutputOriginalStarSumEquiv data wf selection
        (match side, edge with
          | true, edge => Sum.inl edge
          | false, edge => Sum.inr edge)).val := by
  cases side with
  | true =>
      rw [generalCutOutputState_phase]
      exact generalCutPhaseReader_star wf.linePathWellFormed wf.parentAcyclic selection d
        parent.1 (generalCutOutputStarSumEquiv data wf selection (Sum.inl edge))
  | false =>
      rw [generalCutOutputState_phase]
      exact generalCutPhaseReader_star wf.linePathWellFormed wf.parentAcyclic selection d
        parent.1 (generalCutOutputStarSumEquiv data wf selection (Sum.inr edge))

end Readers

/-! ## The node event -/

section Event

variable {d : ℕ}

/-- The far event on pairs (fixed child, free output) of the cut at `m`. -/
def farPairs {MF MT : RawIncidence} (bondEdge fixedEdge : MF.Edge) (atom : MF.Atom)
    (sevenEdge : MT.Edge) (epsilon upsilon T Rcap : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d MF ×
      Definition73AllEdgeRealAssociatedVariables d MT) :=
  {pair | (∀ edge, ‖(pair.1.1 edge).2‖ ≤ Rcap) ∧ ‖(pair.2.1 sevenEdge).2‖ ≤ Rcap ∧
    |pair.1.2 atom| ≤ T ∧
    ∃ s : ℝ, |s| ≤ T ∧
      ‖(pair.1.1 bondEdge).1 - (pair.2.1 sevenEdge).1 +
        s • ((pair.1.1 bondEdge).2 - (pair.2.1 sevenEdge).2)‖ ≤ epsilon ∧
      (epsilon ^ (1 - upsilon) ≤ max ‖(pair.1.1 fixedEdge).1 - (pair.2.1 sevenEdge).1‖
          ‖(pair.1.1 fixedEdge).2 - (pair.2.1 sevenEdge).2‖ ∨
        epsilon ^ upsilon ≤ |pair.1.2 atom - s|)}

/-- A projection along a compact clock window keeps closedness. -/
theorem isClosed_exists_abs_le {X : Type*} [TopologicalSpace X] (F : Set (X × ℝ))
    (hF : IsClosed F) (T : ℝ) : IsClosed {x | ∃ s : ℝ, |s| ≤ T ∧ (x, s) ∈ F} := by
  haveI : CompactSpace (Set.Icc (-T) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have closed : IsClosed {p : X × Set.Icc (-T) T | (p.1, (p.2 : ℝ)) ∈ F} :=
    hF.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have image := isClosedMap_fst_of_compactSpace _ closed
  convert image using 1
  ext x
  constructor
  · rintro ⟨s, hs, member⟩
    exact ⟨(x, ⟨s, abs_le.mp hs⟩), member, rfl⟩
  · rintro ⟨⟨y, s⟩, member, rfl⟩
    exact ⟨s, abs_le.mpr s.2, member⟩

theorem isClosed_farPairs {MF MT : RawIncidence} (bondEdge fixedEdge : MF.Edge) (atom : MF.Atom)
    (sevenEdge : MT.Edge) (epsilon upsilon T Rcap : ℝ) :
    IsClosed (farPairs (d := d) bondEdge fixedEdge atom sevenEdge epsilon upsilon T Rcap) := by
  have caps : IsClosed {pair : Definition73AllEdgeRealAssociatedVariables d MF ×
      Definition73AllEdgeRealAssociatedVariables d MT | ∀ edge, ‖(pair.1.1 edge).2‖ ≤ Rcap} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun edge => isClosed_le (by fun_prop) continuous_const
  have seven : IsClosed {pair : Definition73AllEdgeRealAssociatedVariables d MF ×
      Definition73AllEdgeRealAssociatedVariables d MT | ‖(pair.2.1 sevenEdge).2‖ ≤ Rcap} :=
    isClosed_le (by fun_prop) continuous_const
  have clock : IsClosed {pair : Definition73AllEdgeRealAssociatedVariables d MF ×
      Definition73AllEdgeRealAssociatedVariables d MT | |pair.1.2 atom| ≤ T} :=
    isClosed_le (by fun_prop) continuous_const
  have inner : IsClosed {q : (Definition73AllEdgeRealAssociatedVariables d MF ×
      Definition73AllEdgeRealAssociatedVariables d MT) × ℝ |
      ‖(q.1.1.1 bondEdge).1 - (q.1.2.1 sevenEdge).1 +
        q.2 • ((q.1.1.1 bondEdge).2 - (q.1.2.1 sevenEdge).2)‖ ≤ epsilon ∧
      (epsilon ^ (1 - upsilon) ≤ max ‖(q.1.1.1 fixedEdge).1 - (q.1.2.1 sevenEdge).1‖
          ‖(q.1.1.1 fixedEdge).2 - (q.1.2.1 sevenEdge).2‖ ∨
        epsilon ^ upsilon ≤ |q.1.1.2 atom - q.2|)} := by
    simp only [Set.ofPred_and, Set.ofPred_or]
    refine (isClosed_le ?_ continuous_const).inter
      ((isClosed_le continuous_const ?_).union (isClosed_le continuous_const ?_))
    · fun_prop
    · fun_prop
    · fun_prop
  have contact := isClosed_exists_abs_le _ inner T
  exact caps.inter (seven.inter (clock.inter contact))

/-- **The far event** at the node of the `{3}` atom `site`, read through the
actual fixed and free readers of its cut. -/
def farEvent (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)
    (bondEdge fixedEdge : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.Edge)
    (atom : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.Atom)
    (sevenEdge : (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.Edge)
    (epsilon upsilon T Rcap : ℝ) : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  (fun parent => (ActualNormalCFixedReadback.actualFixedReader data wf site parent,
    ActualNativeKeptFreeReadback.freeReader data wf (Finset.univ.erase site) d parent)) ⁻¹'
    farPairs bondEdge fixedEdge atom sevenEdge epsilon upsilon T Rcap

theorem measurableSet_farEvent (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom)
    (bondEdge fixedEdge : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.Edge)
    (atom : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.Atom)
    (sevenEdge : (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.Edge)
    (epsilon upsilon T Rcap : ℝ) :
    MeasurableSet (farEvent (d := d) data wf site bondEdge fixedEdge atom sevenEdge
      epsilon upsilon T Rcap) := by
  have fixedReader : Measurable (ActualNormalCFixedReadback.actualFixedReader (d := d) data wf site) :=
    (measurable_generalCutOutputState data wf (Finset.univ.erase site) false).comp
      (RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction.measurable_generalCutOriginalState
        wf.linePathWellFormed wf.parentAcyclic (Finset.univ.erase site) d)
  exact (fixedReader.prodMk (ActualNativeKeptFreeReadback.measurable_freeReader data wf
    (Finset.univ.erase site) d))
      (isClosed_farPairs bondEdge fixedEdge atom sevenEdge epsilon upsilon T Rcap).measurableSet

/-- **The near event**: the clock of `site` lies in `(c - r, c + r)`. -/
def nearEvent {M : RawIncidence} (site : M.Atom) (c r : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  {parent | parent.2 site ∈ Set.Ioo (c - r) (c + r)}

theorem measurableSet_nearEvent {M : RawIncidence} (site : M.Atom) (c r : ℝ) :
    MeasurableSet (nearEvent (d := d) site c r) :=
  measurableSet_Ioo.preimage ((measurable_pi_apply site).comp measurable_snd)

end Event

/-! ## The chart child against the tube chart -/

section ChartSlots

variable {M : RawIncidence} {atom : M.Atom} {d : ℕ}

/-- The opposite side. -/
def oppositeSide : Side → Side
  | .bottom => .top
  | .top => .bottom

/-- The ordered pair of one side of a presentation. -/
def sidePair (P : M.Definition73AtomBranchPresentation atom) (side : Side)
    (z : Definition73AllEdgePhaseConfiguration d M) : PhasePoint d × PhasePoint d :=
  match side with
  | .bottom => P.incomingPhasePair z
  | .top => P.outgoingPhasePair z

/-- The edge of a chart presentation holding the bond at a tube slot: the
partner is slot 1 of the fixed side, the serial outputs are the other side. -/
def chartSlotEdge (P : M.Definition73AtomBranchPresentation atom) (fixedSide : Side)
    (slot : BondSlot) : M.Edge :=
  match fixedSide, slot with
  | .bottom, .partner => P.bottomEdgeAtSlot 1
  | .bottom, .serialFirst => P.topEdgeAtSlot 0
  | .bottom, .serialSecond => P.topEdgeAtSlot 1
  | .top, .partner => P.topEdgeAtSlot 1
  | .top, .serialFirst => P.bottomEdgeAtSlot 0
  | .top, .serialSecond => P.bottomEdgeAtSlot 1

/-- **Chart identification.**  A child whose fixed-side pair is the fixed end
and the chart partner, and whose other side is the Definition 7.3 output,
carries at every slot edge exactly the tube estimate's `bondPhase`. -/
theorem chart_slots (P : M.Definition73AtomBranchPresentation atom)
    (child : Definition73AllEdgeRealAssociatedVariables d M) (side : Side) (kind : AtomKind)
    (sign : ChartSign) (epsilon : ℝ) (anchor : PhasePoint d) (theta : AngularVariables d)
    (fixedPair : sidePair P side child.1 = (anchor, chartPartner sign epsilon anchor theta))
    (otherPair : sidePair P (oppositeSide side) child.1 =
      definition73SerialOutput kind epsilon (theta.1, (anchor, chartPartner sign epsilon anchor theta)))
    (slot : BondSlot) :
    child.1 (chartSlotEdge P side slot) = bondPhase kind sign slot epsilon anchor theta := by
  cases side with
  | bottom =>
      simp only [sidePair, oppositeSide] at fixedPair otherPair
      rw [incoming_slots] at fixedPair
      rw [outgoing_slots] at otherPair
      cases slot with
      | partner => exact congrArg Prod.snd fixedPair
      | serialFirst => exact congrArg Prod.fst otherPair
      | serialSecond => exact congrArg Prod.snd otherPair
  | top =>
      simp only [sidePair, oppositeSide] at fixedPair otherPair
      rw [outgoing_slots] at fixedPair
      rw [incoming_slots] at otherPair
      cases slot with
      | partner => exact congrArg Prod.snd fixedPair
      | serialFirst => exact congrArg Prod.fst otherPair
      | serialSecond => exact congrArg Prod.snd otherPair

/-- The fixed end of the chart child is the anchor. -/
theorem chart_fixed (P : M.Definition73AtomBranchPresentation atom)
    (child : Definition73AllEdgeRealAssociatedVariables d M) (side : Side) (epsilon : ℝ)
    (sign : ChartSign) (anchor : PhasePoint d) (theta : AngularVariables d)
    (fixedPair : sidePair P side child.1 = (anchor, chartPartner sign epsilon anchor theta)) :
    child.1 (match side with
      | .bottom => P.bottomEdgeAtSlot 0
      | .top => P.topEdgeAtSlot 0) = anchor := by
  cases side with
  | bottom =>
      simp only [sidePair] at fixedPair
      rw [incoming_slots] at fixedPair
      exact congrArg Prod.fst fixedPair
  | top =>
      simp only [sidePair] at fixedPair
      rw [outgoing_slots] at fixedPair
      exact congrArg Prod.fst fixedPair

/-- **Support to contact event.**  A chart child whose readers satisfy the far
conditions puts its chart point in the tube estimate's `contactEvent`. -/
theorem mem_contactEvent_of_far (P : M.Definition73AtomBranchPresentation atom)
    (child : Definition73AllEdgeRealAssociatedVariables d M) (side : Side) (kind : AtomKind)
    (sign : ChartSign) (slot : BondSlot) (epsilon upsilon T Rcap : ℝ) (anchor z₇ : PhasePoint d)
    (theta : AngularVariables d)
    (slots : ∀ slot', child.1 (chartSlotEdge P side slot') =
      bondPhase kind sign slot' epsilon anchor theta)
    (time : child.2 atom = theta.1)
    (bondEdge fixedEdge : M.Edge) (bondIsSlot : bondEdge = chartSlotEdge P side slot)
    (fixedIsAnchor : child.1 fixedEdge = anchor)
    (caps : ∀ edge, ‖(child.1 edge).2‖ ≤ Rcap) (sevenCap : ‖z₇.2‖ ≤ Rcap)
    (clockCap : |child.2 atom| ≤ T)
    (contact : ∃ s : ℝ, |s| ≤ T ∧
      ‖(child.1 bondEdge).1 - z₇.1 + s • ((child.1 bondEdge).2 - z₇.2)‖ ≤ epsilon ∧
      (epsilon ^ (1 - upsilon) ≤ max ‖(child.1 fixedEdge).1 - z₇.1‖
          ‖(child.1 fixedEdge).2 - z₇.2‖ ∨
        epsilon ^ upsilon ≤ |child.2 atom - s|)) :
    theta ∈ contactEvent kind sign slot epsilon upsilon T Rcap anchor z₇ := by
  rw [bondIsSlot, slots slot, fixedIsAnchor, time] at contact
  rw [time] at clockCap
  have partnerCap : ‖theta.2.2‖ ≤ Rcap := by
    have cap := caps (chartSlotEdge P side .partner)
    rw [slots .partner] at cap
    have same : (bondPhase kind sign .partner epsilon anchor theta).2 = theta.2.2 := by
      cases sign <;> rfl
    rwa [same] at cap
  have bondCap : ‖(bondPhase kind sign slot epsilon anchor theta).2‖ ≤ Rcap := by
    have cap := caps (chartSlotEdge P side slot)
    rwa [slots slot] at cap
  exact ⟨sevenCap, clockCap, partnerCap, bondCap, contact⟩

end ChartSlots

/-! ## The event chart integral: tube plus near window -/

section TubeNear

/-- **Tube plus near window.**  If every chart point of `P` in the clock
window is in the tube estimate's contact event or has its clock in the near
window `(c - r, c + r)`, the event chart integral is at most the uniform
tube bound plus the near-window mass. -/
theorem chartEventIntegral_le_tube_near {d : ℕ} (hd : 2 ≤ d) (kind : AtomKind)
    (sign : ChartSign) (slot : BondSlot) (legal : slot.Legal kind) {T : ℝ} (hT : 0 ≤ T)
    (Cstar : ℝ) {epsilon : ℝ} (he : 0 < epsilon) (hsmall : epsilon ≤ tubeThreshold d T)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3) (z₁ z₇ : PhasePoint d)
    (P : Set (AngularVariables d)) (gamma a b c r : ℝ) (hgamma : 0 ≤ gamma)
    (cover : ∀ theta : AngularVariables d, theta.1 ∈ Set.Ioo a b → theta ∈ P →
      theta ∈ contactEvent kind sign slot epsilon upsilon T (|Real.log epsilon| ^ Cstar) z₁ z₇ ∨
        theta.1 ∈ Set.Ioo (c - r) (c + r)) :
    chartEventIntegral P gamma a b ≤
      ENNReal.ofReal (epsilon ^ upsilon *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)) +
        ENNReal.ofReal (2 * r) * collisionLocalizationMass gamma d := by
  let E := contactEvent kind sign slot epsilon upsilon T (|Real.log epsilon| ^ Cstar) z₁ z₇
  let g : AngularVariables d → ℝ≥0∞ := fun theta =>
    ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2))
  let f₁ : AngularVariables d → ℝ≥0∞ := fun theta =>
    (Set.Ioo a b).indicator (1 : ℝ → ℝ≥0∞) theta.1 *
      E.indicator (1 : AngularVariables d → ℝ≥0∞) theta * g theta
  let f₂ : AngularVariables d → ℝ≥0∞ := fun theta =>
    (Set.Ioo (c - r) (c + r)).indicator (1 : ℝ → ℝ≥0∞) theta.1 *
      (Set.univ : Set (AngularVariables d)).indicator (1 : AngularVariables d → ℝ≥0∞) theta *
      g theta
  have measurable₁ : Measurable f₁ := measurable_chartEventIntegrand E
    (measurableSet_contactEvent kind sign slot epsilon upsilon T _ z₁ z₇) gamma a b
  have pointwise (theta : AngularVariables d) :
      (Set.Ioo a b).indicator (1 : ℝ → ℝ≥0∞) theta.1 *
        P.indicator (1 : AngularVariables d → ℝ≥0∞) theta * g theta ≤ f₁ theta + f₂ theta := by
    by_cases window : theta.1 ∈ Set.Ioo a b
    · by_cases member : theta ∈ P
      · rw [Set.indicator_of_mem window, Set.indicator_of_mem member]
        rcases cover theta window member with inE | near
        · have inE' : theta ∈ E := inE
          have value : f₁ theta = 1 * 1 * g theta := by
            change (Set.Ioo a b).indicator (1 : ℝ → ℝ≥0∞) theta.1 *
              E.indicator (1 : AngularVariables d → ℝ≥0∞) theta * g theta = 1 * 1 * g theta
            rw [Set.indicator_of_mem window, Set.indicator_of_mem inE', Pi.one_apply,
              Pi.one_apply]
          rw [Pi.one_apply, Pi.one_apply, ← value]
          exact le_self_add
        · have value : f₂ theta = 1 * 1 * g theta := by
            change (Set.Ioo (c - r) (c + r)).indicator (1 : ℝ → ℝ≥0∞) theta.1 *
              (Set.univ : Set (AngularVariables d)).indicator
                (1 : AngularVariables d → ℝ≥0∞) theta * g theta = 1 * 1 * g theta
            rw [Set.indicator_of_mem near, Set.indicator_of_mem (Set.mem_univ theta),
              Pi.one_apply, Pi.one_apply]
          rw [Pi.one_apply, Pi.one_apply, ← value]
          exact le_add_self
      · rw [Set.indicator_of_notMem member, mul_zero, zero_mul]
        exact _root_.zero_le
    · rw [Set.indicator_of_notMem window, zero_mul, zero_mul]
      exact _root_.zero_le
  have tube : (∫⁻ theta, f₁ theta ∂angularMeasure d) ≤
      ENNReal.ofReal (epsilon ^ upsilon *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)) :=
    lintegral_window_contactEvent_gaussian_le_log hd kind sign slot legal hT Cstar he hsmall
      upsilon hupsilon z₁ z₇ a b gamma hgamma
  have near : (∫⁻ theta, f₂ theta ∂angularMeasure d) ≤
      ENNReal.ofReal (2 * r) * collisionLocalizationMass gamma d := by
    have window := chartEventIntegral_le_window (d := d) Set.univ gamma (c - r) (c + r)
    have volumeWindow : volume (Set.Ioo (c - r) (c + r)) = ENNReal.ofReal (2 * r) := by
      rw [Real.volume_Ioo]
      congr 1
      ring
    rw [volumeWindow] at window
    exact window
  calc
    chartEventIntegral P gamma a b ≤ ∫⁻ theta, f₁ theta + f₂ theta ∂angularMeasure d :=
      lintegral_mono pointwise
    _ = (∫⁻ theta, f₁ theta ∂angularMeasure d) + ∫⁻ theta, f₂ theta ∂angularMeasure d :=
      lintegral_add_left measurable₁ _
    _ ≤ _ := add_le_add tube near

/-- The tube-plus-near cost is finite. -/
theorem tubeNearCost_ne_top {d : ℕ} {gamma : ℝ} (gammaPositive : 0 < gamma)
    (epsilon upsilon Cstar r : ℝ) :
    ENNReal.ofReal (epsilon ^ upsilon *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)) +
      ENNReal.ofReal (2 * r) * collisionLocalizationMass gamma d ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (collisionLocalizationMass_ne_top gammaPositive)⟩

end TubeNear

/-! ## The C `{3}` charts against the tube chart -/

section CCharts

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "Free" => generalCutOutputData data wf S true
local notation "Fixed" => generalCutOutputData data wf S false

/-- The atom of the C chart of each geometry. -/
def cChartAtom (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site) : (Fixed).incidence.Atom :=
  match geometry with
  | Sum.inl _ => (ActualTopCFixedState.nativeSchedule data wf site).atomAt
      ⟨0, by rw [fixed_one data wf site shape]; decide⟩
  | Sum.inr _ => (ActualNormalCNativeSource.nativeSchedule data wf site).atomAt
      (Fin.cast (fixed_one data wf site shape).symm (0 : Fin 1))

/-- The presentation of the C chart of each geometry. -/
def cChartPresentation (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site) :
    (Fixed).incidence.Definition73AtomBranchPresentation (cChartAtom data wf site shape geometry) :=
  nativePresentations data wf site full kind shape (canonicalFamily wf)
    (cChartAtom data wf site shape geometry)

/-- The fixed side of the C chart: top for top-first, bottom for bottom-last. -/
def cChartSide (geometry : ActualMixedNormalAngularPrefix.CGeometry data site) : Side :=
  match geometry with
  | Sum.inl _ => .top
  | Sum.inr _ => .bottom

/-- The tube chart sign of the C chart: `.plus` top-first, `.minus` bottom-last. -/
def cChartSign (geometry : ActualMixedNormalAngularPrefix.CGeometry data site) : ChartSign :=
  match geometry with
  | Sum.inl _ => .plus
  | Sum.inr _ => .minus

/-- The anchor `z₁` of the C chart: the copied fixed end of the atom. -/
def cChartAnchor (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site) {d : ℕ}
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence) : PhasePoint d :=
  match geometry with
  | Sum.inl first => copiedTop data wf site full free
      (topChartFirst data wf site full kind shape first.1 first.2)
  | Sum.inr last => copiedBottom data wf site full free
      (bottomChartFirst data wf site full kind shape last.1 last.2)

private theorem c_cover_bottom (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = data.incidence.atomCount)
    {d : ℕ} (epsilon upsilon T Rcap c r : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence) (slot : BondSlot)
    (bondEdge fixedEdge : (Fixed).incidence.Edge) (atom : (Fixed).incidence.Atom)
    (sevenEdge : (Free).incidence.Edge)
    (bondIsSlot : bondEdge = chartSlotEdge (nativePresentations data wf site full kind shape
      (canonicalFamily wf) ((ActualNormalCNativeSource.nativeSchedule data wf site).atomAt
        (Fin.cast (fixed_one data wf site shape).symm (0 : Fin 1)))) .bottom slot)
    (fixedMem : fixedEdge ∈ (Fixed).incidence.fixedEndEdges)
    (theta : AngularVariables d)
    (member : theta ∈ canonicalChartPreimage data wf site full kind shape
      (Sum.inr ⟨schedule, last⟩) epsilon free
      (farEvent data wf site bondEdge fixedEdge atom sevenEdge epsilon upsilon T Rcap ∪
        nearEvent site c r)) :
    theta ∈ contactEvent .C .minus slot epsilon upsilon T Rcap
        (copiedBottom data wf site full free
          (bottomChartFirst data wf site full kind shape schedule last)) (free.1 sevenEdge) ∨
      theta.1 ∈ Set.Ioo (c - r) (c + r) := by
  let atomB := (ActualNormalCNativeSource.nativeSchedule data wf site).atomAt
    (Fin.cast (fixed_one data wf site shape).symm (0 : Fin 1))
  let p := nativePresentations data wf site full kind shape (canonicalFamily wf) atomB
  let anchor := copiedBottom data wf site full free
    (bottomChartFirst data wf site full kind shape schedule last)
  let child := bottomChartChild data wf site full kind shape schedule last epsilon free theta
  have coordinates := bottomChartChild_coordinates data wf site full kind shape schedule last
    epsilon free theta
  have incoming : p.incomingPhasePair child.1 =
      (anchor, chartPartner .minus epsilon anchor theta) := coordinates.1
  have time : child.2 atomB = theta.1 := coordinates.2
  have outgoingKind : p.outgoingPhasePair child.1 =
      definition73SerialOutput ((Fixed).incidence.atomKind atomB) epsilon
        (theta.1, (anchor, chartPartner .minus epsilon anchor theta)) :=
    p.updateAllEdgePhaseTimeState_outgoingPhasePair
      (generalCutOutputData_wellFormed data wf S false).linePathWellFormed _ _
  have outgoing : p.outgoingPhasePair child.1 = definition73SerialOutput .C epsilon
      (theta.1, (anchor, chartPartner .minus epsilon anchor theta)) := by
    rw [outgoingKind, fixed_kind data wf site kind atomB]
  have anchorRead : child.1 (p.bottomEdgeAtSlot 0) = anchor := by
    rw [incoming_slots] at incoming
    exact congrArg Prod.fst incoming
  have isFirst (edge : (Fixed).incidence.Edge) (fixedEdgeMem : edge ∈ (Fixed).incidence.fixedEndEdges) :
      edge = p.bottomEdgeAtSlot 0 :=
    (fixedShape data wf site full kind shape schedule last (canonicalFamily wf) atomB edge).mp
      fixedEdgeMem
  have copied : ∀ f : Definition73FixedEdge (Fixed).incidence,
      child.1 f.val = copiedBoundary data wf S full d free f := by
    intro f
    have same : f = ⟨p.bottomEdgeAtSlot 0, (fixedShape data wf site full kind shape schedule last
        (canonicalFamily wf) atomB _).mpr rfl⟩ := Subtype.ext (isFirst f.val f.property)
    rw [same]
    exact anchorRead
  have fixedRead : ActualNormalCFixedReadback.actualFixedReader data wf site
      (recoverOriginalCutPair data wf S d (free, child)) = child := by
    have read := ThirtyThreeB.leafReader_recover data wf S full (free, child) copied
    simpa only [ThirtyThreeB.leafReader, ActualNormalCFixedReadback.actualFixedReader] using read
  have freeRead : ActualNativeKeptFreeReadback.freeReader data wf S d
      (recoverOriginalCutPair data wf S d (free, child)) = free :=
    ActualNativeKeptFreeReadback.freeReader_recover_of_full data wf S d full (free, child)
  have timeRead : (recoverOriginalCutPair data wf S d (free, child)).2 site = theta.1 := by
    have same := GeneralCutRecoveredOutputCoordinates.recoverOriginalCutPair_fixed_time data wf S
      (free, child) atomB
    rw [ActualNormalCFixedReadback.fixedAtom_original data wf site atomB] at same
    exact same.trans time
  have sameAtom : atom = atomB := fixed_onlyAtom data wf site shape atomB atom
  change recoverOriginalCutPair data wf S d (free, child) ∈
    farEvent data wf site bondEdge fixedEdge atom sevenEdge epsilon upsilon T Rcap ∪
      nearEvent site c r at member
  rcases member with far | near
  · left
    change (ActualNormalCFixedReadback.actualFixedReader data wf site
        (recoverOriginalCutPair data wf S d (free, child)),
      ActualNativeKeptFreeReadback.freeReader data wf S d
        (recoverOriginalCutPair data wf S d (free, child))) ∈
      farPairs bondEdge fixedEdge atom sevenEdge epsilon upsilon T Rcap at far
    rw [fixedRead, freeRead] at far
    obtain ⟨caps, sevenCap, clockCap, contact⟩ := far
    rw [sameAtom] at clockCap contact
    have fixedIsAnchor : child.1 fixedEdge = anchor := by
      rw [isFirst fixedEdge fixedMem]
      exact anchorRead
    exact mem_contactEvent_of_far p child .bottom .C .minus slot epsilon upsilon T Rcap anchor
      (free.1 sevenEdge) theta
      (chart_slots p child .bottom .C .minus epsilon anchor theta incoming outgoing) time
      bondEdge fixedEdge bondIsSlot fixedIsAnchor caps sevenCap clockCap contact
  · right
    change (recoverOriginalCutPair data wf S d (free, child)).2 site ∈ Set.Ioo (c - r) (c + r)
      at near
    rwa [timeRead] at near

private theorem c_cover_top (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    {d : ℕ} (epsilon upsilon T Rcap c r : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence) (slot : BondSlot)
    (bondEdge fixedEdge : (Fixed).incidence.Edge) (atom : (Fixed).incidence.Atom)
    (sevenEdge : (Free).incidence.Edge)
    (bondIsSlot : bondEdge = chartSlotEdge (nativePresentations data wf site full kind shape
      (canonicalFamily wf) ((ActualTopCFixedState.nativeSchedule data wf site).atomAt
        ⟨0, by rw [fixed_one data wf site shape]; decide⟩)) .top slot)
    (fixedMem : fixedEdge ∈ (Fixed).incidence.fixedEndEdges)
    (theta : AngularVariables d)
    (member : theta ∈ canonicalChartPreimage data wf site full kind shape
      (Sum.inl ⟨schedule, first⟩) epsilon free
      (farEvent data wf site bondEdge fixedEdge atom sevenEdge epsilon upsilon T Rcap ∪
        nearEvent site c r)) :
    theta ∈ contactEvent .C .plus slot epsilon upsilon T Rcap
        (copiedTop data wf site full free
          (topChartFirst data wf site full kind shape schedule first)) (free.1 sevenEdge) ∨
      theta.1 ∈ Set.Ioo (c - r) (c + r) := by
  let atomT := (ActualTopCFixedState.nativeSchedule data wf site).atomAt
    ⟨0, by rw [fixed_one data wf site shape]; decide⟩
  let p := nativePresentations data wf site full kind shape (canonicalFamily wf) atomT
  let anchor := copiedTop data wf site full free
    (topChartFirst data wf site full kind shape schedule first)
  let child := topChartChild data wf site full kind shape schedule first epsilon free theta
  have coordinates := topChartChild_coordinates data wf site full kind shape schedule first
    epsilon free theta
  have incoming : p.incomingPhasePair child.1 = definition73SerialOutput .C epsilon
      (theta.1, (anchor, chartPartner .plus epsilon anchor theta)) := coordinates.1
  have outgoing : p.outgoingPhasePair child.1 =
      (anchor, chartPartner .plus epsilon anchor theta) := coordinates.2.1
  have time : child.2 atomT = theta.1 := coordinates.2.2
  have anchorRead : child.1 (p.topEdgeAtSlot 0) = anchor := by
    rw [outgoing_slots] at outgoing
    exact congrArg Prod.fst outgoing
  have isFirst (edge : (Fixed).incidence.Edge) (fixedEdgeMem : edge ∈ (Fixed).incidence.fixedEndEdges) :
      edge = p.topEdgeAtSlot 0 :=
    (ActualTopCNativeGeometry.fixedShape data wf site full kind shape schedule first
      (canonicalFamily wf) atomT edge).mp fixedEdgeMem
  have copied : ∀ f : Definition73FixedEdge (Fixed).incidence,
      child.1 f.val = copiedBoundary data wf S full d free f := by
    intro f
    have same : f = ⟨p.topEdgeAtSlot 0, (ActualTopCNativeGeometry.fixedShape data wf site full
        kind shape schedule first (canonicalFamily wf) atomT _).mpr rfl⟩ :=
      Subtype.ext (isFirst f.val f.property)
    rw [same]
    exact anchorRead
  have fixedRead : ActualNormalCFixedReadback.actualFixedReader data wf site
      (recoverOriginalCutPair data wf S d (free, child)) = child := by
    have read := ThirtyThreeB.leafReader_recover data wf S full (free, child) copied
    simpa only [ThirtyThreeB.leafReader, ActualNormalCFixedReadback.actualFixedReader] using read
  have freeRead : ActualNativeKeptFreeReadback.freeReader data wf S d
      (recoverOriginalCutPair data wf S d (free, child)) = free :=
    ActualNativeKeptFreeReadback.freeReader_recover_of_full data wf S d full (free, child)
  have timeRead : (recoverOriginalCutPair data wf S d (free, child)).2 site = theta.1 := by
    have same := GeneralCutRecoveredOutputCoordinates.recoverOriginalCutPair_fixed_time data wf S
      (free, child) atomT
    rw [ActualNormalCFixedReadback.fixedAtom_original data wf site atomT] at same
    exact same.trans time
  have sameAtom : atom = atomT := fixed_onlyAtom data wf site shape atomT atom
  change recoverOriginalCutPair data wf S d (free, child) ∈
    farEvent data wf site bondEdge fixedEdge atom sevenEdge epsilon upsilon T Rcap ∪
      nearEvent site c r at member
  rcases member with far | near
  · left
    change (ActualNormalCFixedReadback.actualFixedReader data wf site
        (recoverOriginalCutPair data wf S d (free, child)),
      ActualNativeKeptFreeReadback.freeReader data wf S d
        (recoverOriginalCutPair data wf S d (free, child))) ∈
      farPairs bondEdge fixedEdge atom sevenEdge epsilon upsilon T Rcap at far
    rw [fixedRead, freeRead] at far
    obtain ⟨caps, sevenCap, clockCap, contact⟩ := far
    rw [sameAtom] at clockCap contact
    have fixedIsAnchor : child.1 fixedEdge = anchor := by
      rw [isFirst fixedEdge fixedMem]
      exact anchorRead
    exact mem_contactEvent_of_far p child .top .C .plus slot epsilon upsilon T Rcap anchor
      (free.1 sevenEdge) theta
      (chart_slots p child .top .C .plus epsilon anchor theta outgoing incoming) time
      bondEdge fixedEdge bondIsSlot fixedIsAnchor caps sevenCap clockCap contact
  · right
    change (recoverOriginalCutPair data wf S d (free, child)).2 site ∈ Set.Ioo (c - r) (c + r)
      at near
    rwa [timeRead] at near

/-- **The C `{3}` event mass is at most tube plus near window.**  For the node
event `farEvent ∪ nearEvent`, with the bond at the chart slot `slot`. -/
theorem canonicalEventMass_le_tube_near (full : data.IsFull)
    (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site) {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (gamma : ℝ) (gammaNonneg : 0 ≤ gamma) (a b : ℝ)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3) {T : ℝ} (hT : 0 ≤ T) (Cstar : ℝ)
    (hsmall : epsilon ≤ tubeThreshold d T) (c r : ℝ) (slot : BondSlot)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (bondEdge fixedEdge : (Fixed).incidence.Edge) (atom : (Fixed).incidence.Atom)
    (sevenEdge : (Free).incidence.Edge)
    (bondIsSlot : bondEdge = chartSlotEdge (cChartPresentation data wf site full kind shape geometry)
      (cChartSide data site geometry) slot)
    (fixedMem : fixedEdge ∈ (Fixed).incidence.fixedEndEdges) :
    canonicalEventMass data wf site full kind shape geometry epsilon free
        (farEvent data wf site bondEdge fixedEdge atom sevenEdge epsilon upsilon T
          (|Real.log epsilon| ^ Cstar) ∪ nearEvent site c r) gamma a b ≤
      ENNReal.ofReal (epsilon ^ upsilon *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)) +
        ENNReal.ofReal (2 * r) * collisionLocalizationMass gamma d := by
  cases geometry with
  | inl first =>
      exact chartEventIntegral_le_tube_near hd .C .plus slot (Or.inl rfl) hT Cstar positive
        hsmall upsilon hupsilon _ (free.1 sevenEdge) _ gamma a b c r gammaNonneg
        (fun theta _ member => c_cover_top data wf site full kind shape first.1 first.2 epsilon
          upsilon T _ c r free slot bondEdge fixedEdge atom sevenEdge bondIsSlot fixedMem theta
          member)
  | inr last =>
      exact chartEventIntegral_le_tube_near hd .C .minus slot (Or.inl rfl) hT Cstar positive
        hsmall upsilon hupsilon _ (free.1 sevenEdge) _ gamma a b c r gammaNonneg
        (fun theta _ member => c_cover_bottom data wf site full kind shape last.1 last.2 epsilon
          upsilon T _ c r free slot bondEdge fixedEdge atom sevenEdge bondIsSlot fixedMem theta
          member)

end CCharts

/-! ## The `{33A}` node cost at the C `{3}` step -/

section CNode

variable {target : MoleculeData} {dimension : ℕ}

/-- **The `{33A}` node transfer cost at a C `{3}` atom.**  The node support
`farEvent ∪ nearEvent` gives HUB's per-node format with the cost
`(ofReal (ε^υ |log ε|^K) + ofReal (2 r) · collisionLocalizationMass γ d) · C`,
`K = (d+1) max 0 Cstar + 3`: the tube estimate on the far part and the near
window on the near part. -/
theorem thirtyThreeA_normal_c_node_cost
    (R : FreeRemainder target) (site : R.data.incidence.Atom)
    (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry R.data site)
    (next : CoSpineOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .kept (Finset.univ.erase site) (.normalC site kind shape geometry) next.1 next.2⟩)
    (hd : 2 ≤ dimension) (epsilon gamma a b : ℝ)
    (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (C : ℝ≥0∞) (finiteC : C ≠ ⊤)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G) (measurableCurrent : current.JointMeasurable)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (previous : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ R.data.incidence.bottomEndEdges,
        ‖(parent.1 edge).2‖ ^ 2))) / ENNReal.ofReal (nativeUnpaidSpeed
          (.kept (Finset.univ.erase site) (.normalC site kind shape geometry) next.1 next.2)
            dimension parent))
    (clock : ∀ scalar parent,
      current.lift (fun _ original => G original) scalar parent ≠ 0 →
        parent.2 site ∈ Set.Ioo a b)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3) {T : ℝ} (hT : 0 ≤ T) (Cstar : ℝ)
    (hsmall : epsilon ≤ tubeThreshold dimension T) (c r : ℝ) (slot : BondSlot)
    (bondEdge fixedEdge : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
      false).incidence.Edge)
    (atom : (generalCutOutputData R.data R.wf (Finset.univ.erase site) false).incidence.Atom)
    (sevenEdge : (generalCutOutputData R.data R.wf (Finset.univ.erase site) true).incidence.Edge)
    (bondIsSlot : bondEdge = chartSlotEdge
      (cChartPresentation R.data R.wf site R.full kind shape geometry)
      (cChartSide R.data site geometry) slot)
    (fixedMem : fixedEdge ∈ (generalCutOutputData R.data R.wf (Finset.univ.erase site)
      false).incidence.fixedEndEdges)
    (event : ∀ scalar parent,
      current.lift (fun _ original => G original) scalar parent ≠ 0 →
        parent ∈ farEvent R.data R.wf site bondEdge fixedEdge atom sevenEdge epsilon upsilon T
          (|Real.log epsilon| ^ Cstar) ∪ nearEvent site c r)
    (scalar : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension
      (R.peel (Finset.univ.erase site)).data.incidence) :
    let cost := ENNReal.ofReal (epsilon ^ upsilon *
        |Real.log epsilon| ^ (((dimension : ℝ) + 1) * max 0 Cstar + 3)) +
      ENNReal.ofReal (2 * r) * collisionLocalizationMass gamma dimension
    let value := (current.afterKept R (Finset.univ.erase site)
      (.normalC site kind shape geometry) next epsilon).lift
        (fun _ original => G original) scalar free
    value ≤ ((cost * C) * ENNReal.ofReal (Real.exp (-gamma *
      ∑ edge ∈ (R.peel (Finset.univ.erase site)).data.incidence.bottomEndEdges,
        ‖(free.1 edge).2‖ ^ 2))) /
      ENNReal.ofReal (nativeUnpaidSpeed next.2 dimension free) ∧ cost * C ≠ ⊤ ∧ value ≠ ⊤ := by
  intro cost value
  have measurableE : MeasurableSet (farEvent (d := dimension) R.data R.wf site bondEdge fixedEdge
      atom sevenEdge epsilon upsilon T (|Real.log epsilon| ^ Cstar) ∪ nearEvent site c r) :=
    (measurableSet_farEvent R.data R.wf site bondEdge fixedEdge atom sevenEdge epsilon upsilon T
      _).union (measurableSet_nearEvent site c r)
  have estimate := normal_c_kept_gaussian_inventory_event_step R site kind shape geometry next
    current (by omega) epsilon gamma a b positive gammaPositive C finiteC G measurableG
    measurableCurrent supported previous clock _ measurableE event scalar free
  have massBound := canonicalEventMass_le_tube_near R.data R.wf site R.full kind shape geometry
    hd positive gamma gammaPositive.le a b upsilon hupsilon hT Cstar hsmall c r slot free
    bondEdge fixedEdge atom sevenEdge bondIsSlot fixedMem
  refine ⟨estimate.1.trans ?_, ENNReal.mul_ne_top (tubeNearCost_ne_top gammaPositive _ _ _ _)
    finiteC, estimate.2⟩
  exact ENNReal.div_le_div_right (mul_le_mul' (mul_le_mul' massBound le_rfl) le_rfl) _

end CNode

/-! ## The O `{3}` charts against the tube chart -/

section OCharts

open Section92ActualThirtyThreeAFoldEventO
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface TerminalRawAppendReadback

/-- The bottom chart of a one-atom molecule reads the fixed end and the
`.minus` partner at the bottom, and the Definition 7.3 output at the top. -/
theorem bottomChart_coordinates {M : RawIncidence} {d : ℕ} (hpath : M.LinePathWellFormed)
    {atom : M.Atom} (P : M.Definition73AtomBranchPresentation atom)
    (fixed : FixedBottomPhase d M) (first : FixedBottomEdge M) (epsilon : ℝ)
    (theta : AngularVariables d) (firstSlot : first.1.1 = P.bottomEdgeAtSlot 0)
    (secondBottom : M.IsBottomEnd (P.bottomEdgeAtSlot 1))
    (secondFree : P.bottomEdgeAtSlot 1 ∉ M.fixedEndEdges) :
    P.incomingPhasePair (bottomChart P fixed first epsilon theta).1 =
        (fixed first, chartPartner .minus epsilon (fixed first) theta) ∧
      P.outgoingPhasePair (bottomChart P fixed first epsilon theta).1 =
        definition73SerialOutput (M.atomKind atom) epsilon
          (theta.1, (fixed first, chartPartner .minus epsilon (fixed first) theta)) ∧
      (bottomChart P fixed first epsilon theta).2 atom = theta.1 := by
  let child := bottomChart P fixed first epsilon theta
  let secondEdge : ComplementBottomEdge M := ⟨⟨P.bottomEdgeAtSlot 1, secondBottom⟩, secondFree⟩
  let partner := chartPartner .minus epsilon (fixed first) theta
  let bottom := (bottomSplit d M).symm (fixed, fun _ : ComplementBottomEdge M => partner)
  have firstRead : child.1 first.1.1 = fixed first := by
    change P.updateOutgoingAllEdgePhase _ _ first.1.1 = _
    rw [P.updateOutgoingAllEdgePhase_apply_bottomEnd hpath _ _ first.1.1 first.1.2]
    change (definition73BottomSeed bottom).1 first.1.1 = fixed first
    rw [definition73BottomSeed_bottom]
    exact congrArg (fun pair : FixedBottomPhase d M × ComplementBottomPhase d M => pair.1 first)
      ((bottomSplit d M).apply_symm_apply (fixed, fun _ : ComplementBottomEdge M => partner))
  have secondRead : child.1 (P.bottomEdgeAtSlot 1) = partner := by
    change P.updateOutgoingAllEdgePhase _ _ secondEdge.1.1 = _
    rw [P.updateOutgoingAllEdgePhase_apply_bottomEnd hpath _ _ secondEdge.1.1 secondEdge.1.2]
    change (definition73BottomSeed bottom).1 secondEdge.1.1 = partner
    rw [definition73BottomSeed_bottom]
    exact congrArg (fun pair : FixedBottomPhase d M × ComplementBottomPhase d M =>
      pair.2 secondEdge)
      ((bottomSplit d M).apply_symm_apply (fixed, fun _ : ComplementBottomEdge M => partner))
  refine ⟨?_, P.updateAllEdgePhaseTimeState_outgoingPhasePair hpath _ _,
    P.updateAllEdgePhaseTimeState_time_self _ _⟩
  rw [incoming_slots, ← firstSlot]
  exact Prod.ext firstRead secondRead

-- copy of the private `first_incoming_of_bottom` in ActualTopCFixedState
private theorem first_incoming_of_bottomEv
    {N : RawIncidence} {d : ℕ} (schedule : N.Definition73AtomLinearization)
    (path : N.LinePathWellFormed) (presentations : N.Definition73AtomBranchPresentationFamily)
    (positive : 0 < N.atomCount) (state : Definition73AllEdgeRealAssociatedVariables d N)
    (live : Definition73LinePhaseConfiguration d N)
    (bottom : definition73BottomEndPhaseRestriction state.1 = (backwardZeroHistory path live).1) :
    let index : Fin N.atomCount := ⟨0, positive⟩
    let owners := actualBottomOwnerPair schedule presentations index
    (presentations (schedule.atomAt index)).incomingPhasePair state.1 =
      (live owners.1, live owners.2) := by
  let index : Fin N.atomCount := ⟨0, positive⟩
  let chart := definition73AtomOutputHistoryMeasurableEquiv path presentations (d := d)
  have read := schedule.incomingPhasePair_historyEquiv_symm_eq_causalPrefix
    path presentations index (chart state)
  rw [chart.symm_apply_apply] at read
  have causal : schedule.definition73CausalHistoryPrefixProjection index (chart state) =
      definition73GrowingHistoryPhaseProjection 0 (backwardZeroHistory path live) := by
    apply Prod.ext
    · exact bottom
    · funext position
      exact Fin.elim0 position
  rw [causal, schedule.definition73CausalHistoryIncomingPhasePair_eq_growingLive,
    actualZeroLive_backwardZeroHistory] at read
  exact read

/-- The top chart of a one-atom O molecule reads the fixed end and the
`.minus` partner at the top, its clock, and the O output (7.4) at the bottom. -/
theorem topChartO_coordinates {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (one : M.atomCount = 1)
    (fixed : FixedTopPhase d M) (first : FixedTopEdge M) (epsilon : ℝ)
    (theta : AngularVariables d) :
    let index : Fin M.atomCount := ⟨0, by omega⟩
    let child := topChartO schedule hpath presentations one fixed first epsilon theta
    (presentations (schedule.atomAt index)).outgoingPhasePair child.1 =
        (fixed first, chartPartner .minus epsilon (fixed first) theta) ∧
      child.2 (schedule.atomAt index) = theta.1 ∧
      (presentations (schedule.atomAt index)).incomingPhasePair child.1 =
        definition73SerialOutput .O epsilon
          (theta.1, (fixed first, chartPartner .minus epsilon (fixed first) theta)) := by
  intro index child
  let owners := actualBottomOwnerPair schedule presentations index
  let second := chartPartner .minus epsilon (fixed first) theta
  let output := definition73SerialOutput .O epsilon (theta.1, (fixed first, second))
  let previous := Function.update (Function.update ((topSplit hpath).symm
    (fixed, fun _ : ComplementTopLine hpath => second)) owners.1 output.1) owners.2 output.2
  have decodeRead := terminalRawChart_append_output schedule hpath presentations index one.symm
    (backwardZeroHistory hpath previous) ((fixed first, second), theta.1)
  refine ⟨congrArg Prod.fst decodeRead, congrArg Prod.snd decodeRead, ?_⟩
  have chart := terminalRawChart_coordinates schedule hpath presentations index one.symm
    (definition73GrowingHistoryAppend 0 (backwardZeroHistory hpath previous,
      ((fixed first, second), theta.1)))
  have bottom : definition73BottomEndPhaseRestriction child.1 =
      (backwardZeroHistory hpath previous).1 := congrArg Prod.fst chart
  have inputs := first_incoming_of_bottomEv schedule hpath presentations index.isLt child
    previous bottom
  have distinct := actualBottomOwnerPair_distinct schedule hpath presentations index
  change (presentations (schedule.atomAt index)).incomingPhasePair child.1 =
    (previous owners.1, previous owners.2) at inputs
  dsimp only [previous] at inputs
  rw [Function.update_of_ne distinct, Function.update_self, Function.update_self] at inputs
  exact inputs

end OCharts

section ONode

open Section92ActualThirtyThreeAFoldEventO
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "wf" => deletion.sourceWellFormed
local notation "S" => (Finset.univ.erase deletion.site.atom)
local notation "A" => generalCutOutputData source wf S true
local notation "B" => generalCutOutputData source wf S false
local notation "bwf" => generalCutOutputData_wellFormed source wf S false

/-- **The O `{3}` event mass is at most tube plus near window.**  The bond
sits at a legal chart slot (never serial with the fixed end at an O atom). -/
theorem normalThreeEventMass_le_tube_near (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ) {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (gamma : ℝ) (gammaNonneg : 0 ≤ gamma) (a b : ℝ)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3) {T : ℝ} (hT : 0 ≤ T) (Cstar : ℝ)
    (hsmall : epsilon ≤ tubeThreshold d T) (c r : ℝ) (slot : BondSlot)
    (slotLegal : slot ≠ .serialFirst)
    (free : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    (bondEdge fixedEdge : (B).incidence.Edge) (atom : (B).incidence.Atom)
    (sevenEdge : (A).incidence.Edge)
    (bondIsSlot : bondEdge = chartSlotEdge (normalThreePresentations deletion full shape
      (normalThreeAtom deletion full shape)) (normalThreeSide deletion full shape) slot)
    (fixedMem : fixedEdge ∈ (B).incidence.fixedEndEdges) :
    normalThreeEventMass deletion full shape epsilon free
        (farEvent source wf deletion.site.atom bondEdge fixedEdge atom sevenEdge epsilon upsilon T
          (|Real.log epsilon| ^ Cstar) ∪ nearEvent deletion.site.atom c r) gamma a b ≤
      ENNReal.ofReal (epsilon ^ upsilon *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)) +
        ENNReal.ofReal (2 * r) * collisionLocalizationMass gamma d := by
  have facts := normalThree_facts deletion full shape
  let pB := normalThreePresentations deletion full shape
  let atomN := normalThreeAtom deletion full shape
  let P := pB atomN
  let copied := copiedBoundary source wf S full d free
  let z₁ := copied ⟨fixedEdge, fixedMem⟩
  apply chartEventIntegral_le_tube_near hd .O .minus slot (Or.inr slotLegal) hT Cstar positive
    hsmall upsilon hupsilon z₁ (free.1 sevenEdge) _ gamma a b c r gammaNonneg
  intro theta _ member
  let child := normalThreeChartChild deletion full shape epsilon free theta
  -- the chart coordinates, the copied fixed end and the clock, for either factory side
  have chartFacts : sidePair P (normalThreeSide deletion full shape) child.1 =
        (z₁, chartPartner .minus epsilon z₁ theta) ∧
      sidePair P (oppositeSide (normalThreeSide deletion full shape)) child.1 =
        definition73SerialOutput .O epsilon (theta.1, (z₁, chartPartner .minus epsilon z₁ theta)) ∧
      child.2 atomN = theta.1 ∧
      (∀ f : Definition73FixedEdge (B).incidence, child.1 f.val = copied f) ∧
      child.1 fixedEdge = z₁ := by
    cases hside : normalThreeSide deletion full shape with
    | bottom =>
        have isFirst (edge : (B).incidence.Edge) (member : edge ∈ (B).incidence.fixedEndEdges) :
            edge = P.bottomEdgeAtSlot 0 := (facts.2.2.2.2.2.1 hside edge).mp member
        have secondFree : P.bottomEdgeAtSlot 1 ∉ (B).incidence.fixedEndEdges := by
          intro member
          have slots : (1 : Fin 2) = 0 := P.bottomEdgeAtSlot_injective
            (bwf).linePathWellFormed (isFirst _ member)
          norm_num at slots
        have same : child = bottomChart P
            (fun edge : FixedBottomEdge (B).incidence => copied ⟨edge.1.val, edge.property⟩)
            (normalThreeBottomFirst deletion full shape hside) epsilon theta :=
          normalThreeChartChild_of_bottom deletion full shape epsilon free hside theta
        have coordinates := bottomChart_coordinates (bwf).linePathWellFormed P
          (fun edge : FixedBottomEdge (B).incidence => copied ⟨edge.1.val, edge.property⟩)
          (normalThreeBottomFirst deletion full shape hside) epsilon theta rfl
          ((facts.2.2.2.1 _).mpr (Or.inr rfl)) secondFree
        rw [← same] at coordinates
        have anchor : copied ⟨(normalThreeBottomFirst deletion full shape hside).1.1,
            (normalThreeBottomFirst deletion full shape hside).2⟩ = z₁ := by
          have edgeSame : (⟨(normalThreeBottomFirst deletion full shape hside).1.1,
              (normalThreeBottomFirst deletion full shape hside).2⟩ :
                Definition73FixedEdge (B).incidence) = ⟨fixedEdge, fixedMem⟩ :=
            Subtype.ext (isFirst fixedEdge fixedMem).symm
          rw [edgeSame]
        obtain ⟨incoming, outgoing, time⟩ := coordinates
        rw [anchor] at incoming outgoing
        rw [facts.2.2.1] at outgoing
        have anchorRead : child.1 (P.bottomEdgeAtSlot 0) = z₁ := by
          rw [incoming_slots] at incoming
          exact congrArg Prod.fst incoming
        refine ⟨incoming, outgoing, time, ?_, ?_⟩
        · intro f
          have fSame : f = ⟨P.bottomEdgeAtSlot 0, (facts.2.2.2.2.2.1 hside _).mpr rfl⟩ :=
            Subtype.ext (isFirst f.val f.property)
          have zSame : z₁ = copied ⟨P.bottomEdgeAtSlot 0,
              (facts.2.2.2.2.2.1 hside _).mpr rfl⟩ := by
            have edgeSame : (⟨fixedEdge, fixedMem⟩ : Definition73FixedEdge (B).incidence) =
                ⟨P.bottomEdgeAtSlot 0, (facts.2.2.2.2.2.1 hside _).mpr rfl⟩ :=
              Subtype.ext (isFirst fixedEdge fixedMem)
            exact congrArg copied edgeSame
          rw [fSame, ← zSame]
          exact anchorRead
        · rw [isFirst fixedEdge fixedMem]
          exact anchorRead
    | top =>
        have isFirst (edge : (B).incidence.Edge) (member : edge ∈ (B).incidence.fixedEndEdges) :
            edge = P.topEdgeAtSlot 0 := (facts.2.2.2.2.2.2 hside edge).mp member
        have same : child = topChartO (canonicalSchedule bwf) (bwf).linePathWellFormed pB facts.1
            (fun edge : FixedTopEdge (B).incidence => copied ⟨edge.1.val, edge.property⟩)
            (normalThreeTopFirst deletion full shape hside) epsilon theta :=
          normalThreeChartChild_of_top deletion full shape epsilon free hside theta
        have coordinates := topChartO_coordinates (canonicalSchedule bwf) (bwf).linePathWellFormed
          pB facts.1 (fun edge : FixedTopEdge (B).incidence => copied ⟨edge.1.val, edge.property⟩)
          (normalThreeTopFirst deletion full shape hside) epsilon theta
        have atomSame : (canonicalSchedule bwf).atomAt
            (⟨0, by rw [facts.1]; decide⟩ : Fin (B).incidence.atomCount) = atomN := facts.2.1 _
        dsimp only at coordinates
        rw [← same, atomSame] at coordinates
        have anchor : copied ⟨(normalThreeTopFirst deletion full shape hside).1.1,
            (normalThreeTopFirst deletion full shape hside).2⟩ = z₁ := by
          have edgeSame : (⟨(normalThreeTopFirst deletion full shape hside).1.1,
              (normalThreeTopFirst deletion full shape hside).2⟩ :
                Definition73FixedEdge (B).incidence) = ⟨fixedEdge, fixedMem⟩ :=
            Subtype.ext (isFirst fixedEdge fixedMem).symm
          rw [edgeSame]
        obtain ⟨outgoing, time, incoming⟩ := coordinates
        rw [anchor] at incoming outgoing
        have anchorRead : child.1 (P.topEdgeAtSlot 0) = z₁ := by
          rw [outgoing_slots] at outgoing
          exact congrArg Prod.fst outgoing
        refine ⟨outgoing, incoming, time, ?_, ?_⟩
        · intro f
          have fSame : f = ⟨P.topEdgeAtSlot 0, (facts.2.2.2.2.2.2 hside _).mpr rfl⟩ :=
            Subtype.ext (isFirst f.val f.property)
          have zSame : z₁ = copied ⟨P.topEdgeAtSlot 0,
              (facts.2.2.2.2.2.2 hside _).mpr rfl⟩ := by
            have edgeSame : (⟨fixedEdge, fixedMem⟩ : Definition73FixedEdge (B).incidence) =
                ⟨P.topEdgeAtSlot 0, (facts.2.2.2.2.2.2 hside _).mpr rfl⟩ :=
              Subtype.ext (isFirst fixedEdge fixedMem)
            exact congrArg copied edgeSame
          rw [fSame, ← zSame]
          exact anchorRead
        · rw [isFirst fixedEdge fixedMem]
          exact anchorRead
  obtain ⟨fixedPair, otherPair, time, copiedChild, fixedIsAnchor⟩ := chartFacts
  have fixedRead : ActualNormalCFixedReadback.actualFixedReader source wf deletion.site.atom
      (recoverOriginalCutPair source wf S d (free, child)) = child := by
    have read := ThirtyThreeB.leafReader_recover source wf S full (free, child) copiedChild
    simpa only [ThirtyThreeB.leafReader, ActualNormalCFixedReadback.actualFixedReader] using read
  have freeRead : ActualNativeKeptFreeReadback.freeReader source wf S d
      (recoverOriginalCutPair source wf S d (free, child)) = free :=
    ActualNativeKeptFreeReadback.freeReader_recover_of_full source wf S d full (free, child)
  have timeRead : (recoverOriginalCutPair source wf S d (free, child)).2 deletion.site.atom =
      theta.1 := by
    have same := GeneralCutRecoveredOutputCoordinates.recoverOriginalCutPair_fixed_time source wf S
      (free, child) atomN
    rw [ActualNormalCFixedReadback.fixedAtom_original source wf deletion.site.atom atomN] at same
    exact same.trans time
  have sameAtom : atom = atomN := facts.2.1 atom
  change recoverOriginalCutPair source wf S d (free, child) ∈
    farEvent source wf deletion.site.atom bondEdge fixedEdge atom sevenEdge epsilon upsilon T
      (|Real.log epsilon| ^ Cstar) ∪ nearEvent deletion.site.atom c r at member
  rcases member with far | near
  · left
    change (ActualNormalCFixedReadback.actualFixedReader source wf deletion.site.atom
        (recoverOriginalCutPair source wf S d (free, child)),
      ActualNativeKeptFreeReadback.freeReader source wf S d
        (recoverOriginalCutPair source wf S d (free, child))) ∈
      farPairs bondEdge fixedEdge atom sevenEdge epsilon upsilon T
        (|Real.log epsilon| ^ Cstar) at far
    rw [fixedRead, freeRead] at far
    obtain ⟨caps, sevenCap, clockCap, contact⟩ := far
    rw [sameAtom] at clockCap contact
    exact mem_contactEvent_of_far P child (normalThreeSide deletion full shape) .O .minus slot
      epsilon upsilon T _ z₁ (free.1 sevenEdge) theta
      (chart_slots P child (normalThreeSide deletion full shape) .O .minus epsilon z₁ theta
        fixedPair otherPair) time bondEdge fixedEdge bondIsSlot fixedIsAnchor caps sevenCap
      clockCap contact
  · right
    change (recoverOriginalCutPair source wf S d (free, child)).2 deletion.site.atom ∈
      Set.Ioo (c - r) (c + r) at near
    rwa [timeRead] at near

end ONode

section ONodeFold

open Section92ActualThirtyThreeAFoldEventO

variable {target : MoleculeData} {dimension : ℕ}

/-- **The `{33A}` node transfer cost at an O `{3}` atom.** -/
theorem thirtyThreeA_normal_o_three_node_cost {child : MoleculeData}
    (R : FreeRemainder target) (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (next : CoSpineOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape) next.1 next.2⟩)
    (hd : 2 ≤ dimension) (epsilon gamma a b : ℝ)
    (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (C : ℝ≥0∞) (finiteC : C ≠ ⊤)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G) (measurableCurrent : current.JointMeasurable)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (previous : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ R.data.incidence.bottomEndEdges,
        ‖(parent.1 edge).2‖ ^ 2))) / ENNReal.ofReal (nativeUnpaidSpeed
          (.kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape) next.1 next.2)
            dimension parent))
    (clock : ∀ scalar parent,
      current.lift (fun _ original => G original) scalar parent ≠ 0 →
        parent.2 deletion.site.atom ∈ Set.Ioo a b)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3) {T : ℝ} (hT : 0 ≤ T) (Cstar : ℝ)
    (hsmall : epsilon ≤ tubeThreshold dimension T) (c r : ℝ) (slot : BondSlot)
    (slotLegal : slot ≠ .serialFirst)
    (bondEdge fixedEdge : (generalCutOutputData R.data R.wf
      (Finset.univ.erase deletion.site.atom) false).incidence.Edge)
    (atom : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.Atom)
    (sevenEdge : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      true).incidence.Edge)
    (bondIsSlot : bondEdge = chartSlotEdge (normalThreePresentations deletion R.full shape
      (normalThreeAtom deletion R.full shape)) (normalThreeSide deletion R.full shape) slot)
    (fixedMem : fixedEdge ∈ (generalCutOutputData R.data R.wf
      (Finset.univ.erase deletion.site.atom) false).incidence.fixedEndEdges)
    (event : ∀ scalar parent,
      current.lift (fun _ original => G original) scalar parent ≠ 0 →
        parent ∈ farEvent R.data R.wf deletion.site.atom bondEdge fixedEdge atom sevenEdge
          epsilon upsilon T (|Real.log epsilon| ^ Cstar) ∪ nearEvent deletion.site.atom c r)
    (scalar : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension
      (R.peel (Finset.univ.erase deletion.site.atom)).data.incidence) :
    let cost := ENNReal.ofReal (epsilon ^ upsilon *
        |Real.log epsilon| ^ (((dimension : ℝ) + 1) * max 0 Cstar + 3)) +
      ENNReal.ofReal (2 * r) * collisionLocalizationMass gamma dimension
    let value := (current.afterKept R (Finset.univ.erase deletion.site.atom)
      (.normalThree deletion shape) next epsilon).lift
        (fun _ original => G original) scalar free
    value ≤ ((cost * C) * ENNReal.ofReal (Real.exp (-gamma *
      ∑ edge ∈ (R.peel (Finset.univ.erase deletion.site.atom)).data.incidence.bottomEndEdges,
        ‖(free.1 edge).2‖ ^ 2))) /
      ENNReal.ofReal (nativeUnpaidSpeed next.2 dimension free) ∧ cost * C ≠ ⊤ ∧ value ≠ ⊤ := by
  intro cost value
  have measurableE : MeasurableSet (farEvent (d := dimension) R.data R.wf deletion.site.atom
      bondEdge fixedEdge atom sevenEdge epsilon upsilon T (|Real.log epsilon| ^ Cstar) ∪
        nearEvent deletion.site.atom c r) :=
    (measurableSet_farEvent R.data R.wf deletion.site.atom bondEdge fixedEdge atom sevenEdge
      epsilon upsilon T _).union (measurableSet_nearEvent deletion.site.atom c r)
  have estimate := normal_o_three_kept_gaussian_inventory_event_step R deletion shape next
    current (by omega) epsilon gamma a b positive gammaPositive C finiteC G measurableG
    measurableCurrent supported previous clock _ measurableE event scalar free
  have massBound := normalThreeEventMass_le_tube_near deletion R.full shape hd positive gamma
    gammaPositive.le a b upsilon hupsilon hT Cstar hsmall c r slot slotLegal free bondEdge fixedEdge
    atom sevenEdge bondIsSlot fixedMem
  refine ⟨estimate.1.trans ?_, ENNReal.mul_ne_top (tubeNearCost_ne_top gammaPositive _ _ _ _)
    finiteC, estimate.2⟩
  exact ENNReal.div_le_div_right (mul_le_mul' (mul_le_mul' massBound le_rfl) le_rfl) _

end ONodeFold

/-! ## The node event from the `{2}` node: contact, caps, clocks, (9.22) -/

section NodeEvent

variable {target : MoleculeData} {dimension : ℕ}

/-- The `{2}` contact in the parent form of (A), at two distinct copied fixed
ends, gives the line contact of their copy sources at the clock of the `{2}`
atom. -/
theorem lines_of_fixedLinesContact {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom} {full : data.IsFull} {d : ℕ} {epsilon t : ℝ}
    {orient : ℝ → PhasePoint d → PhasePoint d → Prop}
    {free : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence}
    (lines : FixedLinesContact data wf selection full epsilon t orient free)
    (f₀ f₁ : Definition73FixedEdge (generalCutOutputData data wf selection false).incidence)
    (distinct : f₀.val ≠ f₁.val) :
    LinesMeet epsilon t (free.1 (copySource data wf selection full f₀))
      (free.1 (copySource data wf selection full f₁)) :=
  (lines f₀ f₁ distinct).1

/-- (A) for the C `{2}` node, in the form `contactN` of `thirtyThreeA_node_event`. -/
theorem twoC_contactN (R : FreeRemainder target) (site : R.data.incidence.Atom)
    (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
      false).incidence.PieceIsTwo Finset.univ Finset.univ)
    (side : Side) {sideShape : _}
    (next : CoSpineOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .kept (Finset.univ.erase site) (.twoC site kind shape side sideShape) next.1 next.2⟩)
    (epsilon : ℝ) (positive : 0 < epsilon)
    (F : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (supported : ∀ scalar parent, current.lift F scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (f₀ f₁ : Definition73FixedEdge (generalCutOutputData R.data R.wf (Finset.univ.erase site)
      false).incidence) (distinct : f₀.val ≠ f₁.val) :
    ∀ scalar p, (current.afterKept R (Finset.univ.erase site)
        (.twoC site kind shape side sideShape) next epsilon).lift F scalar p ≠ 0 →
      ∃ parent, current.lift F scalar parent ≠ 0 ∧
        ActualNativeKeptFreeReadback.freeReader R.data R.wf (Finset.univ.erase site) dimension
          parent = p ∧
        LinesMeet epsilon (parent.2 site)
          (p.1 (copySource R.data R.wf (Finset.univ.erase site) R.full f₀))
          (p.1 (copySource R.data R.wf (Finset.univ.erase site) R.full f₁)) := by
  intro scalar p nonzero
  obtain ⟨parent, liftNonzero, read, lines⟩ := twoC_after_kept_contact_parent R site kind shape
    side next current epsilon positive F supported scalar p nonzero
  exact ⟨parent, liftNonzero, read, (lines f₀ f₁ distinct).1⟩

/-- (A) for the same-side O `{2}` node, in the form `contactN`. -/
theorem sameSideTwo_contactN {child : MoleculeData}
    (R : FreeRemainder target) (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsTwo Finset.univ Finset.univ)
    {sameSide : _}
    (next : CoSpineOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .kept (Finset.univ.erase deletion.site.atom) (.sameSideTwo deletion shape sameSide)
          next.1 next.2⟩)
    (epsilon : ℝ)
    (F : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (supported : ∀ scalar parent, current.lift F scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (f₀ f₁ : Definition73FixedEdge (generalCutOutputData R.data R.wf
      (Finset.univ.erase deletion.site.atom) false).incidence) (distinct : f₀.val ≠ f₁.val) :
    ∀ scalar p, (current.afterKept R (Finset.univ.erase deletion.site.atom)
        (.sameSideTwo deletion shape sameSide) next epsilon).lift F scalar p ≠ 0 →
      ∃ parent, current.lift F scalar parent ≠ 0 ∧
        ActualNativeKeptFreeReadback.freeReader R.data R.wf
          (Finset.univ.erase deletion.site.atom) dimension parent = p ∧
        LinesMeet epsilon (parent.2 deletion.site.atom)
          (p.1 (copySource R.data R.wf (Finset.univ.erase deletion.site.atom) R.full f₀))
          (p.1 (copySource R.data R.wf (Finset.univ.erase deletion.site.atom) R.full f₁)) := by
  intro scalar p nonzero
  obtain ⟨parent, liftNonzero, read, lines⟩ := sameSideTwo_after_kept_contact_parent R deletion
    shape sameSide next current epsilon F supported scalar p nonzero
  exact ⟨parent, liftNonzero, read, (lines f₀ f₁ distinct).1⟩

/-- (A) for the top/bottom O `{2}` node, in the form `contactN`. -/
theorem mixedTwo_contactN {child : MoleculeData}
    (R : FreeRemainder target) (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsTwo Finset.univ Finset.univ)
    (upper lower : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.Port)
    {upperSide lowerSide upperFixed lowerFixed : _}
    (next : CoSpineOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .kept (Finset.univ.erase deletion.site.atom)
          (.mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed)
          next.1 next.2⟩)
    (epsilon : ℝ)
    (F : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (supported : ∀ scalar parent, current.lift F scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (f₀ f₁ : Definition73FixedEdge (generalCutOutputData R.data R.wf
      (Finset.univ.erase deletion.site.atom) false).incidence) (distinct : f₀.val ≠ f₁.val) :
    ∀ scalar p, (current.afterKept R (Finset.univ.erase deletion.site.atom)
        (.mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed)
        next epsilon).lift F scalar p ≠ 0 →
      ∃ parent, current.lift F scalar parent ≠ 0 ∧
        ActualNativeKeptFreeReadback.freeReader R.data R.wf
          (Finset.univ.erase deletion.site.atom) dimension parent = p ∧
        LinesMeet epsilon (parent.2 deletion.site.atom)
          (p.1 (copySource R.data R.wf (Finset.univ.erase deletion.site.atom) R.full f₀))
          (p.1 (copySource R.data R.wf (Finset.univ.erase deletion.site.atom) R.full f₁)) := by
  intro scalar p nonzero
  obtain ⟨parent, liftNonzero, read, lines⟩ := mixedTwo_after_kept_contact_parent R deletion
    shape upper lower upperSide lowerSide upperFixed lowerFixed next current epsilon F supported
    scalar p nonzero
  exact ⟨parent, liftNonzero, read, (lines f₀ f₁ distinct).1⟩

/-- **The `{33A}` node event, derived.**  Right after ANY kept node at the
`{2}` atom `n`, the lift is supported in `farEvent ∪ nearEvent` at the
`{3}` atom `m`: the caps and both clock bounds are read from the parent of
the node of `n`, the contact of the bond line `e₀` with the line `e₇` at the
clock of `n` is the `{2}` contact (A), and the alternative (9.22) (or the
near window of distinct layers) is the goodness restriction at that parent.
The labels identify the edges `e₀, e₇, e₁` of the node of `m` with its output
stars; they are equalities of edges. -/
theorem thirtyThreeA_node_event (R : FreeRemainder target) (n : R.data.incidence.Atom)
    (stepN : KeptStep R.data R.wf (Finset.univ.erase n))
    (next : CoSpineOn (R.peel (Finset.univ.erase n)).data (R.peel (Finset.univ.erase n)).wf)
    (epsilon : ℝ)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase n) next.1 (.leaf _ _), .kept (Finset.univ.erase n) stepN next.1 next.2⟩)
    (F : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (m : (R.peel (Finset.univ.erase n)).data.incidence.Atom)
    (e₀ e₁ e₇ : (R.peel (Finset.univ.erase n)).data.incidence.Edge)
    (upsilon T Rcap r : ℝ) (tau : PositiveLayerWidth)
    (supported : ∀ scalar parent, current.lift F scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (caps : ∀ scalar parent, current.lift F scalar parent ≠ 0 →
      ∀ edge, ‖(parent.1 edge).2‖ ≤ Rcap)
    (clockBound : ∀ scalar parent, current.lift F scalar parent ≠ 0 →
      ∀ atom, |parent.2 atom| ≤ T)
    (domain : ∀ scalar parent, current.lift F scalar parent ≠ 0 →
      parent.2 ∈ definition73RealAssociatedTimeDomain R.data.layers tau)
    (good : ∀ scalar parent, current.lift F scalar parent ≠ 0 →
      (epsilon ^ (1 - upsilon) ≤ max
          ‖((ActualNativeKeptFreeReadback.freeReader R.data R.wf (Finset.univ.erase n) dimension
              parent).1 e₁).1 -
            ((ActualNativeKeptFreeReadback.freeReader R.data R.wf (Finset.univ.erase n) dimension
              parent).1 e₇).1‖
          ‖((ActualNativeKeptFreeReadback.freeReader R.data R.wf (Finset.univ.erase n) dimension
              parent).1 e₁).2 -
            ((ActualNativeKeptFreeReadback.freeReader R.data R.wf (Finset.univ.erase n) dimension
              parent).1 e₇).2‖ ∨
        epsilon ^ upsilon ≤ |parent.2 (generalCutOutputAtomEquiv R.data R.wf
          (Finset.univ.erase n) true m).val - parent.2 n|) ∨
      (freeAtomLayer R n m ≠ (R.data.layers.atomLayer n).1 ∧
        |parent.2 (generalCutOutputAtomEquiv R.data R.wf (Finset.univ.erase n) true m).val -
          parent.2 n| < r))
    (contactN : ∀ scalar p,
      (current.afterKept R (Finset.univ.erase n) stepN next epsilon).lift F scalar p ≠ 0 →
        ∃ parent, current.lift F scalar parent ≠ 0 ∧
          ActualNativeKeptFreeReadback.freeReader R.data R.wf (Finset.univ.erase n) dimension
            parent = p ∧
          LinesMeet epsilon (parent.2 n) (p.1 e₀) (p.1 e₇))
    (bondStar : Definition73StarEdge (generalCutOutputData (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m) false).incidence)
    (bondLabel : (generalCutOutputOriginalStarSumEquiv (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m) (Sum.inr bondStar)).val = e₀)
    (sevenStar : Definition73StarEdge (generalCutOutputData (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m) true).incidence)
    (sevenLabel : (generalCutOutputOriginalStarSumEquiv (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m) (Sum.inl sevenStar)).val = e₇)
    (fixedEdge : Definition73FixedEdge (generalCutOutputData (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m) false).incidence)
    (anchorStar : Definition73StarEdge (generalCutOutputData (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m) true).incidence)
    (anchorCopy : anchorStar.val = copySource (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m) (R.peel (Finset.univ.erase n)).full
        fixedEdge)
    (anchorLabel : (generalCutOutputOriginalStarSumEquiv (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m) (Sum.inl anchorStar)).val = e₁)
    (atom : (generalCutOutputData (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m) false).incidence.Atom)
    (scalar : ℝ≥0∞)
    (p : Definition73AllEdgeRealAssociatedVariables dimension
      (R.peel (Finset.univ.erase n)).data.incidence)
    (nonzero : (current.afterKept R (Finset.univ.erase n) stepN next epsilon).lift F scalar p ≠ 0) :
    p ∈ farEvent (R.peel (Finset.univ.erase n)).data (R.peel (Finset.univ.erase n)).wf m
        bondStar.val fixedEdge.val atom sevenStar.val epsilon upsilon T Rcap ∪
      nearEvent m (layerBoundary R n m tau) r := by
  obtain ⟨parent, liftNonzero, read, meet⟩ := contactN scalar p nonzero
  have regularParent := supported scalar parent liftNonzero
  have regularP : ∀ atom', p ∈ (canonicalFamily (R.peel (Finset.univ.erase n)).wf
      atom').definition73RegularContactStateSet epsilon := by
    have outputs := original_regular_outputs R.data R.wf (Finset.univ.erase n) R.full
      (canonicalFamily R.wf)
      (canonicalFamily (generalCutOutputData_wellFormed R.data R.wf (Finset.univ.erase n) true))
      (canonicalFamily (generalCutOutputData_wellFormed R.data R.wf (Finset.univ.erase n) false))
      epsilon parent regularParent
    rw [← read]
    exact outputs.1
  have capsP : ∀ edge, ‖(p.1 edge).2‖ ≤ Rcap := by
    intro edge
    rw [← read]
    exact output_caps R.data R.wf (Finset.univ.erase n) true Rcap parent
      (caps scalar parent liftNonzero) edge
  have timeM : p.2 m =
      parent.2 (generalCutOutputAtomEquiv R.data R.wf (Finset.univ.erase n) true m).val := by
    rw [← read]
    rfl
  let child := ActualNormalCFixedReadback.actualFixedReader (R.peel (Finset.univ.erase n)).data
    (R.peel (Finset.univ.erase n)).wf m p
  let fr := ActualNativeKeptFreeReadback.freeReader (R.peel (Finset.univ.erase n)).data
    (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m) dimension p
  have childTime : child.2 atom = p.2 m :=
    ActualNormalCFixedReadback.actualFixedReader_time _ _ m p atom
  have bondRead : child.1 bondStar.val = p.1 e₀ := by
    rw [← bondLabel]
    exact output_star_read (R.peel (Finset.univ.erase n)).data (R.peel (Finset.univ.erase n)).wf
      (Finset.univ.erase m) false p bondStar
  have sevenRead : fr.1 sevenStar.val = p.1 e₇ := by
    rw [← sevenLabel]
    exact output_star_read (R.peel (Finset.univ.erase n)).data (R.peel (Finset.univ.erase n)).wf
      (Finset.univ.erase m) true p sevenStar
  have anchorRead : child.1 fixedEdge.val = p.1 e₁ := by
    have outputs := original_regular_outputs (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m) (R.peel (Finset.univ.erase n)).full
      (canonicalFamily (R.peel (Finset.univ.erase n)).wf)
      (canonicalFamily (generalCutOutputData_wellFormed (R.peel (Finset.univ.erase n)).data
        (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m) true))
      (canonicalFamily (generalCutOutputData_wellFormed (R.peel (Finset.univ.erase n)).data
        (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m) false))
      epsilon p regularP
    have copied := outputs.2.2 fixedEdge
    change child.1 fixedEdge.val = copiedBoundary (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m) (R.peel (Finset.univ.erase n)).full
      dimension fr fixedEdge at copied
    rw [copied, copiedBoundary_eq_copySource, ← anchorCopy, ← anchorLabel]
    exact output_star_read (R.peel (Finset.univ.erase n)).data (R.peel (Finset.univ.erase n)).wf
      (Finset.univ.erase m) true p anchorStar
  rcases good scalar parent liftNonzero with far | ⟨distinct, near⟩
  · left
    rw [read] at far
    refine ⟨fun edge => output_caps (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m) false Rcap p capsP edge,
      output_caps (R.peel (Finset.univ.erase n)).data (R.peel (Finset.univ.erase n)).wf
        (Finset.univ.erase m) true Rcap p capsP _, ?_, parent.2 n,
      clockBound scalar parent liftNonzero n, ?_, ?_⟩
    · change |child.2 atom| ≤ T
      rw [childTime, timeM]
      exact clockBound scalar parent liftNonzero _
    · change ‖(child.1 bondStar.val).1 - (fr.1 sevenStar.val).1 +
        parent.2 n • ((child.1 bondStar.val).2 - (fr.1 sevenStar.val).2)‖ ≤ epsilon
      rw [bondRead, sevenRead]
      exact meet.le
    · change epsilon ^ (1 - upsilon) ≤ max ‖(child.1 fixedEdge.val).1 - (fr.1 sevenStar.val).1‖
          ‖(child.1 fixedEdge.val).2 - (fr.1 sevenStar.val).2‖ ∨
        epsilon ^ upsilon ≤ |child.2 atom - parent.2 n|
      rw [anchorRead, sevenRead, childTime, timeM]
      exact far
  · right
    have dom := domain scalar parent liftNonzero
    change p.2 m ∈ Set.Ioo (layerBoundary R n m tau - r) (layerBoundary R n m tau + r)
    rw [timeM]
    exact near_clock_of_distinct_layers (NNReal.coe_nonneg _) (dom.1 _) (dom.1 n) distinct near

end NodeEvent

/-! ## The complete `{33A}` component transfer at the `{3}` node -/

section Component

variable {target : MoleculeData} {dimension : ℕ}

/-- **The complete `{33A}` component cost at a C `{3}` atom `m`.**  The kept
`{2}` node of `n` is followed by the C `{3}` node of `m`.  From the support of
the node of `n` (regular contact, the caps `|log ε|^Cstar`, the clock bound `T`,
the time domain (7.5), the goodness alternatives (9.22)/(9.47) or the near
half of distinct layers) and the `{2}` contact (A), the node of `m` is
bounded in HUB's per-node format with the cost
`(ofReal (ε^υ |log ε|^K) + ofReal (2 ε^υ-window r) · collisionLocalizationMass γ d) · C`. -/
theorem thirtyThreeA_component_normal_c_cost
    (R : FreeRemainder target) (n : R.data.incidence.Atom)
    (stepN : KeptStep R.data R.wf (Finset.univ.erase n))
    (m : (R.peel (Finset.univ.erase n)).data.incidence.Atom)
    (kind : (R.peel (Finset.univ.erase n)).data.incidence.atomKind m = .C)
    (shape : (generalCutOutputData (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m) false).incidence.PieceIsThree
        Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry (R.peel (Finset.univ.erase n)).data m)
    (next : CoSpineOn ((R.peel (Finset.univ.erase n)).peel (Finset.univ.erase m)).data
      ((R.peel (Finset.univ.erase n)).peel (Finset.univ.erase m)).wf)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase n) (.cut (Finset.univ.erase m) next.1 (.leaf _ _)) (.leaf _ _),
        .kept (Finset.univ.erase n) stepN (.cut (Finset.univ.erase m) next.1 (.leaf _ _))
          (.kept (Finset.univ.erase m) (.normalC m kind shape geometry) next.1 next.2)⟩)
    (hd : 2 ≤ dimension) (epsilon gamma : ℝ) (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (C : ℝ≥0∞) (finiteC : C ≠ ⊤)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G)
    (measurableAfter : (current.afterKept R (Finset.univ.erase n) stepN
      ⟨.cut (Finset.univ.erase m) next.1 (.leaf _ _),
        .kept (Finset.univ.erase m) (.normalC m kind shape geometry) next.1 next.2⟩ epsilon).JointMeasurable)
    (supportedAfter : ∀ scalar parent, (current.afterKept R (Finset.univ.erase n) stepN
      ⟨.cut (Finset.univ.erase m) next.1 (.leaf _ _),
        .kept (Finset.univ.erase m) (.normalC m kind shape geometry) next.1 next.2⟩ epsilon).lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily (R.peel (Finset.univ.erase n)).wf
        atom).definition73RegularContactStateSet epsilon)
    (previousAfter : ∀ scalar parent, (current.afterKept R (Finset.univ.erase n) stepN
      ⟨.cut (Finset.univ.erase m) next.1 (.leaf _ _),
        .kept (Finset.univ.erase m) (.normalC m kind shape geometry) next.1 next.2⟩ epsilon).lift (fun _ original => G original) scalar parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ (R.peel (Finset.univ.erase n)).data.incidence.bottomEndEdges,
          ‖(parent.1 edge).2‖ ^ 2))) / ENNReal.ofReal (nativeUnpaidSpeed
          (.kept (Finset.univ.erase m) (.normalC m kind shape geometry) next.1 next.2)
            dimension parent))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3) {T : ℝ} (hT : 0 ≤ T) (Cstar : ℝ)
    (hsmall : epsilon ≤ tubeThreshold dimension T) (r : ℝ) (tau : PositiveLayerWidth)
    (slot : BondSlot)
    (e₀ e₁ e₇ : (R.peel (Finset.univ.erase n)).data.incidence.Edge)
    (supportedN : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (capsN : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ edge, ‖(parent.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar)
    (clockN : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, |parent.2 atom| ≤ T)
    (domainN : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      parent.2 ∈ definition73RealAssociatedTimeDomain R.data.layers tau)
    (goodN : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      (epsilon ^ (1 - upsilon) ≤ max
          ‖((ActualNativeKeptFreeReadback.freeReader R.data R.wf (Finset.univ.erase n) dimension
              parent).1 e₁).1 -
            ((ActualNativeKeptFreeReadback.freeReader R.data R.wf (Finset.univ.erase n) dimension
              parent).1 e₇).1‖
          ‖((ActualNativeKeptFreeReadback.freeReader R.data R.wf (Finset.univ.erase n) dimension
              parent).1 e₁).2 -
            ((ActualNativeKeptFreeReadback.freeReader R.data R.wf (Finset.univ.erase n) dimension
              parent).1 e₇).2‖ ∨
        epsilon ^ upsilon ≤ |parent.2 (generalCutOutputAtomEquiv R.data R.wf
          (Finset.univ.erase n) true m).val - parent.2 n|) ∨
      (freeAtomLayer R n m ≠ (R.data.layers.atomLayer n).1 ∧
        |parent.2 (generalCutOutputAtomEquiv R.data R.wf (Finset.univ.erase n) true m).val -
          parent.2 n| < r))
    (contactN : ∀ scalar p, (current.afterKept R (Finset.univ.erase n) stepN
      ⟨.cut (Finset.univ.erase m) next.1 (.leaf _ _),
        .kept (Finset.univ.erase m) (.normalC m kind shape geometry) next.1 next.2⟩ epsilon).lift (fun _ original => G original) scalar p ≠ 0 →
      ∃ parent, current.lift (fun _ original => G original) scalar parent ≠ 0 ∧
        ActualNativeKeptFreeReadback.freeReader R.data R.wf (Finset.univ.erase n) dimension
          parent = p ∧
        LinesMeet epsilon (parent.2 n) (p.1 e₀) (p.1 e₇))
    (bondStar : Definition73StarEdge (generalCutOutputData (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m) false).incidence)
    (bondLabel : (generalCutOutputOriginalStarSumEquiv (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m) (Sum.inr bondStar)).val = e₀)
    (sevenStar : Definition73StarEdge (generalCutOutputData (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m) true).incidence)
    (sevenLabel : (generalCutOutputOriginalStarSumEquiv (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m) (Sum.inl sevenStar)).val = e₇)
    (fixedEdge : Definition73FixedEdge (generalCutOutputData (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m) false).incidence)
    (anchorStar : Definition73StarEdge (generalCutOutputData (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m) true).incidence)
    (anchorCopy : anchorStar.val = copySource (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m)
        (R.peel (Finset.univ.erase n)).full fixedEdge)
    (anchorLabel : (generalCutOutputOriginalStarSumEquiv (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m) (Sum.inl anchorStar)).val = e₁)
    (atom : (generalCutOutputData (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase m) false).incidence.Atom)
    (bondIsSlot : bondStar.val = chartSlotEdge
      (cChartPresentation (R.peel (Finset.univ.erase n)).data (R.peel (Finset.univ.erase n)).wf m
        (R.peel (Finset.univ.erase n)).full kind shape geometry)
      (cChartSide (R.peel (Finset.univ.erase n)).data m geometry) slot)
    (scalar : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension
      ((R.peel (Finset.univ.erase n)).peel (Finset.univ.erase m)).data.incidence) :
    let cost := ENNReal.ofReal (epsilon ^ upsilon *
        |Real.log epsilon| ^ (((dimension : ℝ) + 1) * max 0 Cstar + 3)) +
      ENNReal.ofReal (2 * r) * collisionLocalizationMass gamma dimension
    let value := ((current.afterKept R (Finset.univ.erase n) stepN
      ⟨.cut (Finset.univ.erase m) next.1 (.leaf _ _),
        .kept (Finset.univ.erase m) (.normalC m kind shape geometry) next.1 next.2⟩ epsilon).afterKept (R.peel (Finset.univ.erase n)) (Finset.univ.erase m)
      (.normalC m kind shape geometry) next epsilon).lift (fun _ original => G original) scalar free
    value ≤ ((cost * C) * ENNReal.ofReal (Real.exp (-gamma *
      ∑ edge ∈ ((R.peel (Finset.univ.erase n)).peel (Finset.univ.erase m)).data.incidence.bottomEndEdges,
        ‖(free.1 edge).2‖ ^ 2))) /
      ENNReal.ofReal (nativeUnpaidSpeed next.2 dimension free) ∧ cost * C ≠ ⊤ ∧ value ≠ ⊤ := by
  intro cost value
  have clock : ∀ scalar parent, (current.afterKept R (Finset.univ.erase n) stepN
      ⟨.cut (Finset.univ.erase m) next.1 (.leaf _ _),
        .kept (Finset.univ.erase m) (.normalC m kind shape geometry) next.1 next.2⟩ epsilon).lift (fun _ original => G original) scalar parent ≠ 0 →
      parent.2 m ∈ Set.Ioo (-(T + 1)) (T + 1) := by
    intro scalar p nonzero
    obtain ⟨parent, liftNonzero, read⟩ := after_kept_parent R (Finset.univ.erase n) stepN
      ⟨.cut (Finset.univ.erase m) next.1 (.leaf _ _),
        .kept (Finset.univ.erase m) (.normalC m kind shape geometry) next.1 next.2⟩ epsilon current (fun _ original => G original) scalar p nonzero
    have bound := clockN scalar parent liftNonzero
      (generalCutOutputAtomEquiv R.data R.wf (Finset.univ.erase n) true m).val
    have same : p.2 m =
        parent.2 (generalCutOutputAtomEquiv R.data R.wf (Finset.univ.erase n) true m).val := by
      rw [← read]
      rfl
    rw [same]
    rw [abs_le] at bound
    constructor <;> linarith [bound.1, bound.2]
  have event : ∀ scalar p, (current.afterKept R (Finset.univ.erase n) stepN ⟨.cut (Finset.univ.erase m) next.1 (.leaf _ _),
        .kept (Finset.univ.erase m) (.normalC m kind shape geometry) next.1 next.2⟩ epsilon).lift (fun _ original => G original) scalar p ≠ 0 →
      p ∈ farEvent (R.peel (Finset.univ.erase n)).data (R.peel (Finset.univ.erase n)).wf m
        bondStar.val fixedEdge.val atom sevenStar.val epsilon upsilon T
        (|Real.log epsilon| ^ Cstar) ∪ nearEvent m (layerBoundary R n m tau) r :=
    fun scalar p nonzero => thirtyThreeA_node_event R n stepN ⟨.cut (Finset.univ.erase m) next.1 (.leaf _ _),
        .kept (Finset.univ.erase m) (.normalC m kind shape geometry) next.1 next.2⟩ epsilon current
    (fun _ original => G original) m e₀ e₁ e₇ upsilon T (|Real.log epsilon| ^ Cstar) r tau
    supportedN capsN clockN domainN goodN contactN bondStar bondLabel sevenStar sevenLabel
    fixedEdge anchorStar anchorCopy anchorLabel atom scalar p nonzero
  exact thirtyThreeA_normal_c_node_cost (R.peel (Finset.univ.erase n)) m kind shape geometry next
    (current.afterKept R (Finset.univ.erase n) stepN
      ⟨.cut (Finset.univ.erase m) next.1 (.leaf _ _),
        .kept (Finset.univ.erase m) (.normalC m kind shape geometry) next.1 next.2⟩ epsilon) hd epsilon gamma (-(T + 1)) (T + 1) positive gammaPositive C finiteC G measurableG
    measurableAfter supportedAfter previousAfter clock upsilon hupsilon hT Cstar hsmall
    (layerBoundary R n m tau) r slot bondStar.val fixedEdge.val atom sevenStar.val bondIsSlot
    fixedEdge.property event scalar free

/-- **The complete `{33A}` component cost at an O `{3}` atom.** -/
theorem thirtyThreeA_component_normal_o_three_cost {childO : MoleculeData}
    (R : FreeRemainder target) (n : R.data.incidence.Atom)
    (stepN : KeptStep R.data R.wf (Finset.univ.erase n))
    (deletion : ODeletion (R.peel (Finset.univ.erase n)).data childO)
    (shape : (generalCutOutputData (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase deletion.site.atom)
        false).incidence.PieceIsThree Finset.univ Finset.univ)
    (next : CoSpineOn ((R.peel (Finset.univ.erase n)).peel
        (Finset.univ.erase deletion.site.atom)).data
      ((R.peel (Finset.univ.erase n)).peel (Finset.univ.erase deletion.site.atom)).wf)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase n)
          (.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _)) (.leaf _ _),
        .kept (Finset.univ.erase n) stepN
          (.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _))
          (.kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape)
            next.1 next.2)⟩)
    (hd : 2 ≤ dimension) (epsilon gamma : ℝ) (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (C : ℝ≥0∞) (finiteC : C ≠ ⊤)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G)
    (measurableAfter : (current.afterKept R (Finset.univ.erase n) stepN
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape)
          next.1 next.2⟩ epsilon).JointMeasurable)
    (supportedAfter : ∀ scalar parent, (current.afterKept R (Finset.univ.erase n) stepN
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape)
          next.1 next.2⟩ epsilon).lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily (R.peel (Finset.univ.erase n)).wf
        atom).definition73RegularContactStateSet epsilon)
    (previousAfter : ∀ scalar parent, (current.afterKept R (Finset.univ.erase n) stepN
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape)
          next.1 next.2⟩ epsilon).lift (fun _ original => G original) scalar parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ (R.peel (Finset.univ.erase n)).data.incidence.bottomEndEdges,
          ‖(parent.1 edge).2‖ ^ 2))) / ENNReal.ofReal (nativeUnpaidSpeed
          (.kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape)
            next.1 next.2) dimension parent))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3) {T : ℝ} (hT : 0 ≤ T) (Cstar : ℝ)
    (hsmall : epsilon ≤ tubeThreshold dimension T) (r : ℝ) (tau : PositiveLayerWidth)
    (slot : BondSlot) (slotLegal : slot ≠ .serialFirst)
    (e₀ e₁ e₇ : (R.peel (Finset.univ.erase n)).data.incidence.Edge)
    (supportedN : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (capsN : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ edge, ‖(parent.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar)
    (clockN : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, |parent.2 atom| ≤ T)
    (domainN : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      parent.2 ∈ definition73RealAssociatedTimeDomain R.data.layers tau)
    (goodN : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      (epsilon ^ (1 - upsilon) ≤ max
          ‖((ActualNativeKeptFreeReadback.freeReader R.data R.wf (Finset.univ.erase n) dimension
              parent).1 e₁).1 -
            ((ActualNativeKeptFreeReadback.freeReader R.data R.wf (Finset.univ.erase n) dimension
              parent).1 e₇).1‖
          ‖((ActualNativeKeptFreeReadback.freeReader R.data R.wf (Finset.univ.erase n) dimension
              parent).1 e₁).2 -
            ((ActualNativeKeptFreeReadback.freeReader R.data R.wf (Finset.univ.erase n) dimension
              parent).1 e₇).2‖ ∨
        epsilon ^ upsilon ≤ |parent.2 (generalCutOutputAtomEquiv R.data R.wf
          (Finset.univ.erase n) true deletion.site.atom).val - parent.2 n|) ∨
      (freeAtomLayer R n deletion.site.atom ≠ (R.data.layers.atomLayer n).1 ∧
        |parent.2 (generalCutOutputAtomEquiv R.data R.wf (Finset.univ.erase n) true deletion.site.atom).val -
          parent.2 n| < r))
    (contactN : ∀ scalar p, (current.afterKept R (Finset.univ.erase n) stepN
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape)
          next.1 next.2⟩ epsilon).lift (fun _ original => G original) scalar p ≠ 0 →
      ∃ parent, current.lift (fun _ original => G original) scalar parent ≠ 0 ∧
        ActualNativeKeptFreeReadback.freeReader R.data R.wf (Finset.univ.erase n) dimension
          parent = p ∧
        LinesMeet epsilon (parent.2 n) (p.1 e₀) (p.1 e₇))
    (bondStar : Definition73StarEdge (generalCutOutputData (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase deletion.site.atom) false).incidence)
    (bondLabel : (generalCutOutputOriginalStarSumEquiv (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase deletion.site.atom) (Sum.inr bondStar)).val = e₀)
    (sevenStar : Definition73StarEdge (generalCutOutputData (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase deletion.site.atom) true).incidence)
    (sevenLabel : (generalCutOutputOriginalStarSumEquiv (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase deletion.site.atom) (Sum.inl sevenStar)).val = e₇)
    (fixedEdge : Definition73FixedEdge (generalCutOutputData (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase deletion.site.atom) false).incidence)
    (anchorStar : Definition73StarEdge (generalCutOutputData (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase deletion.site.atom) true).incidence)
    (anchorCopy : anchorStar.val = copySource (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase deletion.site.atom)
        (R.peel (Finset.univ.erase n)).full fixedEdge)
    (anchorLabel : (generalCutOutputOriginalStarSumEquiv (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase deletion.site.atom) (Sum.inl anchorStar)).val = e₁)
    (atom : (generalCutOutputData (R.peel (Finset.univ.erase n)).data
      (R.peel (Finset.univ.erase n)).wf (Finset.univ.erase deletion.site.atom) false).incidence.Atom)
    (bondIsSlot : bondStar.val = chartSlotEdge
      (Section92ActualThirtyThreeAFoldEventO.normalThreePresentations deletion
        (R.peel (Finset.univ.erase n)).full shape
        (Section92ActualThirtyThreeAFoldEventO.normalThreeAtom deletion
          (R.peel (Finset.univ.erase n)).full shape))
      (Section92ActualThirtyThreeAFoldEventO.normalThreeSide deletion
        (R.peel (Finset.univ.erase n)).full shape) slot)
    (scalar : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension
      ((R.peel (Finset.univ.erase n)).peel (Finset.univ.erase deletion.site.atom)).data.incidence) :
    let cost := ENNReal.ofReal (epsilon ^ upsilon *
        |Real.log epsilon| ^ (((dimension : ℝ) + 1) * max 0 Cstar + 3)) +
      ENNReal.ofReal (2 * r) * collisionLocalizationMass gamma dimension
    let value := ((current.afterKept R (Finset.univ.erase n) stepN
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape)
          next.1 next.2⟩ epsilon).afterKept (R.peel (Finset.univ.erase n))
      (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape) next epsilon).lift
        (fun _ original => G original) scalar free
    value ≤ ((cost * C) * ENNReal.ofReal (Real.exp (-gamma *
      ∑ edge ∈ ((R.peel (Finset.univ.erase n)).peel
        (Finset.univ.erase deletion.site.atom)).data.incidence.bottomEndEdges,
        ‖(free.1 edge).2‖ ^ 2))) /
      ENNReal.ofReal (nativeUnpaidSpeed next.2 dimension free) ∧ cost * C ≠ ⊤ ∧ value ≠ ⊤ := by
  intro cost value
  have clock : ∀ scalar parent, (current.afterKept R (Finset.univ.erase n) stepN
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape)
          next.1 next.2⟩ epsilon).lift (fun _ original => G original) scalar parent ≠ 0 →
      parent.2 deletion.site.atom ∈ Set.Ioo (-(T + 1)) (T + 1) := by
    intro scalar p nonzero
    obtain ⟨parent, liftNonzero, read⟩ := after_kept_parent R (Finset.univ.erase n) stepN
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape)
          next.1 next.2⟩ epsilon current (fun _ original => G original) scalar p nonzero
    have bound := clockN scalar parent liftNonzero
      (generalCutOutputAtomEquiv R.data R.wf (Finset.univ.erase n) true deletion.site.atom).val
    have same : p.2 deletion.site.atom = parent.2 (generalCutOutputAtomEquiv R.data R.wf
        (Finset.univ.erase n) true deletion.site.atom).val := by
      rw [← read]
      rfl
    rw [same]
    rw [abs_le] at bound
    constructor <;> linarith [bound.1, bound.2]
  have event : ∀ scalar p, (current.afterKept R (Finset.univ.erase n) stepN ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape)
          next.1 next.2⟩ epsilon).lift (fun _ original => G original) scalar p ≠ 0 →
      p ∈ farEvent (R.peel (Finset.univ.erase n)).data (R.peel (Finset.univ.erase n)).wf
        deletion.site.atom bondStar.val fixedEdge.val atom sevenStar.val epsilon upsilon T
        (|Real.log epsilon| ^ Cstar) ∪
          nearEvent deletion.site.atom (layerBoundary R n deletion.site.atom tau) r :=
    fun scalar p nonzero => thirtyThreeA_node_event R n stepN ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape)
          next.1 next.2⟩ epsilon current
    (fun _ original => G original) deletion.site.atom e₀ e₁ e₇ upsilon T
    (|Real.log epsilon| ^ Cstar) r tau supportedN capsN clockN domainN goodN contactN bondStar
    bondLabel sevenStar sevenLabel fixedEdge anchorStar anchorCopy anchorLabel atom scalar p nonzero
  exact thirtyThreeA_normal_o_three_node_cost (R.peel (Finset.univ.erase n)) deletion shape next
    (current.afterKept R (Finset.univ.erase n) stepN
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape)
          next.1 next.2⟩ epsilon) hd epsilon gamma (-(T + 1)) (T + 1) positive gammaPositive C finiteC G measurableG
    measurableAfter supportedAfter previousAfter clock upsilon hupsilon hT Cstar hsmall
    (layerBoundary R n deletion.site.atom tau) r slot slotLegal bondStar.val fixedEdge.val atom
    sevenStar.val bondIsSlot fixedEdge.property event scalar free

end Component

end

end Boltzmann.Estimates.Section92ActualThirtyThreeANodeCost
