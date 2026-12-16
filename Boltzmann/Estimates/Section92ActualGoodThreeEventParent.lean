module

public import Boltzmann.Estimates.Section92ActualGoodThreeEventChart
public import Boltzmann.Estimates.Section92ActualThirtyThreeANodeCost

/-!
# Good-`{3}` parent events at the fold's C and O `{3}` steps

Locked arXiv:2408.07818v3: Definition 9.4(3a), (9.46), printed pp. 83--84;
Proposition 9.1(2), (9.5), printed pp. 76--77; Proposition 9.2(1), (9.14)--(9.15),
(3)--(4), printed pp. 77--78; the per-molecule bound (9.78) and remarks (i), (ii)
before it (earlier variables are external parameters; the link indicator is
extracted from `1_L^ε`), printed p. 89.

The event-carrying `{3}` steps cost `canonicalEventMass E γ a b` (C atom,
`Section92ActualThirtyThreeAFoldEvent`) and `normalThreeEventMass E γ a b`
(O atom, `Section92ActualThirtyThreeAFoldEventO`): the chart integral of the
preimage of a parent event `E` under the chart parent `recover (free, child θ)`.
For each branch of Definition 9.4(3a) except TimesNear this module gives the
parent event and proves that its chart preimage lies in the chart event of
`Section92ActualGoodThreeEventVolume`, hence the (9.78) gain
`goodThreeRate d Cv ε a b = C ε^υ |log ε|^K (1 + |(a,b)|)` (velocity branches:
`C ε^υ |log ε|^K (b - a)`), with `C`, `K = d Cv + 1` and `ε ≤ 1/4` fixed
before `ε`.

The parent events are read on the parent molecule of the step at ports of
the site, and carry the regular-contact support and the speed cap of the
fold integrand:

* `velocityPairEvent P₁ P₂ ε^υ`: `dist v(P₁) v(P₂) ≤ ε^υ` (VelocitiesNear),
* `positionPairEvent P₁ P₂ ε^(1-υ)`: `dist x(P₁) x(P₂) ≤ ε^(1-υ)` (PositionsNear),
* `externalPositionEvent P₁ E₂ ε^(1-υ)` (PositionsNear with an earlier live
  port), `E₂` the edge of a decoded free-remainder port (an external parameter
  of the step: `canonicalChartParent_free_read`, `normalThreeChartParent_free_read`).

For a pair `P₁ ≠ P₂` (O: not serial); for the external branch `P₁` is not the
fixed end, slot `0` (O: nor serial with it). The chart slots are the cut's
port decoder applied to the slots of the step's own one-atom presentation
(`cSlotPort`, `oSlotPort`); `decodePort_ne_cSlotPort_zero` and
`decodePort_ne_oSlotPort_zero` identify slot `0` as the fixed end.

The containment reuses the `{33A}` node-cost chart identification
(`sidePair`, `chart_slots`, `chart_fixed`, `bottomChart_coordinates`,
`topChartO_coordinates`) for the chart child, which carries the copied
boundary; on a regular parent the cut's phase reader is the identity on every
port (regular-contact bond diagonal), so the parent's phase at a decoded port
is the child's phase at the port (`fixed_port_phase`, `free_port_phase`).
The initial-link branches reduce to the position events
(`linkFactor_le_positionEvent_add_far`): the link factor (3.9) is at most the
position-event indicator plus `ε^υ` on regular states. The initial-gain
branch `HasGainAt` carries a constant `ε^υ` weight and needs no event.

Nonclaims: no fold, no choice of the Definition 9.4 witnesses or their
transport to the step's parent molecule, no TimesNear branch, no splitting of
the fold integrand's link factor.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualGoodThreeEventParent

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputCarriers
open GeneralCutRawStateRecovery ActualNativeFreeSpine
open RawIncidence.OvSegment.GeneralCutOriginalFactors RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
  (originalAffectedBondDiagonal_of_regularContact)
open MixedFixedRootComposition ActualNormalCNativeState ActualTopCCopiedAnchor
open ActualNormalThreeAngularChart
open Section92ActualGoodThreeEventVolume Section92ActualGoodThreeEventChart
open Section92ActualThirtyThreeAFoldEvent
open Section92ActualThirtyThreeAFoldSupport (incoming_slots outgoing_slots)
open Section92ActualThirtyThreeATubeVolume (ChartSign BondSlot chartPartner bondPhase)
open Section92ActualThirtyThreeANodeCost (sidePair oppositeSide chart_slots chart_fixed
  chartSlotEdge cChartAtom cChartPresentation cChartSide cChartSign cChartAnchor
  bottomChart_coordinates topChartO_coordinates)
open scoped ENNReal InnerProductSpace

noncomputable section

/-! ## Readback of output ports on regular parents -/

-- copy of the private `inversePort_edge` in ComponentRestrictionBranchPresentation
private theorem inversePort_edge {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source target components)
    (port : target.incidence.Port) :
    source.incidence.portEdge (restriction.portEquiv.symm port).1 =
      (restriction.edgeEquiv.symm (target.incidence.portEdge port)).1 := by
  have same : (restriction.portEquiv.symm port).edge =
      restriction.edgeEquiv.symm (target.incidence.portEdge port) := by
    apply restriction.edgeEquiv.injective
    rw [← restriction.portEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact congrArg Subtype.val same

section Readback

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "Free" => generalCutOutputData data wf S true
local notation "Fixed" => generalCutOutputData data wf S false

/-- The literal original port of a port of a cut output. -/
def decodePort (side : Bool) (q : (generalCutOutputData data wf S side).incidence.Port) :
    data.incidence.Port :=
  (generalCutOutputPortEquiv data wf S side q).val

theorem decodePort_injective (side : Bool) : Function.Injective (decodePort data wf site side) :=
  fun _ _ same => (generalCutOutputPortEquiv data wf S side).injective (Subtype.ext same)

/-- Every original port of the site is the decoded port of a fixed-output port. -/
theorem exists_decodePort_of_site (port : data.incidence.Port)
    (atSite : data.incidence.portAtom port = site) :
    ∃ q : (Fixed).incidence.Port, decodePort data wf site false q = port := by
  have outside : decide (data.incidence.portAtom port ∈ S) = false := by
    rw [atSite]
    simp
  exact ⟨(generalCutOutputPortEquiv data wf S false).symm ⟨port, outside⟩,
    congrArg Subtype.val ((generalCutOutputPortEquiv data wf S false).apply_symm_apply _)⟩

/-- On a regular-contact parent, the phase of an output port is the parent's
phase at the decoded original port: the cut's phase reader is the identity
on ports along the regular-contact bond diagonal. -/
theorem outputState_port_phase (side : Bool) {d : ℕ} (epsilon : ℝ)
    (parent : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom,
      parent ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (q : (generalCutOutputData data wf S side).incidence.Port) :
    (generalCutOutputState data wf S side
        (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic S parent)).1
        ((generalCutOutputData data wf S side).incidence.portEdge q) =
      parent.1 (data.incidence.portEdge (decodePort data wf site side q)) := by
  let restriction := generalCutOutputRealization data wf S side
  have diagonal := originalAffectedBondDiagonal_of_regularContact
    wf.linePathWellFormed S d (canonicalFamily wf) epsilon parent regular
  have edgeRead := inversePort_edge restriction q
  rw [generalCutOutputState_phase]
  change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic S d parent.1
      ((restriction.edgeEquiv.symm
        ((generalCutOutputData data wf S side).incidence.portEdge q)).1) = _
  rw [← edgeRead]
  exact generalCutPhaseReader_port wf.linePathWellFormed wf.parentAcyclic S d parent.1 diagonal _

/-- **Fixed ports.** For a child carrying the copied boundary and a regular
recovered parent, the parent's phase at the decoded port is the child's phase. -/
theorem fixed_port_phase (full : data.IsFull) {d : ℕ} (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (child : Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence)
    (copied : ∀ edge : Definition73FixedEdge (Fixed).incidence,
      child.1 edge.val = copiedBoundary data wf S full d free edge)
    (regular : ∀ atom, recoverOriginalCutPair data wf S d (free, child) ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (q : (Fixed).incidence.Port) :
    (recoverOriginalCutPair data wf S d (free, child)).1
        (data.incidence.portEdge (decodePort data wf site false q)) =
      child.1 ((Fixed).incidence.portEdge q) := by
  have reader := ThirtyThreeB.leafReader_recover data wf S full (free, child) copied
  have port := outputState_port_phase data wf site false epsilon
    (recoverOriginalCutPair data wf S d (free, child)) regular q
  change (ThirtyThreeB.leafReader data wf S d (recoverOriginalCutPair data wf S d (free, child))).1
    ((Fixed).incidence.portEdge q) = _ at port
  rw [reader] at port
  exact port.symm

/-- **Free ports.** The parent's phase at a decoded free-remainder port is
the free state's phase: it does not depend on the chart point. -/
theorem free_port_phase (full : data.IsFull) {d : ℕ} (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (child : Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence)
    (regular : ∀ atom, recoverOriginalCutPair data wf S d (free, child) ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (q : (Free).incidence.Port) :
    (recoverOriginalCutPair data wf S d (free, child)).1
        (data.incidence.portEdge (decodePort data wf site true q)) =
      free.1 ((Free).incidence.portEdge q) := by
  have reader := ActualNativeKeptFreeReadback.freeReader_recover_of_full data wf S d full
    (free, child)
  have port := outputState_port_phase data wf site true epsilon
    (recoverOriginalCutPair data wf S d (free, child)) regular q
  change (ActualNativeKeptFreeReadback.freeReader data wf S d
    (recoverOriginalCutPair data wf S d (free, child))).1 ((Free).incidence.portEdge q) = _ at port
  rw [reader] at port
  exact port.symm

end Readback

/-! ## Chart slots of a one-atom presentation -/

section Slots

variable {M : RawIncidence} {atom : M.Atom} {d : ℕ}

/-- The port of a chart slot: `0` the fixed end, `1` the partner on the
fixed side, `2`, `3` the ends serial with them on the other side. -/
def chartSlotPort (P : M.Definition73AtomBranchPresentation atom) (side : Side) :
    Fin 4 → M.Port :=
  match side with
  | .bottom => ![P.bottomFirst, P.bottomSecond, P.topFirst, P.topSecond]
  | .top => ![P.topFirst, P.topSecond, P.bottomFirst, P.bottomSecond]

/-- The chart phase of a slot: the fixed end and the three `bondPhase`s. -/
def chartPhase (kind : AtomKind) (sign : ChartSign) (epsilon : ℝ) (z₁ : PhasePoint d)
    (theta : AngularVariables d) : Fin 4 → PhasePoint d :=
  ![z₁, bondPhase kind sign .partner epsilon z₁ theta,
    bondPhase kind sign .serialFirst epsilon z₁ theta,
    bondPhase kind sign .serialSecond epsilon z₁ theta]

/-- A child carrying the chart coordinates on its fixed side and the
Definition 7.3 output on the other side reads the chart phase at every slot
(via the `{33A}` node-cost identification `chart_fixed`, `chart_slots`). -/
theorem chartSlotPort_phase (P : M.Definition73AtomBranchPresentation atom)
    (child : Definition73AllEdgeRealAssociatedVariables d M) (side : Side) (kind : AtomKind)
    (sign : ChartSign) (epsilon : ℝ) (z₁ : PhasePoint d) (theta : AngularVariables d)
    (fixedPair : sidePair P side child.1 = (z₁, chartPartner sign epsilon z₁ theta))
    (otherPair : sidePair P (oppositeSide side) child.1 =
      definition73SerialOutput kind epsilon (theta.1, (z₁, chartPartner sign epsilon z₁ theta)))
    (k : Fin 4) :
    child.1 (M.portEdge (chartSlotPort P side k)) = chartPhase kind sign epsilon z₁ theta k := by
  have slots := chart_slots P child side kind sign epsilon z₁ theta fixedPair otherPair
  have fixed := chart_fixed P child side epsilon sign z₁ theta fixedPair
  cases side <;> fin_cases k
  · exact fixed
  · exact slots .partner
  · exact slots .serialFirst
  · exact slots .serialSecond
  · exact fixed
  · exact slots .partner
  · exact slots .serialFirst
  · exact slots .serialSecond

private theorem slot_sides (P : M.Definition73AtomBranchPresentation atom) :
    M.portSide P.bottomFirst = .bottom ∧ M.portSide P.bottomSecond = .bottom ∧
      M.portSide P.topFirst = .top ∧ M.portSide P.topSecond = .top :=
  ⟨((M.mem_bottomPortsAt atom _).mp P.bottomFirst_mem).2,
    ((M.mem_bottomPortsAt atom _).mp P.bottomSecond_mem).2,
    ((M.mem_topPortsAt atom _).mp P.topFirst_mem).2,
    ((M.mem_topPortsAt atom _).mp P.topSecond_mem).2⟩

theorem chartSlotPort_injective (P : M.Definition73AtomBranchPresentation atom) (side : Side) :
    Function.Injective (chartSlotPort P side) := by
  obtain ⟨sbf, sbs, stf, sts⟩ := slot_sides P
  have bt (x y : M.Port) (hx : M.portSide x = .bottom) (hy : M.portSide y = .top) : x ≠ y := by
    intro same
    rw [same, hy] at hx
    exact Side.noConfusion hx
  have b1 := P.bottomFirst_ne_second
  have t1 := P.topFirst_ne_second
  have n1 := bt _ _ sbf stf
  have n2 := bt _ _ sbf sts
  have n3 := bt _ _ sbs stf
  have n4 := bt _ _ sbs sts
  intro i j same
  cases side <;> fin_cases i <;> fin_cases j <;>
    simp only [chartSlotPort, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one] at same
  all_goals first
    | rfl
    | exact absurd same b1 | exact absurd same.symm b1
    | exact absurd same t1 | exact absurd same.symm t1
    | exact absurd same n1 | exact absurd same.symm n1
    | exact absurd same n2 | exact absurd same.symm n2
    | exact absurd same n3 | exact absurd same.symm n3
    | exact absurd same n4 | exact absurd same.symm n4

theorem exists_chartSlotPort (P : M.Definition73AtomBranchPresentation atom) (side : Side)
    (q : M.Port) (atAtom : M.portAtom q = atom) : ∃ k, chartSlotPort P side k = q := by
  cases sideQ : M.portSide q with
  | bottom =>
      rcases P.bottom_exhaustive q ((M.mem_bottomPortsAt atom q).mpr ⟨atAtom, sideQ⟩) with
        first | second
      · cases side
        · exact ⟨0, first.symm⟩
        · exact ⟨2, first.symm⟩
      · cases side
        · exact ⟨1, second.symm⟩
        · exact ⟨3, second.symm⟩
  | top =>
      rcases P.top_exhaustive q ((M.mem_topPortsAt atom q).mpr ⟨atAtom, sideQ⟩) with
        first | second
      · cases side
        · exact ⟨2, first.symm⟩
        · exact ⟨0, first.symm⟩
      · cases side
        · exact ⟨3, second.symm⟩
        · exact ⟨1, second.symm⟩

/-- Serial slots carry ports on opposite sides of one line. -/
theorem chartSlotPort_serial (P : M.Definition73AtomBranchPresentation atom) (side : Side)
    {k l : Fin 4} (serial : SerialSlots k l) :
    M.portSide (chartSlotPort P side k) ≠ M.portSide (chartSlotPort P side l) ∧
      M.lineOfEdge (M.portEdge (chartSlotPort P side k)) =
        M.lineOfEdge (M.portEdge (chartSlotPort P side l)) := by
  obtain ⟨sbf, sbs, stf, sts⟩ := slot_sides P
  have first := P.first_serial.2.2
  have second := P.second_serial.2.2
  have bt : (Side.bottom : Side) ≠ .top := fun h => Side.noConfusion h
  rcases serial with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    cases side <;>
    simp only [chartSlotPort, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  all_goals first
    | exact ⟨by rw [sbf, stf]; exact bt, first⟩
    | exact ⟨by rw [stf, sbf]; exact bt.symm, first.symm⟩
    | exact ⟨by rw [sbs, sts]; exact bt, second⟩
    | exact ⟨by rw [sts, sbs]; exact bt.symm, second.symm⟩

/-- The partner slot carries the partner velocity `θ.2.2`. -/
theorem chartPhase_partner_velocity (kind : AtomKind) (sign : ChartSign) (epsilon : ℝ)
    (z₁ : PhasePoint d) (theta : AngularVariables d) :
    (chartPhase kind sign epsilon z₁ theta 1).2 = theta.2.2 := by
  cases sign <;> rfl

theorem chartPhase_fixed (kind : AtomKind) (sign : ChartSign) (epsilon : ℝ)
    (z₁ : PhasePoint d) (theta : AngularVariables d) :
    chartPhase kind sign epsilon z₁ theta 0 = z₁ := rfl

/-- The C chart phases of the retained-bottom chart are `cPhases` with shift `-ε ω`. -/
theorem chartPhase_C_minus {epsilon : ℝ} (he : epsilon ≠ 0) (z₁ : PhasePoint d)
    (theta : AngularVariables d) :
    chartPhase .C .minus epsilon z₁ theta =
      cPhases z₁ (-(epsilon • (theta.2.1 : Velocity d))) theta := by
  have output := serialOutput_C_minus he z₁ theta
  have partner := minus_partner_eq epsilon z₁ theta
  funext k
  fin_cases k
  · rfl
  · exact partner
  · exact congrArg Prod.fst output
  · exact congrArg Prod.snd output

/-- The C chart phases of the fixed-top chart are `cPhases` with shift `+ε ω`. -/
theorem chartPhase_C_plus {epsilon : ℝ} (he : epsilon ≠ 0) (z₁ : PhasePoint d)
    (theta : AngularVariables d) :
    chartPhase .C .plus epsilon z₁ theta =
      cPhases z₁ (epsilon • (theta.2.1 : Velocity d)) theta := by
  have output := serialOutput_C_plus he z₁ theta
  funext k
  fin_cases k
  · rfl
  · exact plus_partner_eq epsilon z₁ theta
  · exact congrArg Prod.fst output
  · exact congrArg Prod.snd output

/-- The O chart phases (either side) are `oPhases` with shift `-ε ω`. -/
theorem chartPhase_O_minus (epsilon : ℝ) (z₁ : PhasePoint d) (theta : AngularVariables d) :
    chartPhase .O .minus epsilon z₁ theta =
      oPhases z₁ (-(epsilon • (theta.2.1 : Velocity d))) theta := by
  have partner := minus_partner_eq epsilon z₁ theta
  funext k
  fin_cases k
  · rfl
  · exact partner
  · rfl
  · exact partner

end Slots

/-! ## Decoded ports: atom, side and line -/

-- copy of the private `inversePort_side` in ComponentRestrictionBranchPresentation
private theorem inversePort_side {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source target components)
    (port : target.incidence.Port) :
    source.incidence.portSide (restriction.portEquiv.symm port).1 =
      target.incidence.portSide port :=
  (restriction.portSide_map (restriction.portEquiv.symm port)).symm.trans
    (congrArg target.incidence.portSide (restriction.portEquiv.apply_symm_apply port))

-- copy of the private `inverseEdge_line` in ComponentRestrictionBranchPresentation
private theorem inverseEdge_line {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source target components)
    (edge : target.incidence.Edge) :
    source.incidence.lineOfEdge (restriction.edgeEquiv.symm edge).1 =
      (restriction.lineEquiv.symm (target.incidence.lineOfEdge edge)).1 := by
  have same : (restriction.edgeEquiv.symm edge).line restriction.sourceWellFormed =
      restriction.lineEquiv.symm (target.incidence.lineOfEdge edge) := by
    apply restriction.lineEquiv.injective
    rw [← restriction.lineOfEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact congrArg Subtype.val same

section Decoded

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "Fixed" => generalCutOutputData data wf S false

theorem decodePort_atom (q : (Fixed).incidence.Port) :
    data.incidence.portAtom (decodePort data wf site false q) = site := by
  have outside := of_decide_eq_false (generalCutOutputPortEquiv data wf S false q).property
  by_contra different
  exact outside (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩)

theorem decodePort_side (side : Bool) (q : (generalCutOutputData data wf S side).incidence.Port) :
    data.incidence.portSide (decodePort data wf site side q) =
      (generalCutOutputData data wf S side).incidence.portSide q :=
  inversePort_side (generalCutOutputRealization data wf S side) q

theorem decodePort_line (side : Bool) (q q' : (generalCutOutputData data wf S side).incidence.Port)
    (same : (generalCutOutputData data wf S side).incidence.lineOfEdge
        ((generalCutOutputData data wf S side).incidence.portEdge q) =
      (generalCutOutputData data wf S side).incidence.lineOfEdge
        ((generalCutOutputData data wf S side).incidence.portEdge q')) :
    data.incidence.lineOfEdge (data.incidence.portEdge (decodePort data wf site side q)) =
      data.incidence.lineOfEdge (data.incidence.portEdge (decodePort data wf site side q')) := by
  let restriction := generalCutOutputRealization data wf S side
  let raw :=
    RawIncidence.OvSegment.GeneralCutRaw.generalCutRaw wf.linePathWellFormed wf.parentAcyclic S
  have whole (r : (generalCutOutputData data wf S side).incidence.Port) :
      raw.toyCutReline.lineOfEdge (raw.portEdge (decodePort data wf site side r)) =
        (restriction.lineEquiv.symm ((generalCutOutputData data wf S side).incidence.lineOfEdge
          ((generalCutOutputData data wf S side).incidence.portEdge r))).1 := by
    have edgeRead := inversePort_edge restriction r
    have lineRead := inverseEdge_line restriction
      ((generalCutOutputData data wf S side).incidence.portEdge r)
    change (generalCutData data wf S).incidence.lineOfEdge
      ((generalCutData data wf S).incidence.portEdge (restriction.portEquiv.symm r).1) = _
    rw [edgeRead]
    exact lineRead
  have old (r : (generalCutOutputData data wf S side).incidence.Port) :
      data.incidence.lineOfEdge (data.incidence.portEdge (decodePort data wf site side r)) =
        raw.toyCutRelineOldLine (raw.toyCutReline.lineOfEdge
          (raw.portEdge (decodePort data wf site side r))) := by
    rw [RawIncidence.toyCutRelineOldLine_lineOfEdge]
    exact (RawIncidence.OvSegment.GeneralCutRaw.generalCutRaw_port_oldLine
      wf.linePathWellFormed wf.parentAcyclic S
      (decodePort data wf site side r)).symm
  rw [old, old, whole, whole, same]

/-- Ports of the fixed output on opposite sides of one line decode to serial
ports of the parent molecule. -/
theorem decodePort_serial (q q' : (Fixed).incidence.Port)
    (sides : (Fixed).incidence.portSide q ≠ (Fixed).incidence.portSide q')
    (lines : (Fixed).incidence.lineOfEdge ((Fixed).incidence.portEdge q) =
      (Fixed).incidence.lineOfEdge ((Fixed).incidence.portEdge q')) :
    data.incidence.SerialPortsAt (decodePort data wf site false q)
      (decodePort data wf site false q') :=
  ⟨(decodePort_atom data wf site q).trans (decodePort_atom data wf site q').symm,
    by rw [decodePort_side, decodePort_side]; exact sides,
    decodePort_line data wf site false q q' lines⟩

end Decoded

/-! ## Branch containment from slot readings -/

section Abstract

variable {M : RawIncidence} {d : ℕ}
  (state : Definition73AllEdgeRealAssociatedVariables d M) (site : M.Atom)
  (slotPort : Fin 4 → M.Port)

/-- **C velocity pair**: two different ports of the site with velocities within
`δ` put the chart point in the C velocity event. -/
theorem slots_cVelocity {z₁ : PhasePoint d} {shift : Velocity d} {theta : AngularVariables d}
    (read : ∀ k, state.1 (M.portEdge (slotPort k)) = cPhases z₁ shift theta k)
    (cover : ∀ port, M.portAtom port = site → ∃ k, port = slotPort k)
    {R delta : ℝ} (caps : ∀ edge, ‖(state.1 edge).2‖ ≤ R) {P₁ P₂ : M.Port}
    (at₁ : M.portAtom P₁ = site) (at₂ : M.portAtom P₂ = site) (different : P₁ ≠ P₂)
    (close : dist (state.1 (M.portEdge P₁)).2 (state.1 (M.portEdge P₂)).2 ≤ delta) :
    theta ∈ cVelocityEvent R z₁.2 delta := by
  obtain ⟨k₁, rfl⟩ := cover P₁ at₁
  obtain ⟨k₂, rfl⟩ := cover P₂ at₂
  have hk : k₁ ≠ k₂ := fun same => different (by rw [same])
  have speed : ‖theta.2.2‖ ≤ R := by
    have cap := caps (M.portEdge (slotPort 1))
    rwa [read 1] at cap
  rw [read, read, dist_eq_norm] at close
  exact cPhases_velocity_mem z₁ shift theta speed hk close

/-- **C position pair**: two different ports of the site with positions within
`h` put the chart point in the C position-pair event at radius `h + ε`. -/
theorem slots_cPositionPair {z₁ : PhasePoint d} {shift : Velocity d} {theta : AngularVariables d}
    (read : ∀ k, state.1 (M.portEdge (slotPort k)) = cPhases z₁ shift theta k)
    (cover : ∀ port, M.portAtom port = site → ∃ k, port = slotPort k)
    {R h ε : ℝ} (shiftBound : ‖shift‖ ≤ ε) (caps : ∀ edge, ‖(state.1 edge).2‖ ≤ R)
    {P₁ P₂ : M.Port} (at₁ : M.portAtom P₁ = site) (at₂ : M.portAtom P₂ = site)
    (different : P₁ ≠ P₂)
    (close : dist (state.1 (M.portEdge P₁)).1 (state.1 (M.portEdge P₂)).1 ≤ h) :
    theta ∈ cPositionPairEvent R z₁.2 (h + ε) := by
  obtain ⟨k₁, rfl⟩ := cover P₁ at₁
  obtain ⟨k₂, rfl⟩ := cover P₂ at₂
  have hk : k₁ ≠ k₂ := fun same => different (by rw [same])
  have speed : ‖theta.2.2‖ ≤ R := by
    have cap := caps (M.portEdge (slotPort 1))
    rwa [read 1] at cap
  rw [read, read, dist_eq_norm] at close
  exact cPhases_position_mem z₁ shift theta speed shiftBound hk close

/-- **C external position**: a port of the site other than the fixed end, within
`h` of an external center `x*`, puts the chart point in the C external event. -/
theorem slots_cExternal {z₁ : PhasePoint d} {shift : Velocity d} {theta : AngularVariables d}
    (read : ∀ k, state.1 (M.portEdge (slotPort k)) = cPhases z₁ shift theta k)
    (cover : ∀ port, M.portAtom port = site → ∃ k, port = slotPort k)
    {R h ε : ℝ} (shiftBound : ‖shift‖ ≤ ε) (caps : ∀ edge, ‖(state.1 edge).2‖ ≤ R)
    {P₁ : M.Port} (at₁ : M.portAtom P₁ = site) (notFixed : P₁ ≠ slotPort 0)
    (xStar : Position d) {E₂ : M.Edge} (external : (state.1 E₂).1 = xStar)
    (close : dist (state.1 (M.portEdge P₁)).1 (state.1 E₂).1 ≤ h) :
    theta ∈ cExternalEvent R z₁.2 (z₁.1 - xStar) (h + ε) := by
  obtain ⟨k₁, rfl⟩ := cover P₁ at₁
  have hk : k₁ ≠ 0 := fun same => notFixed (by rw [same])
  have speed : ‖theta.2.2‖ ≤ R := by
    have cap := caps (M.portEdge (slotPort 1))
    rwa [read 1] at cap
  rw [read, external, dist_eq_norm] at close
  exact cPhases_external_mem z₁ shift theta speed shiftBound xStar hk close

/-- **O velocity pair**: two different non-serial ports of the site. -/
theorem slots_oVelocity {z₁ : PhasePoint d} {shift : Velocity d} {theta : AngularVariables d}
    (read : ∀ k, state.1 (M.portEdge (slotPort k)) = oPhases z₁ shift theta k)
    (cover : ∀ port, M.portAtom port = site → ∃ k, port = slotPort k)
    (serialPorts : ∀ k l, SerialSlots k l → M.SerialPortsAt (slotPort k) (slotPort l))
    {R delta : ℝ} (caps : ∀ edge, ‖(state.1 edge).2‖ ≤ R) {P₁ P₂ : M.Port}
    (at₁ : M.portAtom P₁ = site) (at₂ : M.portAtom P₂ = site) (different : P₁ ≠ P₂)
    (nonserial : ¬ M.SerialPortsAt P₁ P₂)
    (close : dist (state.1 (M.portEdge P₁)).2 (state.1 (M.portEdge P₂)).2 ≤ delta) :
    theta ∈ oVelocityEvent R z₁.2 delta := by
  obtain ⟨k₁, rfl⟩ := cover P₁ at₁
  obtain ⟨k₂, rfl⟩ := cover P₂ at₂
  have hk : k₁ ≠ k₂ := fun same => different (by rw [same])
  have slotsNonserial : ¬ SerialSlots k₁ k₂ :=
    fun serial => nonserial (serialPorts k₁ k₂ serial)
  have speed : ‖theta.2.2‖ ≤ R := by
    have cap := caps (M.portEdge (slotPort 1))
    rwa [read 1] at cap
  rw [read, read, dist_eq_norm] at close
  exact oPhases_velocity_mem z₁ shift theta speed hk slotsNonserial close

/-- **O position pair**: two different non-serial ports of the site. -/
theorem slots_oPositionPair {z₁ : PhasePoint d} {shift : Velocity d} {theta : AngularVariables d}
    (read : ∀ k, state.1 (M.portEdge (slotPort k)) = oPhases z₁ shift theta k)
    (cover : ∀ port, M.portAtom port = site → ∃ k, port = slotPort k)
    (serialPorts : ∀ k l, SerialSlots k l → M.SerialPortsAt (slotPort k) (slotPort l))
    {R h ε : ℝ} (shiftBound : ‖shift‖ ≤ ε) (caps : ∀ edge, ‖(state.1 edge).2‖ ≤ R)
    {P₁ P₂ : M.Port} (at₁ : M.portAtom P₁ = site) (at₂ : M.portAtom P₂ = site)
    (different : P₁ ≠ P₂) (nonserial : ¬ M.SerialPortsAt P₁ P₂)
    (close : dist (state.1 (M.portEdge P₁)).1 (state.1 (M.portEdge P₂)).1 ≤ h) :
    theta ∈ oPositionPairEvent R z₁.2 (h + ε) := by
  obtain ⟨k₁, rfl⟩ := cover P₁ at₁
  obtain ⟨k₂, rfl⟩ := cover P₂ at₂
  have hk : k₁ ≠ k₂ := fun same => different (by rw [same])
  have slotsNonserial : ¬ SerialSlots k₁ k₂ :=
    fun serial => nonserial (serialPorts k₁ k₂ serial)
  have speed : ‖theta.2.2‖ ≤ R := by
    have cap := caps (M.portEdge (slotPort 1))
    rwa [read 1] at cap
  rw [read, read, dist_eq_norm] at close
  exact oPhases_position_mem z₁ shift theta speed shiftBound hk slotsNonserial close

/-- **O external position**: a port of the site not serial with the fixed end. -/
theorem slots_oExternal {z₁ : PhasePoint d} {shift : Velocity d} {theta : AngularVariables d}
    (read : ∀ k, state.1 (M.portEdge (slotPort k)) = oPhases z₁ shift theta k)
    (cover : ∀ port, M.portAtom port = site → ∃ k, port = slotPort k)
    (serialPorts : ∀ k l, SerialSlots k l → M.SerialPortsAt (slotPort k) (slotPort l))
    {R h ε : ℝ} (shiftBound : ‖shift‖ ≤ ε) (caps : ∀ edge, ‖(state.1 edge).2‖ ≤ R)
    {P₁ : M.Port} (at₁ : M.portAtom P₁ = site) (notFixed : P₁ ≠ slotPort 0)
    (nonserial : ¬ M.SerialPortsAt P₁ (slotPort 0))
    (xStar : Position d) {E₂ : M.Edge} (external : (state.1 E₂).1 = xStar)
    (close : dist (state.1 (M.portEdge P₁)).1 (state.1 E₂).1 ≤ h) :
    theta ∈ oExternalEvent R z₁.2 (z₁.1 - xStar) (h + ε) := by
  obtain ⟨k₁, rfl⟩ := cover P₁ at₁
  have hk : k₁ ≠ 0 := fun same => notFixed (by rw [same])
  have slotsNonserial : ¬ SerialSlots k₁ 0 := fun serial => nonserial (serialPorts k₁ 0 serial)
  have speed : ‖theta.2.2‖ ≤ R := by
    have cap := caps (M.portEdge (slotPort 1))
    rwa [read 1] at cap
  rw [read, external, dist_eq_norm] at close
  exact oPhases_external_mem z₁ shift theta speed shiftBound xStar hk slotsNonserial close

end Abstract

/-! ## Parent events of the good `{3}` branches -/

section Events

variable {d : ℕ}

/-- The regular-contact support of the fold integrand, at every atom. -/
def regularSet (data : MoleculeData) (wf : data.WellFormed) (epsilon : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  {parent | ∀ atom,
    parent ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon}

/-- The speed cap of the fold support on every edge. -/
def speedCapSet (M : RawIncidence) (R : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  {parent | ∀ edge, ‖(parent.1 edge).2‖ ≤ R}

/-- Definition 9.4 `VelocitiesNear` at two ports: `|v_P₁ - v_P₂| ≤ δ`. -/
def velocityPairEvent (M : RawIncidence) (P₁ P₂ : M.Port) (delta : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  {parent | dist (parent.1 (M.portEdge P₁)).2 (parent.1 (M.portEdge P₂)).2 ≤ delta}

/-- Definition 9.4 `PositionsNear` at two ports: `|x_P₁ - x_P₂| ≤ h`. -/
def positionPairEvent (M : RawIncidence) (P₁ P₂ : M.Port) (h : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  {parent | dist (parent.1 (M.portEdge P₁)).1 (parent.1 (M.portEdge P₂)).1 ≤ h}

/-- Definition 9.4 `PositionsNear` at a port and an edge `E₂` of an earlier
component: `|x_P₁ - x_E₂| ≤ h`. -/
def externalPositionEvent (M : RawIncidence) (P₁ : M.Port) (E₂ : M.Edge) (h : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  {parent | dist (parent.1 (M.portEdge P₁)).1 (parent.1 E₂).1 ≤ h}

end Events

/-! ## The canonical C `{3}` chart -/

section CChart

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "Free" => generalCutOutputData data wf S true
local notation "Fixed" => generalCutOutputData data wf S false

/-- The contact shift of the C chart: `+ε ω` top-first, `-ε ω` bottom-last. -/
def cChartShift (geometry : ActualMixedNormalAngularPrefix.CGeometry data site) {d : ℕ}
    (epsilon : ℝ) (theta : AngularVariables d) : Velocity d :=
  match geometry with
  | Sum.inl _ => epsilon • (theta.2.1 : Velocity d)
  | Sum.inr _ => -(epsilon • (theta.2.1 : Velocity d))

theorem norm_cChartShift_le (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    {d : ℕ} {epsilon : ℝ} (he : 0 ≤ epsilon) (theta : AngularVariables d) :
    ‖cChartShift data site geometry epsilon theta‖ ≤ epsilon := by
  have unit : ‖epsilon • (theta.2.1 : Velocity d)‖ = epsilon := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg he, CollisionNormal.norm_coe, mul_one]
  cases geometry with
  | inl _ => exact unit.le
  | inr _ => exact (norm_neg _).trans unit |>.le

/-- The four chart slots of the C atom, decoded to ports of the parent molecule:
`0` the fixed end `e₁`, `1` the partner, `2`, `3` the ends serial with them. -/
def cSlotPort (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site) (k : Fin 4) :
    data.incidence.Port :=
  decodePort data wf site false (chartSlotPort (cChartPresentation data wf site full kind shape
    geometry) (cChartSide data site geometry) k)

/-- Every port of the site is a C chart slot. -/
theorem cSlotPort_cover (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site) :
    ∃ k, port = cSlotPort data wf site full kind shape geometry k := by
  obtain ⟨q, rfl⟩ := exists_decodePort_of_site data wf site port atSite
  obtain ⟨k, hk⟩ := exists_chartSlotPort
    (cChartPresentation data wf site full kind shape geometry)
    (cChartSide data site geometry) q
    (fixed_onlyAtom data wf site shape (cChartAtom data wf site shape geometry) _)
  exact ⟨k, by rw [cSlotPort, hk]⟩

/-- The fixed slot is the fixed end: a fixed-output port which is not a
fixed end decodes to a port different from slot `0`. -/
theorem decodePort_ne_cSlotPort_zero (full : data.IsFull)
    (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site) (q : (Fixed).incidence.Port)
    (notFixed : (Fixed).incidence.edgeForm ((Fixed).incidence.portEdge q) ≠ .nonemptyEnd .fixed) :
    decodePort data wf site false q ≠ cSlotPort data wf site full kind shape geometry 0 := by
  intro same
  have qSame := decodePort_injective data wf site false same
  apply notFixed
  rw [qSame]
  cases geometry with
  | inl first =>
      exact ((Fixed).incidence.mem_fixedEndEdges _).mp
        ((ActualTopCNativeGeometry.fixedShape data wf site full kind shape first.1 first.2
          (canonicalFamily wf) _ _).mpr rfl)
  | inr last =>
      exact ((Fixed).incidence.mem_fixedEndEdges _).mp
        ((fixedShape data wf site full kind shape last.1 last.2 (canonicalFamily wf) _ _).mpr rfl)

/-- **The C chart read on its own parent.** On a regular parent, the decoded
slots of the canonical C chart carry the C chart phases `cPhases`. -/
theorem canonicalChartParent_slot_read (full : data.IsFull)
    (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site) {d : ℕ} {epsilon : ℝ}
    (he : epsilon ≠ 0) (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (theta : AngularVariables d)
    (regular : canonicalChartParent data wf site full kind shape geometry epsilon free theta ∈
      regularSet data wf epsilon)
    (k : Fin 4) :
    (canonicalChartParent data wf site full kind shape geometry epsilon free theta).1
        (data.incidence.portEdge (cSlotPort data wf site full kind shape geometry k)) =
      cPhases (cChartAnchor data wf site full kind shape geometry free)
        (cChartShift data site geometry epsilon theta) theta k := by
  cases geometry with
  | inl first =>
      let atomT := (ActualTopCFixedState.nativeSchedule data wf site).atomAt
        ⟨0, by rw [fixed_one data wf site shape]; decide⟩
      let p := nativePresentations data wf site full kind shape (canonicalFamily wf) atomT
      let anchor := copiedTop data wf site full free
        (topChartFirst data wf site full kind shape first.1 first.2)
      let child := topChartChild data wf site full kind shape first.1 first.2 epsilon free theta
      have coordinates := topChartChild_coordinates data wf site full kind shape first.1 first.2
        epsilon free theta
      have incoming : p.incomingPhasePair child.1 = definition73SerialOutput .C epsilon
          (theta.1, (anchor, chartPartner .plus epsilon anchor theta)) := coordinates.1
      have outgoing : p.outgoingPhasePair child.1 =
          (anchor, chartPartner .plus epsilon anchor theta) := coordinates.2.1
      have anchorRead : child.1 (p.topEdgeAtSlot 0) = anchor := by
        rw [outgoing_slots] at outgoing
        exact congrArg Prod.fst outgoing
      have isFirst (edge : (Fixed).incidence.Edge)
          (member : edge ∈ (Fixed).incidence.fixedEndEdges) : edge = p.topEdgeAtSlot 0 :=
        (ActualTopCNativeGeometry.fixedShape data wf site full kind shape first.1 first.2
          (canonicalFamily wf) atomT edge).mp member
      have copied : ∀ f : Definition73FixedEdge (Fixed).incidence,
          child.1 f.val = copiedBoundary data wf S full d free f := by
        intro f
        have same : f = ⟨p.topEdgeAtSlot 0, (ActualTopCNativeGeometry.fixedShape data wf site full
            kind shape first.1 first.2 (canonicalFamily wf) atomT _).mpr rfl⟩ :=
          Subtype.ext (isFirst f.val f.property)
        rw [same]
        exact anchorRead
      have port := fixed_port_phase data wf site full epsilon free child copied regular
        (chartSlotPort p .top k)
      have slot := chartSlotPort_phase p child .top .C .plus epsilon anchor theta outgoing
        incoming k
      rw [chartPhase_C_plus he] at slot
      exact port.trans slot
  | inr last =>
      let atomB := (ActualNormalCNativeSource.nativeSchedule data wf site).atomAt
        (Fin.cast (fixed_one data wf site shape).symm (0 : Fin 1))
      let p := nativePresentations data wf site full kind shape (canonicalFamily wf) atomB
      let anchor := copiedBottom data wf site full free
        (bottomChartFirst data wf site full kind shape last.1 last.2)
      let child := bottomChartChild data wf site full kind shape last.1 last.2 epsilon free theta
      have coordinates := bottomChartChild_coordinates data wf site full kind shape last.1 last.2
        epsilon free theta
      have incoming : p.incomingPhasePair child.1 =
          (anchor, chartPartner .minus epsilon anchor theta) := coordinates.1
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
      have isFirst (edge : (Fixed).incidence.Edge)
          (member : edge ∈ (Fixed).incidence.fixedEndEdges) : edge = p.bottomEdgeAtSlot 0 :=
        (fixedShape data wf site full kind shape last.1 last.2 (canonicalFamily wf) atomB
          edge).mp member
      have copied : ∀ f : Definition73FixedEdge (Fixed).incidence,
          child.1 f.val = copiedBoundary data wf S full d free f := by
        intro f
        have same : f = ⟨p.bottomEdgeAtSlot 0, (fixedShape data wf site full kind shape last.1
            last.2 (canonicalFamily wf) atomB _).mpr rfl⟩ :=
          Subtype.ext (isFirst f.val f.property)
        rw [same]
        exact anchorRead
      have port := fixed_port_phase data wf site full epsilon free child copied regular
        (chartSlotPort p .bottom k)
      have slot := chartSlotPort_phase p child .bottom .C .minus epsilon anchor theta incoming
        outgoing k
      rw [chartPhase_C_minus he] at slot
      exact port.trans slot

end CChart

/-! ## The (9.78) gain of the good `{3}` branches at the canonical C step -/

section CMass

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "Free" => generalCutOutputData data wf S true
local notation "Fixed" => generalCutOutputData data wf S false

/-- The chart parent reads a decoded free-remainder port from the free state. -/
theorem canonicalChartParent_free_read (full : data.IsFull)
    (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site) {d : ℕ} (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (theta : AngularVariables d)
    (regular : canonicalChartParent data wf site full kind shape geometry epsilon free theta ∈
      regularSet data wf epsilon)
    (q : (Free).incidence.Port) :
    (canonicalChartParent data wf site full kind shape geometry epsilon free theta).1
        (data.incidence.portEdge (decodePort data wf site true q)) =
      free.1 ((Free).incidence.portEdge q) := by
  cases geometry with
  | inl first =>
      exact free_port_phase data wf site full epsilon free
        (topChartChild data wf site full kind shape first.1 first.2 epsilon free theta) regular q
  | inr last =>
      exact free_port_phase data wf site full epsilon free
        (bottomChartChild data wf site full kind shape last.1 last.2 epsilon free theta) regular q

/-- **C atom, end-pair velocity branch** (Definition 9.4(3a)(ii),
`VelocitiesNear` at two different ports `P₁ ≠ P₂` of the site). The event
mass of the canonical C step is at most `C ε^υ |log ε|^K (b - a)`. -/
theorem canonicalEventMass_velocityPair_le {d : ℕ} (hd : 2 ≤ d) (full : data.IsFull)
    (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site) {Cv : ℝ} (hCv : 0 ≤ Cv)
    {epsilon : ℝ} (he : 0 < epsilon) (heq : epsilon ≤ 1 / 4) {gamma : ℝ}
    (hgamma : 0 ≤ gamma) (a b : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    {P₁ P₂ : data.incidence.Port} (at₁ : data.incidence.portAtom P₁ = site)
    (at₂ : data.incidence.portAtom P₂ = site) (different : P₁ ≠ P₂) :
    canonicalEventMass data wf site full kind shape geometry epsilon free
        (regularSet data wf epsilon ∩ speedCapSet data.incidence (|Real.log epsilon| ^ Cv) ∩
          velocityPairEvent data.incidence P₁ P₂ (RawIncidence.farThreshold d epsilon))
        gamma a b ≤
      ENNReal.ofReal (goodThreeConstant d * epsilon ^ RawIncidence.upsilon d *
        |Real.log epsilon| ^ goodThreeLogExponent d Cv) * volume (Set.Ioo a b) := by
  have subset : canonicalChartPreimage data wf site full kind shape geometry epsilon free
      (regularSet data wf epsilon ∩ speedCapSet data.incidence (|Real.log epsilon| ^ Cv) ∩
        velocityPairEvent data.incidence P₁ P₂ (RawIncidence.farThreshold d epsilon)) ⊆
      cVelocityEvent (|Real.log epsilon| ^ Cv)
        (cChartAnchor data wf site full kind shape geometry free).2
        (RawIncidence.farThreshold d epsilon) := by
    rintro theta ⟨⟨regular, caps⟩, close⟩
    exact slots_cVelocity _ site (cSlotPort data wf site full kind shape geometry)
      (canonicalChartParent_slot_read data wf site full kind shape geometry he.ne' free theta
        regular)
      (cSlotPort_cover data wf site full kind shape geometry) caps at₁ at₂ different close
  change chartMass _ gamma a b ≤ _
  exact (chartMass_mono subset gamma a b).trans
    (chartMass_cVelocityEvent_window_rate hd hgamma hCv he heq a b _)

/-- **C atom, end-pair position branch** (Definition 9.4(3a)(ii),
`PositionsNear` at two different ports of the site). -/
theorem canonicalEventMass_positionPair_le {d : ℕ} (hd : 2 ≤ d) (full : data.IsFull)
    (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site) {Cv : ℝ} (hCv : 0 ≤ Cv)
    {epsilon : ℝ} (he : 0 < epsilon) (heq : epsilon ≤ 1 / 4) {gamma : ℝ}
    (hgamma : 0 ≤ gamma) (a b : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    {P₁ P₂ : data.incidence.Port} (at₁ : data.incidence.portAtom P₁ = site)
    (at₂ : data.incidence.portAtom P₂ = site) (different : P₁ ≠ P₂) :
    canonicalEventMass data wf site full kind shape geometry epsilon free
        (regularSet data wf epsilon ∩ speedCapSet data.incidence (|Real.log epsilon| ^ Cv) ∩
          positionPairEvent data.incidence P₁ P₂ (RawIncidence.nearThreshold d epsilon))
        gamma a b ≤
      goodThreeRate d Cv epsilon a b := by
  have subset : canonicalChartPreimage data wf site full kind shape geometry epsilon free
      (regularSet data wf epsilon ∩ speedCapSet data.incidence (|Real.log epsilon| ^ Cv) ∩
        positionPairEvent data.incidence P₁ P₂ (RawIncidence.nearThreshold d epsilon)) ⊆
      cPositionPairEvent (|Real.log epsilon| ^ Cv)
        (cChartAnchor data wf site full kind shape geometry free).2
        (RawIncidence.nearThreshold d epsilon + epsilon) := by
    rintro theta ⟨⟨regular, caps⟩, close⟩
    exact slots_cPositionPair _ site (cSlotPort data wf site full kind shape geometry)
      (canonicalChartParent_slot_read data wf site full kind shape geometry he.ne' free theta
        regular)
      (cSlotPort_cover data wf site full kind shape geometry)
      (norm_cChartShift_le data site geometry he.le theta) caps at₁ at₂ different close
  change chartMass _ gamma a b ≤ _
  exact (chartMass_mono subset gamma a b).trans
    (chartMass_cPositionPairEvent_rate hd hgamma hCv he heq a b _)

/-- **C atom, external position branch** (Definition 9.4(3a)(i),
`PositionsNear` at a port `P₁ ≠ e₁` of the site and the decoded port of an
earlier live port in the free remainder). -/
theorem canonicalEventMass_external_le {d : ℕ} (hd : 2 ≤ d) (full : data.IsFull)
    (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site) {Cv : ℝ} (hCv : 0 ≤ Cv)
    {epsilon : ℝ} (he : 0 < epsilon) (heq : epsilon ≤ 1 / 4) {gamma : ℝ}
    (hgamma : 0 ≤ gamma) (a b : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    {P₁ : data.incidence.Port} (at₁ : data.incidence.portAtom P₁ = site)
    (notFixed : P₁ ≠ cSlotPort data wf site full kind shape geometry 0)
    (q₂ : (Free).incidence.Port) :
    canonicalEventMass data wf site full kind shape geometry epsilon free
        (regularSet data wf epsilon ∩ speedCapSet data.incidence (|Real.log epsilon| ^ Cv) ∩
          externalPositionEvent data.incidence P₁
            (data.incidence.portEdge (decodePort data wf site true q₂))
            (RawIncidence.nearThreshold d epsilon)) gamma a b ≤
      goodThreeRate d Cv epsilon a b := by
  set z₁ := cChartAnchor data wf site full kind shape geometry free
  set xStar := (free.1 ((Free).incidence.portEdge q₂)).1
  have subset : canonicalChartPreimage data wf site full kind shape geometry epsilon free
      (regularSet data wf epsilon ∩ speedCapSet data.incidence (|Real.log epsilon| ^ Cv) ∩
        externalPositionEvent data.incidence P₁
          (data.incidence.portEdge (decodePort data wf site true q₂))
          (RawIncidence.nearThreshold d epsilon)) ⊆
      cExternalEvent (|Real.log epsilon| ^ Cv) z₁.2 (z₁.1 - xStar)
        (RawIncidence.nearThreshold d epsilon + epsilon) := by
    rintro theta ⟨⟨regular, caps⟩, close⟩
    exact slots_cExternal _ site (cSlotPort data wf site full kind shape geometry)
      (canonicalChartParent_slot_read data wf site full kind shape geometry he.ne' free theta
        regular)
      (cSlotPort_cover data wf site full kind shape geometry)
      (norm_cChartShift_le data site geometry he.le theta) caps at₁ notFixed xStar
      (congrArg Prod.fst (canonicalChartParent_free_read data wf site full kind shape geometry
        epsilon free theta regular q₂)) close
  change chartMass _ gamma a b ≤ _
  exact (chartMass_mono subset gamma a b).trans
    (chartMass_cExternalEvent_rate hd hgamma hCv he heq a b _ _)

end CMass

/-! ## The normal O `{3}` chart -/

section OChart

open Section92ActualThirtyThreeAFoldEventO
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "wf" => deletion.sourceWellFormed
local notation "S" => (Finset.univ.erase deletion.site.atom)
local notation "A" => generalCutOutputData source wf S true
local notation "B" => generalCutOutputData source wf S false
local notation "bwf" => generalCutOutputData_wellFormed source wf S false

/-- The four chart slots of the O atom, decoded to ports of the parent molecule:
`0` the fixed end, `1` the partner, `2`, `3` the ends serial with them. -/
def oSlotPort (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ) (k : Fin 4) :
    source.incidence.Port :=
  decodePort source wf deletion.site.atom false
    (chartSlotPort (normalThreePresentations deletion full shape
      (normalThreeAtom deletion full shape)) (normalThreeSide deletion full shape) k)

theorem oSlotPort_cover (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (port : source.incidence.Port) (atSite : source.incidence.portAtom port = deletion.site.atom) :
    ∃ k, port = oSlotPort deletion full shape k := by
  obtain ⟨q, rfl⟩ := exists_decodePort_of_site source wf deletion.site.atom port atSite
  obtain ⟨k, hk⟩ := exists_chartSlotPort (normalThreePresentations deletion full shape
      (normalThreeAtom deletion full shape)) (normalThreeSide deletion full shape) q
    ((normalThree_facts deletion full shape).2.1 _)
  exact ⟨k, by rw [oSlotPort, hk]⟩

theorem oSlotPort_serial (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ) (k l : Fin 4)
    (serial : SerialSlots k l) :
    source.incidence.SerialPortsAt (oSlotPort deletion full shape k)
      (oSlotPort deletion full shape l) := by
  obtain ⟨sides, lines⟩ := chartSlotPort_serial (normalThreePresentations deletion full shape
    (normalThreeAtom deletion full shape)) (normalThreeSide deletion full shape) serial
  exact decodePort_serial source wf deletion.site.atom _ _ sides lines

/-- The fixed slot is the fixed end. -/
theorem decodePort_ne_oSlotPort_zero (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ) (q : (B).incidence.Port)
    (notFixed : (B).incidence.edgeForm ((B).incidence.portEdge q) ≠ .nonemptyEnd .fixed) :
    decodePort source wf deletion.site.atom false q ≠ oSlotPort deletion full shape 0 := by
  have facts := normalThree_facts deletion full shape
  intro same
  have qSame := decodePort_injective source wf deletion.site.atom false same
  apply notFixed
  rw [qSame]
  cases hside : normalThreeSide deletion full shape with
  | bottom =>
      have fixedMem := (facts.2.2.2.2.2.1 hside _).mpr rfl
      simp only [chartSlotPort, Matrix.cons_val_zero]
      exact ((B).incidence.mem_fixedEndEdges _).mp fixedMem
  | top =>
      have fixedMem := (facts.2.2.2.2.2.2 hside _).mpr rfl
      simp only [chartSlotPort, Matrix.cons_val_zero]
      exact ((B).incidence.mem_fixedEndEdges _).mp fixedMem

/-- **The O chart read on its own parent.** On a regular parent, the decoded
slots of the normal O chart carry the O chart phases `oPhases` around the
copied fixed end. -/
theorem normalThreeChartParent_slot_read (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ) {d : ℕ} (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    (fixedEdge : (B).incidence.Edge) (fixedMem : fixedEdge ∈ (B).incidence.fixedEndEdges)
    (theta : AngularVariables d)
    (regular : normalThreeChartParent deletion full shape epsilon free theta ∈
      regularSet source wf epsilon)
    (k : Fin 4) :
    (normalThreeChartParent deletion full shape epsilon free theta).1
        (source.incidence.portEdge (oSlotPort deletion full shape k)) =
      oPhases (copiedBoundary source wf S full d free ⟨fixedEdge, fixedMem⟩)
        (-(epsilon • (theta.2.1 : Velocity d))) theta k := by
  have facts := normalThree_facts deletion full shape
  let pB := normalThreePresentations deletion full shape
  let atomN := normalThreeAtom deletion full shape
  let P := pB atomN
  let copied := copiedBoundary source wf S full d free
  let z₁ := copied ⟨fixedEdge, fixedMem⟩
  let child := normalThreeChartChild deletion full shape epsilon free theta
  have chartFacts : sidePair P (normalThreeSide deletion full shape) child.1 =
        (z₁, chartPartner .minus epsilon z₁ theta) ∧
      sidePair P (oppositeSide (normalThreeSide deletion full shape)) child.1 =
        definition73SerialOutput .O epsilon
          (theta.1, (z₁, chartPartner .minus epsilon z₁ theta)) ∧
      (∀ f : Definition73FixedEdge (B).incidence, child.1 f.val = copied f) := by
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
        obtain ⟨incoming, outgoing, -⟩ := coordinates
        rw [anchor] at incoming outgoing
        rw [facts.2.2.1] at outgoing
        have anchorRead : child.1 (P.bottomEdgeAtSlot 0) = z₁ := by
          rw [incoming_slots] at incoming
          exact congrArg Prod.fst incoming
        refine ⟨incoming, outgoing, ?_⟩
        intro f
        have fSame : f = ⟨P.bottomEdgeAtSlot 0, (facts.2.2.2.2.2.1 hside _).mpr rfl⟩ :=
          Subtype.ext (isFirst f.val f.property)
        have zSame :
            z₁ = copied ⟨P.bottomEdgeAtSlot 0, (facts.2.2.2.2.2.1 hside _).mpr rfl⟩ := by
          have edgeSame : (⟨fixedEdge, fixedMem⟩ : Definition73FixedEdge (B).incidence) =
              ⟨P.bottomEdgeAtSlot 0, (facts.2.2.2.2.2.1 hside _).mpr rfl⟩ :=
            Subtype.ext (isFirst fixedEdge fixedMem)
          exact congrArg copied edgeSame
        rw [fSame, ← zSame]
        exact anchorRead
    | top =>
        have isFirst (edge : (B).incidence.Edge) (member : edge ∈ (B).incidence.fixedEndEdges) :
            edge = P.topEdgeAtSlot 0 := (facts.2.2.2.2.2.2 hside edge).mp member
        have same : child = topChartO (canonicalSchedule bwf) (bwf).linePathWellFormed pB facts.1
            (fun edge : FixedTopEdge (B).incidence => copied ⟨edge.1.val, edge.property⟩)
            (normalThreeTopFirst deletion full shape hside) epsilon theta :=
          normalThreeChartChild_of_top deletion full shape epsilon free hside theta
        have coordinates := topChartO_coordinates (canonicalSchedule bwf) (bwf).linePathWellFormed
          pB facts.1
          (fun edge : FixedTopEdge (B).incidence => copied ⟨edge.1.val, edge.property⟩)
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
        obtain ⟨outgoing, -, incoming⟩ := coordinates
        rw [anchor] at incoming outgoing
        have anchorRead : child.1 (P.topEdgeAtSlot 0) = z₁ := by
          rw [outgoing_slots] at outgoing
          exact congrArg Prod.fst outgoing
        refine ⟨outgoing, incoming, ?_⟩
        intro f
        have fSame : f = ⟨P.topEdgeAtSlot 0, (facts.2.2.2.2.2.2 hside _).mpr rfl⟩ :=
          Subtype.ext (isFirst f.val f.property)
        have zSame :
            z₁ = copied ⟨P.topEdgeAtSlot 0, (facts.2.2.2.2.2.2 hside _).mpr rfl⟩ := by
          have edgeSame : (⟨fixedEdge, fixedMem⟩ : Definition73FixedEdge (B).incidence) =
              ⟨P.topEdgeAtSlot 0, (facts.2.2.2.2.2.2 hside _).mpr rfl⟩ :=
            Subtype.ext (isFirst fixedEdge fixedMem)
          exact congrArg copied edgeSame
        rw [fSame, ← zSame]
        exact anchorRead
  obtain ⟨fixedPair, otherPair, copiedChild⟩ := chartFacts
  have port := fixed_port_phase source wf deletion.site.atom full epsilon free child copiedChild
    regular (chartSlotPort P (normalThreeSide deletion full shape) k)
  have slot := chartSlotPort_phase P child (normalThreeSide deletion full shape) .O .minus epsilon
    z₁ theta fixedPair otherPair k
  rw [chartPhase_O_minus] at slot
  exact port.trans slot

/-- The O chart parent reads a decoded free-remainder port from the free state. -/
theorem normalThreeChartParent_free_read (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ) {d : ℕ} (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    (theta : AngularVariables d)
    (regular : normalThreeChartParent deletion full shape epsilon free theta ∈
      regularSet source wf epsilon)
    (q : (A).incidence.Port) :
    (normalThreeChartParent deletion full shape epsilon free theta).1
        (source.incidence.portEdge (decodePort source wf deletion.site.atom true q)) =
      free.1 ((A).incidence.portEdge q) :=
  free_port_phase source wf deletion.site.atom full epsilon free
    (normalThreeChartChild deletion full shape epsilon free theta) regular q

/-- A fixed end of the O fixed output. -/
theorem exists_fixedEdge (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ) :
    ∃ fixedEdge : (B).incidence.Edge, fixedEdge ∈ (B).incidence.fixedEndEdges := by
  have facts := normalThree_facts deletion full shape
  cases hside : normalThreeSide deletion full shape with
  | bottom => exact ⟨_, (facts.2.2.2.2.2.1 hside _).mpr rfl⟩
  | top => exact ⟨_, (facts.2.2.2.2.2.2 hside _).mpr rfl⟩

/-- **O atom, non-serial end-pair velocity branch** (Definition 9.4(3a)(ii)--(iii)). -/
theorem normalThreeEventMass_velocityPair_le (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ) {d : ℕ} (hd : 2 ≤ d)
    {Cv : ℝ} (hCv : 0 ≤ Cv) {epsilon : ℝ} (he : 0 < epsilon) (heq : epsilon ≤ 1 / 4)
    {gamma : ℝ} (hgamma : 0 ≤ gamma) (a b : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    {P₁ P₂ : source.incidence.Port}
    (at₁ : source.incidence.portAtom P₁ = deletion.site.atom)
    (at₂ : source.incidence.portAtom P₂ = deletion.site.atom) (different : P₁ ≠ P₂)
    (nonserial : ¬ source.incidence.SerialPortsAt P₁ P₂) :
    normalThreeEventMass deletion full shape epsilon free
        (regularSet source wf epsilon ∩ speedCapSet source.incidence (|Real.log epsilon| ^ Cv) ∩
          velocityPairEvent source.incidence P₁ P₂ (RawIncidence.farThreshold d epsilon))
        gamma a b ≤
      ENNReal.ofReal (goodThreeConstant d * epsilon ^ RawIncidence.upsilon d *
        |Real.log epsilon| ^ goodThreeLogExponent d Cv) * volume (Set.Ioo a b) := by
  obtain ⟨fixedEdge, fixedMem⟩ := exists_fixedEdge deletion full shape
  have subset : normalThreeChartPreimage deletion full shape epsilon free
      (regularSet source wf epsilon ∩ speedCapSet source.incidence (|Real.log epsilon| ^ Cv) ∩
        velocityPairEvent source.incidence P₁ P₂ (RawIncidence.farThreshold d epsilon)) ⊆
      oVelocityEvent (|Real.log epsilon| ^ Cv)
        (copiedBoundary source wf S full d free ⟨fixedEdge, fixedMem⟩).2
        (RawIncidence.farThreshold d epsilon) := by
    rintro theta ⟨⟨regular, caps⟩, close⟩
    exact slots_oVelocity _ deletion.site.atom (oSlotPort deletion full shape)
      (normalThreeChartParent_slot_read deletion full shape epsilon free fixedEdge fixedMem theta
        regular)
      (oSlotPort_cover deletion full shape) (oSlotPort_serial deletion full shape) caps at₁ at₂
      different nonserial close
  change chartMass _ gamma a b ≤ _
  exact (chartMass_mono subset gamma a b).trans
    (chartMass_oVelocityEvent_window_rate hd hgamma hCv he heq a b _)

/-- **O atom, non-serial end-pair position branch** (Definition 9.4(3a)(ii)--(iii)). -/
theorem normalThreeEventMass_positionPair_le (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ) {d : ℕ} (hd : 2 ≤ d)
    {Cv : ℝ} (hCv : 0 ≤ Cv) {epsilon : ℝ} (he : 0 < epsilon) (heq : epsilon ≤ 1 / 4)
    {gamma : ℝ} (hgamma : 0 ≤ gamma) (a b : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    {P₁ P₂ : source.incidence.Port}
    (at₁ : source.incidence.portAtom P₁ = deletion.site.atom)
    (at₂ : source.incidence.portAtom P₂ = deletion.site.atom) (different : P₁ ≠ P₂)
    (nonserial : ¬ source.incidence.SerialPortsAt P₁ P₂) :
    normalThreeEventMass deletion full shape epsilon free
        (regularSet source wf epsilon ∩ speedCapSet source.incidence (|Real.log epsilon| ^ Cv) ∩
          positionPairEvent source.incidence P₁ P₂ (RawIncidence.nearThreshold d epsilon))
        gamma a b ≤
      goodThreeRate d Cv epsilon a b := by
  obtain ⟨fixedEdge, fixedMem⟩ := exists_fixedEdge deletion full shape
  have shiftBound : ∀ theta : AngularVariables d,
      ‖-(epsilon • (theta.2.1 : Velocity d))‖ ≤ epsilon := fun theta => by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos he, CollisionNormal.norm_coe, mul_one]
  have subset : normalThreeChartPreimage deletion full shape epsilon free
      (regularSet source wf epsilon ∩ speedCapSet source.incidence (|Real.log epsilon| ^ Cv) ∩
        positionPairEvent source.incidence P₁ P₂ (RawIncidence.nearThreshold d epsilon)) ⊆
      oPositionPairEvent (|Real.log epsilon| ^ Cv)
        (copiedBoundary source wf S full d free ⟨fixedEdge, fixedMem⟩).2
        (RawIncidence.nearThreshold d epsilon + epsilon) := by
    rintro theta ⟨⟨regular, caps⟩, close⟩
    exact slots_oPositionPair _ deletion.site.atom (oSlotPort deletion full shape)
      (normalThreeChartParent_slot_read deletion full shape epsilon free fixedEdge fixedMem theta
        regular)
      (oSlotPort_cover deletion full shape) (oSlotPort_serial deletion full shape)
      (shiftBound theta) caps at₁ at₂ different nonserial close
  change chartMass _ gamma a b ≤ _
  exact (chartMass_mono subset gamma a b).trans
    (chartMass_oPositionPairEvent_rate hd hgamma hCv he heq a b _)

/-- **O atom, external position branch** (Definition 9.4(3a)(i), (iii): a port
`P₁ ≠ e₁` of the site not serial with `e₁`, and the decoded port of an earlier
live port in the free remainder). -/
theorem normalThreeEventMass_external_le (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ) {d : ℕ} (hd : 2 ≤ d)
    {Cv : ℝ} (hCv : 0 ≤ Cv) {epsilon : ℝ} (he : 0 < epsilon) (heq : epsilon ≤ 1 / 4)
    {gamma : ℝ} (hgamma : 0 ≤ gamma) (a b : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    {P₁ : source.incidence.Port} (at₁ : source.incidence.portAtom P₁ = deletion.site.atom)
    (notFixed : P₁ ≠ oSlotPort deletion full shape 0)
    (nonserial : ¬ source.incidence.SerialPortsAt P₁ (oSlotPort deletion full shape 0))
    (q₂ : (A).incidence.Port) :
    normalThreeEventMass deletion full shape epsilon free
        (regularSet source wf epsilon ∩ speedCapSet source.incidence (|Real.log epsilon| ^ Cv) ∩
          externalPositionEvent source.incidence P₁
            (source.incidence.portEdge (decodePort source wf deletion.site.atom true q₂))
            (RawIncidence.nearThreshold d epsilon)) gamma a b ≤
      goodThreeRate d Cv epsilon a b := by
  obtain ⟨fixedEdge, fixedMem⟩ := exists_fixedEdge deletion full shape
  set z₁ := copiedBoundary source wf S full d free ⟨fixedEdge, fixedMem⟩
  set xStar := (free.1 ((A).incidence.portEdge q₂)).1
  have shiftBound : ∀ theta : AngularVariables d,
      ‖-(epsilon • (theta.2.1 : Velocity d))‖ ≤ epsilon := fun theta => by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos he, CollisionNormal.norm_coe, mul_one]
  have subset : normalThreeChartPreimage deletion full shape epsilon free
      (regularSet source wf epsilon ∩ speedCapSet source.incidence (|Real.log epsilon| ^ Cv) ∩
        externalPositionEvent source.incidence P₁
          (source.incidence.portEdge (decodePort source wf deletion.site.atom true q₂))
          (RawIncidence.nearThreshold d epsilon)) ⊆
      oExternalEvent (|Real.log epsilon| ^ Cv) z₁.2 (z₁.1 - xStar)
        (RawIncidence.nearThreshold d epsilon + epsilon) := by
    rintro theta ⟨⟨regular, caps⟩, close⟩
    exact slots_oExternal _ deletion.site.atom (oSlotPort deletion full shape)
      (normalThreeChartParent_slot_read deletion full shape epsilon free fixedEdge fixedMem theta
        regular)
      (oSlotPort_cover deletion full shape) (oSlotPort_serial deletion full shape)
      (shiftBound theta) caps at₁ notFixed nonserial xStar
      (congrArg Prod.fst (normalThreeChartParent_free_read deletion full shape epsilon free theta
        regular q₂)) close
  change chartMass _ gamma a b ≤ _
  exact (chartMass_mono subset gamma a b).trans
    (chartMass_oExternalEvent_rate hd hgamma hCv he heq a b _ _)

end OChart

/-! ## The initial-link branches on regular-contact states -/

/-- **Initial-link branches** `(e, e') ∈ L` and `(ei, ej) ∈ L` of Definition
9.4(3a) (`LinksEdges`, read through maximal ov-segments): on a regular-contact
state the factor (3.9) of the link between the bottom ends `b`, `b'` of the
ov-segments of `E₁`, `E₂` is at most the indicator of the position event
`|x_E₁ - x_E₂| ≤ ε^(1-υ)` plus `ε^υ` (Proposition 9.2(3)--(4), remark (ii)
before (9.78)). With `E₁, E₂` the edges of two ports of the site, resp. of a
port of the site and an earlier live port, the event is `positionPairEvent`,
resp. `externalPositionEvent`, bounded above; the far part costs `ε^υ` times
the normal step. -/
theorem linkFactor_le_positionEvent_add_far (convention : InitialLinkBoundaryConvention)
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1) {M : RawIncidence}
    (path : M.LinePathWellFormed) (presentations : M.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    {E₁ E₂ b b' : M.Edge} (same₁ : M.SameMaximalOvSegment E₁ b)
    (same₂ : M.SameMaximalOvSegment E₂ b') :
    ENNReal.ofReal (initialLinkDistanceFactor convention d epsilon
        (dist (state.1 b).1 (state.1 b').1)) ≤
      {z : Definition73AllEdgeRealAssociatedVariables d M |
          dist (z.1 E₁).1 (z.1 E₂).1 ≤ RawIncidence.nearThreshold d epsilon}.indicator 1
          state +
        ENNReal.ofReal (RawIncidence.farThreshold d epsilon) := by
  have first := path.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment presentations
    epsilon state regular same₁
  have second := path.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment presentations
    epsilon state regular same₂
  rw [← first, ← second]
  refine (initialLinkFactor_ofReal_le_near_add_far convention d he heOne _).trans
    (add_le_add (le_of_eq ?_) le_rfl)
  by_cases close : dist (state.1 E₁).1 (state.1 E₂).1 ≤ RawIncidence.nearThreshold d epsilon
  · rw [Set.indicator_of_mem (show dist (state.1 E₁).1 (state.1 E₂).1 ∈
      Set.Iic (RawIncidence.nearThreshold d epsilon) from close),
      Set.indicator_of_mem (show state ∈ {z : Definition73AllEdgeRealAssociatedVariables d M |
        dist (z.1 E₁).1 (z.1 E₂).1 ≤ RawIncidence.nearThreshold d epsilon} from close)]
    rfl
  · rw [Set.indicator_of_notMem (show dist (state.1 E₁).1 (state.1 E₂).1 ∉
      Set.Iic (RawIncidence.nearThreshold d epsilon) from close),
      Set.indicator_of_notMem (show state ∉ {z : Definition73AllEdgeRealAssociatedVariables d M |
        dist (z.1 E₁).1 (z.1 E₂).1 ≤ RawIncidence.nearThreshold d epsilon} from close)]

end

end Boltzmann.Estimates.Section92ActualGoodThreeEventParent
