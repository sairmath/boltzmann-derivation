module

public import Boltzmann.Estimates.Section92ActualPrefixClockSupportB
public import Boltzmann.Estimates.Section92ActualPrefixPortIdentificationB
public import Boltzmann.Estimates.Section92ActualEventDispatchB

/-!
# The `{3}` node of a good `{33A}` component on the extended fold

Locked arXiv:2408.07818v3: Definition 8.11(4) (printed p. 70), Definition
9.4(3b), (9.47) (p. 83), Proposition 9.3(1), (9.22) and (9.25)–(9.29)
(pp. 78–79), Definition 7.3 with (7.5) (pp. 64–65), the fold (9.74)–(9.80)
with the local bounds (9.78) (pp. 88–89).

A good `{33A}` component `X = {m, n}` is refined into the `{3}` block `{m}`
and the `{2}` block `{n}`; the fold peels `{n}` and then `{m}`. At the node
of `m` the support of the prefix lift lies in the node event
`farEvent ∪ nearEvent` of `Section92ActualThirtyThreeANodeCost`, and the node
transfers with the `{33A}` cost (`thirtyThreeA_event_transferB`).

Everything is read at ONE restriction state `z` of the leaf (the prefix lift
at the node of `m` is the prefix reading of a regular restriction state with
physical clocks, `covered_speed_gaussian_actual_prefix_restriction_clockB`):

* the line contact (9.3) of the `{2}` atom `n` is the regular contact of `z`
  at `n` between the lane of its fixed end `f_n` and the lane of its bond to
  `m` (`lines_meet_of_different_lanes`); the two lanes differ by Definition
  8.11(1) for the remainder `X.remainder {m}`;
* the bond `e₀` of the node's chart is the remainder port of the bond of `m`
  (on the maximal segment of the bond at `n`); the line `e₇` is a free-output
  port of the node on the maximal segment of `f_n` (that segment is broken,
  so it reaches an earlier component); the fixed end `e₁` of the node's chart
  lies on the maximal segment of the fixed end `f_m` of `m`; on the regular
  state `z` all edges of one maximal segment carry the same phase;
* the alternatives (9.22)/(9.47) and the near window of distinct layers are
  the Definition 9.4(3b) condition of the restriction;
* the bond of `m` lies on an unbroken segment, so it is neither the fixed slot
  of the node's chart nor serial with it: a chart slot (C), a legal slot (O).

Result: `thirtyThreeATransfersB_derived`, the named input
`ThirtyThreeATransfersB` of `Section92ActualEventDispatchB`, under the
numerical condition `ε ≤ tubeThreshold d (max 1 ℓ_hi · τ)` of the tube
estimate.

Nonclaims: no other block kind, no rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualThirtyThreeATransferB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open RawIncidence RawIncidence.CutComponent
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2
open Section92ActualEventFoldB Section92ActualEventTransfersB
open Section92ActualPrefixBlockReaderB Section92ActualGoodThreeTransfersB
open Section92ActualGoodThreeEventParent Section92ActualEventDispatchB
open Section92ActualGoodThreeEventChart (SerialSlots)
open Section92ActualPrefixPortIdentificationB Section92ActualPrefixClockSupportB
open Section92ActualThirtyThreeAFoldSupport (LinesMeet regular_lines_meet linesMeet_comm
  slotEdge near_clock_of_distinct_layers)
open Section92ActualThirtyThreeANodeCost (farEvent nearEvent farPairs chartSlotEdge
  cChartPresentation cChartSide cChartAtom output_caps)
open Section92ActualThirtyThreeATubeVolume (BondSlot tubeThreshold)
open scoped ENNReal

noncomputable section

/-! ## The shape of a `{33A}` component -/

section Shape

variable {M : RawIncidence}

theorem thirtyThreeA_atoms_card {X : M.CutComponent} (pair : X.IsThirtyThreeA) :
    X.atoms.card = 2 := by
  obtain ⟨different, atoms, -⟩ := thirtyThreeA_spec pair
  rw [atoms, Finset.card_pair different]

theorem not_isThree_of_thirtyThreeA {X : M.CutComponent} (pair : X.IsThirtyThreeA) :
    ¬ X.IsThree := by
  rintro ⟨a, atoms, -⟩
  have card := thirtyThreeA_atoms_card pair
  rw [atoms, Finset.card_singleton] at card
  omega

theorem not_isFour_of_thirtyThreeA {X : M.CutComponent} (pair : X.IsThirtyThreeA) :
    ¬ X.IsFour := by
  rintro ⟨a, atoms, -⟩
  have card := thirtyThreeA_atoms_card pair
  rw [atoms, Finset.card_singleton] at card
  omega

theorem not_isFortyFour_of_thirtyThreeA {X : M.CutComponent} (pair : X.IsThirtyThreeA) :
    ¬ X.IsFortyFour := by
  rintro ⟨m, n, -, atoms, -, degreeM, -⟩
  obtain ⟨m', n', -, atoms', -, degreeM', degreeN'⟩ := pair.1
  have member : m ∈ X.atoms := by rw [atoms]; exact Finset.mem_insert_self _ _
  rw [atoms', Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with same | same <;> subst same <;> omega

/-- The goodness of a `{33A}` component is Definition 9.4(3b). -/
theorem isGoodThirtyThreeA_of_isGood {data : MoleculeData} {d : ℕ}
    {gain : InitialGainSet data} {ctx : GoodnessContext d data.incidence}
    {earlier : data.incidence.CutMolecule} {X : data.incidence.CutComponent}
    (pair : X.IsThirtyThreeA) (good : InitialGainGoodness.Component.IsGood gain ctx earlier X) :
    ctx.IsGoodThirtyThreeA X := by
  rcases good with old | ⟨shape, -⟩
  · rcases old with three | goodPair | pairB | fortyFour | four
    · exact absurd three.1 (not_isThree_of_thirtyThreeA pair)
    · exact goodPair
    · exact absurd pair pairB.1.2
    · exact absurd fortyFour.1 (not_isFortyFour_of_thirtyThreeA pair)
    · exact absurd four.1 (not_isFour_of_thirtyThreeA pair)
  · rcases shape with three | four
    · exact absurd three (not_isThree_of_thirtyThreeA pair)
    · exact absurd four (not_isFour_of_thirtyThreeA pair)

theorem not_isTwo_of_thirtyThreeA {X : M.CutComponent} (pair : X.IsThirtyThreeA) :
    ¬ X.IsTwo := by
  rintro ⟨a, atoms, -⟩
  have card := thirtyThreeA_atoms_card pair
  rw [atoms, Finset.card_singleton] at card
  omega

/-- The `{3}` block of a `{33A}` component is its first atom. -/
theorem refineComponentB_three_atoms_of_thirtyThreeA {s : Bool} {k : ℕ} {X : M.CutComponent}
    {B : BlockB M} (member : B ∈ refineComponentB s k X) (three : B.tag = .three)
    (pair : X.IsThirtyThreeA) : B.atoms = {thirtyThreeAFirst pair} := by
  have notIso : ¬ (X.IsFour ∨ X.IsFortyFour) := by
    rintro (four | fortyFour)
    · exact not_isFour_of_thirtyThreeA pair four
    · exact not_isFortyFour_of_thirtyThreeA pair fortyFour
  unfold refineComponentB at member
  rw [ite_eq_right (not_isTwo_of_thirtyThreeA pair), ite_eq_right (not_isThree_of_thirtyThreeA pair),
    ite_eq_right notIso, dite_eq_left pair] at member
  rcases List.mem_cons.mp member with first | second
  · rw [first]
  · rw [List.mem_singleton.mp second] at three
    cases three

/-- **The oriented data of a good `{33A}` component.** With its first atom
`m` and second atom `n`: the fixed ports `f_m`, `f_n` of Definition 9.4(3b)
at `m` and `n`, one of the alternatives (9.47) or distinct layers, a bond
port `p_m` at `m` seeing `n`, and the degree `3` of both atoms. -/
theorem thirtyThreeA_oriented {d : ℕ} (ctx : GoodnessContext d M) {X : M.CutComponent}
    (pair : X.IsThirtyThreeA) (good : ctx.IsGoodThirtyThreeA X) :
    ∃ fm fn : M.Port, X.IsFixedPort fm ∧ M.portAtom fm = thirtyThreeAFirst pair ∧
      X.IsFixedPort fn ∧ M.portAtom fn = thirtyThreeASecond pair ∧
      (ctx.PositionsFar (M.portEdge fm) (M.portEdge fn) ∨
        ctx.VelocitiesFarStrong (M.portEdge fm) (M.portEdge fn) ∨
        ctx.TimesFar (thirtyThreeAFirst pair) (thirtyThreeASecond pair) ∨
        ctx.layers.atomLayer (thirtyThreeAFirst pair) ≠
          ctx.layers.atomLayer (thirtyThreeASecond pair)) ∧
      (∃ pm : M.Port, M.portAtom pm = thirtyThreeAFirst pair ∧ X.portForm pm = .bond ∧
        M.SeesAtom pm (thirtyThreeASecond pair)) ∧
      X.degree (thirtyThreeAFirst pair) = 3 ∧ X.degree (thirtyThreeASecond pair) = 3 := by
  obtain ⟨different, atoms, -⟩ := thirtyThreeA_spec pair
  obtain ⟨-, n1, n2, different12, atoms12, e1, e7, e1Fixed, e1At, e7Fixed, e7At, alternative⟩ :=
    good
  obtain ⟨m', n', different', atoms', ⟨p, q, pAt, qAt, pBond, qBond, pSees, qSees⟩, degreeM',
    degreeN'⟩ := pair.1
  set m := thirtyThreeAFirst pair
  set n := thirtyThreeASecond pair
  have pairCases : ∀ {x y : M.Atom}, x ≠ y → ({x, y} : Finset M.Atom) = {m, n} →
      (x = m ∧ y = n) ∨ (x = n ∧ y = m) := by
    intro x y xy same
    have xMem : x ∈ ({m, n} : Finset M.Atom) := by rw [← same]; exact Finset.mem_insert_self _ _
    have yMem : y ∈ ({m, n} : Finset M.Atom) := by
      rw [← same]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [Finset.mem_insert, Finset.mem_singleton] at xMem yMem
    rcases xMem with xm | xn <;> rcases yMem with ym | yn
    · exact absurd (xm.trans ym.symm) xy
    · exact Or.inl ⟨xm, yn⟩
    · exact Or.inr ⟨xn, ym⟩
    · exact absurd (xn.trans yn.symm) xy
  have fixedPart : ∃ fm fn : M.Port, X.IsFixedPort fm ∧ M.portAtom fm = m ∧
      X.IsFixedPort fn ∧ M.portAtom fn = n ∧
      (ctx.PositionsFar (M.portEdge fm) (M.portEdge fn) ∨
        ctx.VelocitiesFarStrong (M.portEdge fm) (M.portEdge fn) ∨
        ctx.TimesFar m n ∨ ctx.layers.atomLayer m ≠ ctx.layers.atomLayer n) := by
    rcases pairCases different12 (atoms12.symm.trans atoms) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1 h2
      exact ⟨e1, e7, e1Fixed, e1At, e7Fixed, e7At, alternative⟩
    · subst h1 h2
      refine ⟨e7, e1, e7Fixed, e7At, e1Fixed, e1At, ?_⟩
      rcases alternative with far | far | far | layers
      · exact Or.inl fun z member => by rw [dist_comm]; exact far z member
      · exact Or.inr (Or.inl fun z member => by rw [dist_comm]; exact far z member)
      · exact Or.inr (Or.inr (Or.inl fun z member => by rw [abs_sub_comm]; exact far z member))
      · exact Or.inr (Or.inr (Or.inr (Ne.symm layers)))
  obtain ⟨fm, fn, fmFixed, fmAt, fnFixed, fnAt, alternative'⟩ := fixedPart
  refine ⟨fm, fn, fmFixed, fmAt, fnFixed, fnAt, alternative', ?_⟩
  rcases pairCases different' (atoms'.symm.trans atoms) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1 h2
    exact ⟨⟨p, pAt, pBond, pSees⟩, degreeM', degreeN'⟩
  · subst h1 h2
    exact ⟨⟨q, qAt, qBond, qSees⟩, degreeN', degreeM'⟩

end Shape

/-! ## Two lanes of a regular contact meet -/

section Lanes

variable {d : ℕ} {M : RawIncidence} {atom : M.Atom}

/-- The two ports of a lane of a presentation are serial. -/
theorem first_serialPortsAt (P : M.Definition73AtomBranchPresentation atom) :
    M.SerialPortsAt P.bottomFirst P.topFirst := by
  obtain ⟨bottom, top, line⟩ := P.first_serial
  obtain ⟨bottomAt, bottomSide⟩ := (M.mem_bottomPortsAt atom _).mp bottom
  obtain ⟨topAt, topSide⟩ := (M.mem_topPortsAt atom _).mp top
  exact ⟨bottomAt.trans topAt.symm, by rw [bottomSide, topSide]; exact fun h => Side.noConfusion h,
    line⟩

theorem second_serialPortsAt (P : M.Definition73AtomBranchPresentation atom) :
    M.SerialPortsAt P.bottomSecond P.topSecond := by
  obtain ⟨bottom, top, line⟩ := P.second_serial
  obtain ⟨bottomAt, bottomSide⟩ := (M.mem_bottomPortsAt atom _).mp bottom
  obtain ⟨topAt, topSide⟩ := (M.mem_topPortsAt atom _).mp top
  exact ⟨bottomAt.trans topAt.symm, by rw [bottomSide, topSide]; exact fun h => Side.noConfusion h,
    line⟩

/-- A port of the atom is a port of the first lane or of the second lane. -/
theorem lane_cases (P : M.Definition73AtomBranchPresentation atom) {r : M.Port}
    (at_ : M.portAtom r = atom) :
    (r = P.bottomFirst ∧ M.portEdge r = slotEdge P .bottom 0) ∨
      (r = P.topFirst ∧ M.portEdge r = slotEdge P .top 0) ∨
      (r = P.bottomSecond ∧ M.portEdge r = slotEdge P .bottom 1) ∨
      (r = P.topSecond ∧ M.portEdge r = slotEdge P .top 1) := by
  cases side : M.portSide r with
  | bottom =>
      rcases P.bottom_exhaustive r ((M.mem_bottomPortsAt atom r).mpr ⟨at_, side⟩) with
        first | second
      · subst first
        exact Or.inl ⟨rfl, by simp [slotEdge]⟩
      · subst second
        exact Or.inr (Or.inr (Or.inl ⟨rfl, by simp [slotEdge]⟩))
  | top =>
      rcases P.top_exhaustive r ((M.mem_topPortsAt atom r).mpr ⟨at_, side⟩) with
        first | second
      · subst first
        exact Or.inr (Or.inl ⟨rfl, by simp [slotEdge]⟩)
      · subst second
        exact Or.inr (Or.inr (Or.inr ⟨rfl, by simp [slotEdge]⟩))

/-- **Two lanes of a regular contact meet.** At a regular contact of an atom,
the lines of two ports of the atom in different lanes (distinct and not
serial) are at distance `ε` at the atom's clock. -/
theorem lines_meet_of_different_lanes (P : M.Definition73AtomBranchPresentation atom)
    {epsilon : ℝ} {state : Definition73AllEdgeRealAssociatedVariables d M}
    (regular : state ∈ P.definition73RegularContactStateSet epsilon) {r r' : M.Port}
    (rAt : M.portAtom r = atom) (r'At : M.portAtom r' = atom) (different : r ≠ r')
    (nonserial : ¬ M.SerialPortsAt r r') :
    LinesMeet epsilon (state.2 atom) (state.1 (M.portEdge r)) (state.1 (M.portEdge r')) := by
  have first := first_serialPortsAt P
  have second := second_serialPortsAt P
  have firstSymm := M.serialPortsAt_symm first
  have secondSymm := M.serialPortsAt_symm second
  have bb := regular_lines_meet P regular .bottom .bottom
  have bt := regular_lines_meet P regular .bottom .top
  have tb := regular_lines_meet P regular .top .bottom
  have tt := regular_lines_meet P regular .top .top
  simp only [slotEdge, P.bottomEdgeAtSlot_zero, P.bottomEdgeAtSlot_one, P.topEdgeAtSlot_zero,
    P.topEdgeAtSlot_one] at bb bt tb tt
  have lane : ∀ {x : M.Port}, M.portAtom x = atom →
      x = P.bottomFirst ∨ x = P.topFirst ∨ x = P.bottomSecond ∨ x = P.topSecond := by
    intro x xAt
    rcases lane_cases P xAt with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  rcases lane rAt with rfl | rfl | rfl | rfl <;> rcases lane r'At with rfl | rfl | rfl | rfl
  · exact absurd rfl different
  · exact absurd first nonserial
  · exact bb
  · exact bt
  · exact absurd firstSymm nonserial
  · exact absurd rfl different
  · exact tb
  · exact tt
  · exact linesMeet_comm.mp bb
  · exact linesMeet_comm.mp tb
  · exact absurd rfl different
  · exact absurd second nonserial
  · exact linesMeet_comm.mp bt
  · exact linesMeet_comm.mp tt
  · exact absurd secondSymm nonserial
  · exact absurd rfl different

end Lanes

/-! ## The lanes of the `{2}` atom -/

section TwoLanes

variable {M : RawIncidence}

/-- **The bond lane and the fixed lane of the `{2}` atom differ.** A port `rn`
of the second atom `n` on the maximal segment of a bond port `pm` of the first
atom `m`, and the fixed port `fn` of `n`, are distinct and not serial: at an O
atom they lie on different maximal segments (one broken, one not); at a C
atom both are fixed after cutting `m`, hence on one side (Definition
8.11(1)). -/
theorem bond_fixed_lanes (full : M.IsFull) {X : M.CutComponent} (pair : X.IsThirtyThreeA)
    {pm rn fn : M.Port} (pmBond : X.portForm pm = .bond)
    (pmAt : M.portAtom pm = thirtyThreeAFirst pair)
    (rnAt : M.portAtom rn = thirtyThreeASecond pair)
    (same : M.SameMaximalOvSegment (M.portEdge pm) (M.portEdge rn))
    (fnFixed : X.portForm fn = .nonemptyEnd .fixed)
    (fnAt : M.portAtom fn = thirtyThreeASecond pair) :
    rn ≠ fn ∧ ¬ M.SerialPortsAt rn fn := by
  have rnNotDead : ¬ X.dead (M.portEdge rn) := fun dead =>
    not_dead_of_bond pmBond (X.dead_congr (M.sameMaximalOvSegment_symm same) dead)
  have fnDead := dead_of_portForm_fixed full fnFixed
  refine ⟨fun equal => rnNotDead (equal ▸ fnDead), fun serial => ?_⟩
  cases kind : M.atomKind (thirtyThreeASecond pair) with
  | O =>
      have sameRF := M.sameMaximalOvSegment_of_serialPortsAt (by rw [rnAt]; exact kind) serial
      exact rnNotDead (X.dead_congr (M.sameMaximalOvSegment_symm sameRF) fnDead)
  | C =>
      obtain ⟨-, -, two⟩ := thirtyThreeA_spec pair
      have mOnSegment : thirtyThreeAFirst pair ∈ M.segmentAtoms (M.portEdge rn) := by
        rw [← M.segmentAtoms_congr same, ← pmAt]
        exact M.portAtom_mem_segmentAtoms pm
      have rnFixed : rn ∈ (X.remainder {thirtyThreeAFirst pair}).fixedPortsAt
          (thirtyThreeASecond pair) := by
        refine (mem_fixedPortsAt_iff _ _ _).mpr ⟨rnAt, ?_⟩
        have dead : (X.remainder {thirtyThreeAFirst pair}).dead (M.portEdge rn) :=
          Or.inr ⟨_, Finset.mem_singleton_self _, mOnSegment⟩
        rw [(X.remainder _).portForm_of_dead dead]
        unfold brokenForm
        rw [rnAt, kind]
        rfl
      have fnFixed' : fn ∈ (X.remainder {thirtyThreeAFirst pair}).fixedPortsAt
          (thirtyThreeASecond pair) := by
        refine (mem_fixedPortsAt_iff _ _ _).mpr ⟨fnAt, ?_⟩
        have dead : (X.remainder {thirtyThreeAFirst pair}).dead (M.portEdge fn) := Or.inl fnDead
        rw [(X.remainder _).portForm_of_dead dead]
        unfold brokenForm
        rw [fnAt, kind]
        rfl
      apply serial.2.1
      rcases two.2.1 kind with top | bottom
      · rw [top rn rnFixed, top fn fnFixed']
      · rw [bottom rn rnFixed, bottom fn fnFixed']

end TwoLanes

/-! ## The fixed end and the slots of the node's chart -/

section ChartData

open Section92ActualThirtyThreeAFoldEventO

/-- The fixed output of a kept `{3}` node has a fixed end. -/
theorem exists_fixed_port_of_kept {data : MoleculeData} {wf : data.WellFormed}
    {node : PeelNodeB data wf} {site : data.incidence.Atom} (kept : KeptThreeNodeAt node site) :
    ∃ p0 : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.Port,
      (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.edgeForm
        ((generalCutOutputData data wf (Finset.univ.erase site) false).incidence.portEdge p0) =
          .nonemptyEnd .fixed := by
  have shape : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ := by
    rcases kept with ⟨kind, shape, -, -⟩ | ⟨child, deletion, shape, sameSite, -⟩
    · exact shape
    · subst sameSite
      exact shape
  obtain ⟨a, -, degree⟩ := shape
  have pieceWf := generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false
  have total := RawIncidence.pieceDegree_add_card_fixedPiecePortsAt
    (generalCutOutputData data wf (Finset.univ.erase site) false).incidence
    pieceWf.atomsHaveTwoTopPorts pieceWf.atomsHaveTwoBottomPorts Finset.univ Finset.univ a
  obtain ⟨p0, member⟩ := Finset.card_pos.mp (by omega :
    0 < ((generalCutOutputData data wf (Finset.univ.erase site) false).incidence.fixedPiecePortsAt
      Finset.univ Finset.univ a).card)
  exact ⟨p0, ((mem_fixedPiecePortsAt_univ _ a p0).mp member).2⟩

/-- A nonfixed chart slot is the partner or a serial slot of the tube
chart; it is `serialFirst` only at slot `2`. -/
theorem exists_bondSlot {M : RawIncidence} {atom : M.Atom}
    (P : M.Definition73AtomBranchPresentation atom) (side : Side) (k : Fin 4) (nonzero : k ≠ 0) :
    ∃ slot : BondSlot, M.portEdge (chartSlotPort P side k) = chartSlotEdge P side slot ∧
      (slot = .serialFirst → k = 2) := by
  fin_cases k
  · exact absurd rfl nonzero
  · refine ⟨.partner, ?_, fun h => by cases h⟩
    cases side <;> simp [chartSlotPort, chartSlotEdge]
  · refine ⟨.serialFirst, ?_, fun _ => rfl⟩
    cases side <;> simp [chartSlotPort, chartSlotEdge]
  · refine ⟨.serialSecond, ?_, fun h => by cases h⟩
    cases side <;> simp [chartSlotPort, chartSlotEdge]

/-- **The bond of the node is a chart slot of the C chart.** -/
theorem bond_cSlot (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (qb : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.Port)
    (intact : data.incidence.SegmentIntact {site}
      (data.incidence.portEdge (decodePort data wf site false qb))) :
    ∃ slot : BondSlot, (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.portEdge
        qb = chartSlotEdge (cChartPresentation data wf site full kind shape geometry)
          (cChartSide data site geometry) slot := by
  obtain ⟨k, hk⟩ := exists_chartSlotPort (cChartPresentation data wf site full kind shape geometry)
    (cChartSide data site geometry) qb
    (ActualNormalCNativeState.fixed_onlyAtom data wf site shape
      (cChartAtom data wf site shape geometry) _)
  have nonzero : k ≠ 0 := by
    intro zero
    subst zero
    apply ne_cSlotPort_zero_of_intact data wf site full kind shape geometry
      (decodePort_atom data wf site qb) intact
    rw [cSlotPort, hk]
  obtain ⟨slot, slotEq, -⟩ := exists_bondSlot _ _ k nonzero
  exact ⟨slot, by rw [← hk]; exact slotEq⟩

/-- **The bond of the node is a legal slot of the O chart.** -/
theorem bond_oSlot {source target : MoleculeData} (deletion : ODeletion source target)
    (full : source.IsFull)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree Finset.univ Finset.univ)
    (qb : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.Port)
    (intact : source.incidence.SegmentIntact {deletion.site.atom}
      (source.incidence.portEdge (decodePort source deletion.sourceWellFormed
        deletion.site.atom false qb))) :
    ∃ slot : BondSlot, slot ≠ .serialFirst ∧
      (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.portEdge qb =
          chartSlotEdge (normalThreePresentations deletion full shape
            (normalThreeAtom deletion full shape)) (normalThreeSide deletion full shape) slot := by
  have facts := normalThree_facts deletion full shape
  obtain ⟨k, hk⟩ := exists_chartSlotPort (normalThreePresentations deletion full shape
    (normalThreeAtom deletion full shape)) (normalThreeSide deletion full shape) qb (facts.2.1 _)
  obtain ⟨notFixed, notSerial⟩ := oSlotPort_zero_of_intact deletion full shape
    (decodePort_atom source deletion.sourceWellFormed deletion.site.atom qb) intact
  have nonzero : k ≠ 0 := by
    intro zero
    subst zero
    apply notFixed
    rw [oSlotPort, hk]
  have notTwo : k ≠ 2 := by
    intro two
    subst two
    obtain ⟨sides, lines⟩ := chartSlotPort_serial (normalThreePresentations deletion full shape
      (normalThreeAtom deletion full shape)) (normalThreeSide deletion full shape)
      (Or.inr (Or.inl ⟨rfl, rfl⟩) : SerialSlots 2 0)
    have serial := decodePort_serial source deletion.sourceWellFormed deletion.site.atom _ _ sides
      lines
    rw [hk] at serial
    exact notSerial serial
  obtain ⟨slot, slotEq, serialFirst⟩ := exists_bondSlot _ _ k nonzero
  exact ⟨slot, fun h => notTwo (serialFirst h), by rw [← hk]; exact slotEq⟩

end ChartData

/-! ## The `{33A}` node transfer -/

section Transfer

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The `{3}` node of a good `{33A}` component transfers with the `{33A}`
cost.** At an index whose block is the unselected `{3}` block `{m}` of a good
`{33A}` component `{m, n}`, the node transfers with
`ε^υ |log ε|^((d+1) max 0 Cv + 3) + 2 ε^υ · L(γ)`, provided
`ε ≤ tubeThreshold d (max 1 ℓ_hi · τ)`. -/
theorem thirtyThreeA_block_transferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaPositive : 0 < gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (smallTube : p.epsilon ≤ tubeThreshold d (prefixClockHorizonB source input.tau))
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (three : B.tag = .three) (unselected : B.select = false)
    (pairBlock : BlockThirtyThreeAB output leaf B) (good : BlockGoodB output leaf B) :
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv n more
      (thirtyThreeACostB d p.epsilon gamma Cv) := by
  have bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 :=
    Or.inl (Nat.lt_of_succ_lt more)
  have targetWf := (output.word.trace leaf.1).target_wellFormed
  have targetFull : (output.word.target leaf.1).incidence.IsFull := targetFullCore output leaf
  obtain ⟨X, lookup, pair⟩ := pairBlock
  have goodX : InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf)
      ((outputMolecule output.word leaf).take B.source) X := by
    obtain ⟨X', lookup', h⟩ := good
    rw [Option.some.inj (lookup'.symm.trans lookup)] at h
    exact h
  obtain ⟨fm, fn, fmFixed, fmAt, fnFixed, fnAt, alternative, ⟨pm, pmAt, pmBond, pmSees⟩, degM,
    -⟩ := thirtyThreeA_oriented (goodnessContext input output.word leaf) pair
      (isGoodThirtyThreeA_of_isGood pair goodX)
  have inX := block_componentB output leaf select n B block X lookup
  have atomsB := refineComponentB_three_atoms_of_thirtyThreeA inX three pair
  obtain ⟨site, kept, atomsEq⟩ := actual_prefix_node_threeB output leaf select noTwo n more B
    block three unselected
  have siteEq : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom site =
      thirtyThreeAFirst pair := Finset.singleton_injective (atomsEq.symm.trans atomsB)
  have one : (X.fixedPortsAt (thirtyThreeAFirst pair)).card = 1 := by
    have total := card_fixedPortsAt_add_degree targetWf.atomsHaveTwoTopPorts
      targetWf.atomsHaveTwoBottomPorts X (thirtyThreeAFirst pair)
    omega
  -- the bond port of the site lies on an intact segment
  obtain ⟨Pb, hPb, atPb⟩ := prefix_port_of_target output leaf select noTwo n bound site pm
    (by rw [pmAt, siteEq])
  have intactB := (remainder_segmentIntact_iffB output leaf select noTwo n more B block X lookup
    (fun _ => three) site atomsEq Pb).mpr (by rw [hPb]; exact not_dead_of_bond pmBond)
  obtain ⟨qb, hqb⟩ := exists_decodePort_of_site
    (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
    (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf site Pb atPb
  -- the fixed end of the node's chart
  obtain ⟨p0, p0Fixed⟩ := exists_fixed_port_of_kept kept
  -- the line of `f_n` reaches an earlier component, still free at this node
  have fnDead := dead_of_portForm_fixed targetFull fnFixed.2
  obtain ⟨y, yEarlier, yOnSegment⟩ := (dead_iff_earlierB output leaf lookup _).mp fnDead
  obtain ⟨ry, ryAt, sameFn⟩ :=
    ((output.word.target leaf.1).incidence.mem_segmentAtoms _ _).mp yOnSegment
  obtain ⟨rest, -, disjoint, image, restEq, -, -⟩ :=
    actual_prefix_node_peelB output leaf select noTwo n more B block
  have yRest : y ∈ rest := by
    obtain ⟨Y, earlierY, inY⟩ := mem_atomsUnion yEarlier
    rw [restEq]
    exact earlier_atoms_subset_remainingB select _ (output_elementaryCore output leaf) n B block
      Y earlierY inY
  obtain ⟨y', hy'⟩ := (image y).mp (Finset.mem_union_right _ yRest)
  have y'Ne : y' ≠ site := by
    intro same
    subst same
    exact Finset.disjoint_left.mp disjoint (by rw [atomsEq]; exact Finset.mem_singleton_self _)
      (hy' ▸ yRest)
  obtain ⟨Py, hPy, atPy⟩ := prefix_port_of_target output leaf select noTwo n bound y' ry
    (by rw [ryAt, hy'])
  let q7 := (generalCutOutputPortEquiv (actualBuildPrefixFreeRemainderB output leaf select noTwo
    n).data (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
      (Finset.univ.erase site) true).symm
    ⟨Py, by simpa only [atPy, Finset.mem_erase, Finset.mem_univ, and_true,
      decide_eq_true_eq] using y'Ne⟩
  have decoded7 : decodePort (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf site true q7 = Py :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  -- the bond lane of the `{2}` atom
  obtain ⟨rn, rnAt, sameRn⟩ := ((output.word.target leaf.1).incidence.mem_segmentAtoms _ _).mp
    ((output.word.target leaf.1).incidence.mem_segmentAtoms_of_seesAtom pmSees)
  obtain ⟨rnNe, rnNonserial⟩ := bond_fixed_lanes targetFull pair pmBond pmAt rnAt sameRn
    fnFixed.2 fnAt
  -- the clock window of the site and the near window of distinct layers
  have tauNonneg : (0 : ℝ) ≤ (input.tau.1 : ℝ) := NNReal.coe_nonneg _
  set layerM := (source.molecule.data.layers.atomLayer
    ((output.word.trace leaf.1).retainedAtomEmbedding (thirtyThreeAFirst pair))).val with layerMDef
  set layerN := (source.molecule.data.layers.atomLayer
    ((output.word.trace leaf.1).retainedAtomEmbedding (thirtyThreeASecond pair))).val
    with layerNDef
  refine thirtyThreeA_event_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell before
    highest T horizon Bq BqNonnegative solutionBound alpha Cv n more site kept
    (prefixClockHorizonB source input.tau) (prefixClockHorizonB_nonneg _ _) smallTube
    (((layerM : ℝ) - 1) * (input.tau.1 : ℝ)) ((layerM : ℝ) * (input.tau.1 : ℝ))
    (((min layerM layerN : ℕ) : ℝ) * (input.tau.1 : ℝ))
    ((generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase site)
        false).incidence.portEdge qb)
    ((generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase site)
        false).incidence.portEdge p0)
    ((generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase site)
        false).incidence.portAtom p0)
    ((generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase site)
        true).incidence.portEdge q7)
    ((RawIncidence.mem_fixedEndEdges _ _).mpr p0Fixed)
    (fun kind shape geometry _ => bond_cSlot _ _ site _ kind shape geometry qb
      (by rw [hqb]; exact intactB))
    (fun child deletion shape sameSite _ => by
      subst sameSite
      obtain ⟨slot, legal, slotEq⟩ := bond_oSlot deletion _ shape qb (by rw [hqb]; exact intactB)
      exact ⟨slot, legal, heq_of_eq slotEq⟩) ?_
  -- the support of the prefix lift at the node
  intro scalar parent nonzero
  have nonzero' : (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta q ell before highest n bound).1.lift
        (fun b original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output
          leaf select noTwo choices orientations schedule theta beta Bq alpha Cv original *
            (fun _ _ => (1 : ℝ≥0∞)) b original) scalar parent ≠ 0 := by
    simpa only [mul_one] using nonzero
  have capped := covered_speed_gaussian_actual_prefix_velocity_capB p hd two f0 finite output
    leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv n bound _ scalar parent nonzero'
  obtain ⟨z, member, regularZ, clocksZ, read⟩ :=
    covered_speed_gaussian_actual_prefix_restriction_clockB p hd two f0 finite output leaf select
      noTwo choices orientations schedule theta tau_same beta betaPositive q ell before highest T
        horizon Bq BqNonnegative solutionBound alpha Cv n bound _ scalar parent nonzero'
  obtain ⟨regularP, portRead, clockRead⟩ := actual_build_prefix_frame_source_readbackB output
    leaf select noTwo n d z regularZ
  rw [read] at regularP portRead clockRead
  have segEq : ∀ {e e' : (output.word.target leaf.1).incidence.Edge},
      (output.word.target leaf.1).incidence.SameMaximalOvSegment e e' → z.1 e = z.1 e' :=
    fun same => targetWf.linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
      (canonicalFamily targetWf) p.epsilon z regularZ same
  have childPort : ∀ qq : (generalCutOutputData
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase site)
        false).incidence.Port,
      (ActualNormalCFixedReadback.actualFixedReader
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf site parent).1
          ((generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
              (Finset.univ.erase site) false).incidence.portEdge qq) =
        z.1 ((output.word.target leaf.1).incidence.portEdge
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port
            (decodePort (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
              (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf site false qq))) :=
    fun qq => (outputState_port_phase _ _ site false p.epsilon parent regularP qq).trans
      (portRead _)
  have freePort : ∀ qq : (generalCutOutputData
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase site)
        true).incidence.Port,
      (ActualNativeKeptFreeReadback.freeReader
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase site) d
          parent).1
          ((generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
              (Finset.univ.erase site) true).incidence.portEdge qq) =
        z.1 ((output.word.target leaf.1).incidence.portEdge
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port
            (decodePort (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
              (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf site true qq))) :=
    fun qq => (outputState_port_phase _ _ site true p.epsilon parent regularP qq).trans
      (portRead _)
  -- the values of the chart edges
  have bondValue := childPort qb
  rw [hqb, hPb] at bondValue
  have sevenValue := freePort q7
  rw [decoded7, hPy, ← segEq sameFn] at sevenValue
  have fixedValue := childPort p0
  have p0Affected : RawIncidence.OvSegment.AffectedSegmentPorts.OriginalPortAffected
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf.linePathWellFormed
      (Finset.univ.erase site)
      (decodePort (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf site false p0) := by
    by_contra untouched
    exact edgeForm_ne_fixed_of_not_affected _ _
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).full _ false p0 untouched
      p0Fixed
  have p0Dead : X.dead ((output.word.target leaf.1).incidence.portEdge
      ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port
        (decodePort (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf site false p0))) := by
    by_contra notDead
    have intact := (remainder_segmentIntact_iffB output leaf select noTwo n more B block X lookup
      (fun _ => three) site atomsEq _).mpr notDead
    exact not_affected_of_segmentIntact _ intact
      ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.sameMaximalOvSegment_refl
        _) p0Affected
  have p0At : (output.word.target leaf.1).incidence.portAtom
      ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port
        (decodePort (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf site false p0)) =
      thirtyThreeAFirst pair := by
    rw [← (actualBuildPrefixFreeRemainderB output leaf select noTwo n).portAtom, decodePort_atom,
      siteEq]
  rw [segEq (sameMaximalOvSegment_of_dead targetWf.linePathWellFormed X one fmFixed.2 fmAt p0At
    p0Dead)] at fixedValue
  have timeValue : (ActualNormalCFixedReadback.actualFixedReader
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf site parent).2
        ((generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
            (Finset.univ.erase site) false).incidence.portAtom p0) =
      z.2 (thirtyThreeAFirst pair) := by
    rw [ActualNormalCFixedReadback.actualFixedReader_time, clockRead site, siteEq]
  have siteClock : parent.2 site = z.2 (thirtyThreeAFirst pair) := by
    rw [clockRead site, siteEq]
  -- the clocks and the contact of the `{2}` atom
  have windowM := clocksZ (thirtyThreeAFirst pair)
  have windowN := clocksZ (thirtyThreeASecond pair)
  have boundM := abs_le_of_layer_window (AtomLayer.le_upper _) tauNonneg windowM
  have boundN := abs_le_of_layer_window (AtomLayer.le_upper _) tauNonneg windowN
  have contact := lines_meet_of_different_lanes (canonicalFamily targetWf (thirtyThreeASecond pair))
    (regularZ _) rnAt fnAt rnNe rnNonserial
  rw [← segEq sameRn] at contact
  refine ⟨by rw [siteClock]; exact windowM, ?_⟩
  -- the far event, given one alternative of (9.22)
  have far : (p.epsilon ^ (1 - RawIncidence.upsilon d) ≤
        max ‖(z.1 ((output.word.target leaf.1).incidence.portEdge fm)).1 -
            (z.1 ((output.word.target leaf.1).incidence.portEdge fn)).1‖
          ‖(z.1 ((output.word.target leaf.1).incidence.portEdge fm)).2 -
            (z.1 ((output.word.target leaf.1).incidence.portEdge fn)).2‖ ∨
        p.epsilon ^ RawIncidence.upsilon d ≤
          |z.2 (thirtyThreeAFirst pair) - z.2 (thirtyThreeASecond pair)|) →
      parent ∈ farEvent (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf site
        ((generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase site)
            false).incidence.portEdge qb)
        ((generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase site)
            false).incidence.portEdge p0)
        ((generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase site)
            false).incidence.portAtom p0)
        ((generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase site)
            true).incidence.portEdge q7)
        p.epsilon (RawIncidence.upsilon d) (prefixClockHorizonB source input.tau)
        (|Real.log p.epsilon| ^ Cv) := by
    intro alternativeZ
    refine ⟨fun edge => output_caps _ _ _ false _ parent capped edge,
      output_caps _ _ _ true _ parent capped _, by rw [timeValue]; exact boundM,
      z.2 (thirtyThreeASecond pair), boundN, ?_, ?_⟩
    · rw [bondValue, sevenValue]
      exact le_of_eq contact
    · rw [fixedValue, sevenValue, timeValue]
      exact alternativeZ
  rcases alternative with positions | velocities | times | layers
  · exact Or.inl (far (Or.inl (le_max_of_le_left (by
      have h := positions z member
      rwa [dist_eq_norm] at h))))
  · exact Or.inl (far (Or.inl (le_max_of_le_right (by
      have h := velocities z member
      rwa [dist_eq_norm] at h))))
  · exact Or.inl (far (Or.inr (times z member)))
  · by_cases close : |z.2 (thirtyThreeAFirst pair) - z.2 (thirtyThreeASecond pair)| <
        RawIncidence.farThreshold d p.epsilon
    · right
      have distinct : layerM ≠ layerN := by
        intro same
        apply layers
        apply Subtype.ext
        change ((output.word.target leaf.1).layers.atomLayer (thirtyThreeAFirst pair)).1 =
          ((output.word.target leaf.1).layers.atomLayer (thirtyThreeASecond pair)).1
        rw [target_layer_val (output.word.trace leaf.1), target_layer_val (output.word.trace leaf.1)]
        exact same
      show parent.2 site ∈ Set.Ioo _ _
      rw [siteClock]
      exact near_clock_of_distinct_layers tauNonneg windowM windowN distinct close
    · exact Or.inl (far (Or.inr (not_lt.mp close)))

/-- **The named input `ThirtyThreeATransfersB` of the dispatch, derived.**
At every lattice label, choice, orientation, schedule and angle, the `{3}`
node of every good `{33A}` component transfers with the `{33A}` cost, under
the numerical condition `ε ≤ tubeThreshold d (max 1 ℓ_hi · τ)` of the tube
estimate. -/
theorem thirtyThreeATransfersB_derived
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaPositive : 0 < gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (Cv : ℝ) (smallTube : p.epsilon ≤ tubeThreshold d (prefixClockHorizonB source input.tau)) :
    ThirtyThreeATransfersB p hd two f0 finite output leaf select noTwo beta Bq gamma q ell before
      highest Cv :=
  fun alpha choices orientations schedule theta n more B block three unselected pairBlock good =>
    thirtyThreeA_block_transferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta tau_same beta betaPositive gamma gammaPositive q ell before highest T horizon
      Bq BqNonnegative solutionBound alpha Cv smallTube n more B block three unselected pairBlock
      good

end Transfer

end

end Boltzmann.Estimates.Section92ActualThirtyThreeATransferB
