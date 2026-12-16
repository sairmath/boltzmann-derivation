module

public import Boltzmann.Molecule.Section14GeneralTreeComponents
public import Boltzmann.Molecule.Section14AngularDraw
public import Boltzmann.Molecule.Definition73FixedTopSlotSurface
public import Boltzmann.Molecule.Definition73BackwardPrefixBase

/-!
# Section 14: angular realization of a backward prefix with pinned lines

Locked arXiv:2408.07818v3, Section 14.3 (`rho = 0` sub-leading trees),
Proposition 14.3 Part 3 and Definition 7.3 / Remark 7.7.

`generalTreeRealize` is a deterministic finite recursion on the actual
schedule. Its input is a set of pinned lines with their phases at the current
level and one angular triple `(time, normal, velocity)` per scheduled atom
below the level. At the highest remaining atom (index `count`) with owners
`(o.1, o.2)` there are two kinds of steps:

* a pinned owner (free step): the other owner's phase is drawn from the
  existing two-slot angular formula `section14AngularDraw` at the pinned
  anchor, and both owners are pinned below the atom at their recovered phases;
* no pinned owner (contact step): the owner in the class of a pinned line is
  the anchor, realized below the atom by the recursion itself; the other
  owner is pinned below the atom at the incoming phase that makes the forward
  contact with the anchor happen at the signed time and normal of the triple.

Its output is the complete live tuple at the level, the complete growing
history (bottom tuple, ordered output pairs and signed times) and the product
of the incoming fluxes. Only definitions and structural readers are given
here: measurability and locality (`generalTreeRealize_local`); the integral
identity is separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14GeneralTree

open Classical MeasureTheory BackwardPrefixSuccessor BackwardPrefixBase FixedTopSlotSurface
open scoped ENNReal InnerProductSpace

noncomputable section

variable {M : RawIncidence} {d : ℕ}

local notation "Lines" => Definition73LinePhaseConfiguration d M
local notation "Param" => ℝ × (HardSphere.CollisionNormal d × Velocity d)

/-- The signed clock of an atom kind: `C` reverses the angular time. -/
def generalTreeSignedClock (kind : AtomKind) (time : ℝ) : ℝ :=
  match kind with | .C => -time | .O => time

theorem measurable_generalTreeSignedClock (kind : AtomKind) :
    Measurable (generalTreeSignedClock kind) := by
  cases kind
  · exact measurable_neg
  · exact measurable_id

/-- Assemble the level above one atom from the level below it. -/
def generalTreeAssemble {count : ℕ} (owners : M.Line × M.Line) (pair : PhasePoint d × PhasePoint d)
    (time : ℝ) (weight : ℝ≥0∞) (previous : (Lines × Definition73GrowingHistoryPrefix d M count) × ℝ≥0∞) :
    (Lines × Definition73GrowingHistoryPrefix d M (count + 1)) × ℝ≥0∞ :=
  ((Function.update (Function.update previous.1.1 owners.1 pair.1) owners.2 pair.2,
    definition73GrowingHistoryAppend count (previous.1.2, (pair, time))), weight * previous.2)

theorem generalTreeAssemble_first {count : ℕ} (owners : M.Line × M.Line) (distinct : owners.1 ≠ owners.2)
    (pair : PhasePoint d × PhasePoint d) (time : ℝ) (weight : ℝ≥0∞)
    (previous : (Lines × Definition73GrowingHistoryPrefix d M count) × ℝ≥0∞) :
    (generalTreeAssemble owners pair time weight previous).1.1 owners.1 = pair.1 := by
  simp only [generalTreeAssemble, Function.update_of_ne distinct, Function.update_self]

theorem generalTreeAssemble_second {count : ℕ} (owners : M.Line × M.Line)
    (pair : PhasePoint d × PhasePoint d) (time : ℝ) (weight : ℝ≥0∞)
    (previous : (Lines × Definition73GrowingHistoryPrefix d M count) × ℝ≥0∞) :
    (generalTreeAssemble owners pair time weight previous).1.1 owners.2 = pair.2 := by
  simp only [generalTreeAssemble, Function.update_self]

theorem generalTreeAssemble_other {count : ℕ} (owners : M.Line × M.Line)
    (pair : PhasePoint d × PhasePoint d) (time : ℝ) (weight : ℝ≥0∞)
    (previous : (Lines × Definition73GrowingHistoryPrefix d M count) × ℝ≥0∞) (line : M.Line)
    (notFirst : line ≠ owners.1) (notSecond : line ≠ owners.2) :
    (generalTreeAssemble owners pair time weight previous).1.1 line = previous.1.1 line := by
  simp only [generalTreeAssemble, Function.update_of_ne notFirst, Function.update_of_ne notSecond]

theorem measurable_generalTreeAssemble {count : ℕ} (owners : M.Line × M.Line) :
    Measurable (fun input : ((PhasePoint d × PhasePoint d) × ℝ × ℝ≥0∞) ×
        ((Lines × Definition73GrowingHistoryPrefix d M count) × ℝ≥0∞) =>
      generalTreeAssemble owners input.1.1 input.1.2.1 input.1.2.2 input.2) := by
  unfold generalTreeAssemble
  refine Measurable.prodMk (Measurable.prodMk ?_ ?_) ?_
  · fun_prop
  · exact (measurable_definition73GrowingHistoryAppend count).comp (by fun_prop)
  · exact measurable_fst.snd.snd.mul measurable_snd.snd

/-- The free step assembled from an angular draw at a pinned anchor phase. -/
def generalTreeFreeCore {count : ℕ} (previous : Finset M.Line → Lines →
      (Lines × Definition73GrowingHistoryPrefix d M count) × ℝ≥0∞)
    (owners : M.Line × M.Line) (free : M.Line) (pins : Finset M.Line) (base : Lines) (slot : Fin 2)
    (anchorPhase : PhasePoint d) (draw : PhasePoint d × ((ℝ × (PhasePoint d × PhasePoint d)) × ℝ≥0∞)) :
    (Lines × Definition73GrowingHistoryPrefix d M (count + 1)) × ℝ≥0∞ :=
  generalTreeAssemble owners (topAtSlot slot anchorPhase draw.1) draw.2.1.1 draw.2.2
    (previous (insert free pins)
      (Function.update (Function.update base owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2))

/-- The incoming phase of the second particle of a forward contact at the
given anchor, signed time, normal and velocity. -/
def generalTreeContactSecond (epsilon time : ℝ) (anchor : PhasePoint d) (parameters : Param) :
    PhasePoint d :=
  (anchor.1 + time • (anchor.2 - parameters.2.2) - epsilon • (parameters.2.1 : Velocity d), parameters.2.2)

theorem measurable_generalTreeContactSecond (epsilon : ℝ) :
    Measurable (fun input : ℝ × PhasePoint d × Param =>
      generalTreeContactSecond epsilon input.1 input.2.1 input.2.2) := by
  unfold generalTreeContactSecond
  fun_prop

/-- The forward contact output at the anchor, in the owners' order. -/
def generalTreeContactOutput (kind : AtomKind) (slot : Fin 2) (epsilon : ℝ) (anchor : PhasePoint d)
    (parameters : Param) : ℝ × (PhasePoint d × PhasePoint d) :=
  let time := generalTreeSignedClock kind parameters.1
  let forward : ℝ × (PhasePoint d × PhasePoint d) :=
    (time, definition73SerialOutput kind epsilon
      (time, (anchor, generalTreeContactSecond epsilon time anchor parameters)))
  if slot = 0 then forward else definition73LocalTimePhaseBranchSwap d forward

theorem measurable_generalTreeContactOutput (kind : AtomKind) (slot : Fin 2) (epsilon : ℝ) :
    Measurable (fun input : PhasePoint d × Param =>
      generalTreeContactOutput kind slot epsilon input.1 input.2) := by
  have htime : Measurable (fun input : PhasePoint d × Param => generalTreeSignedClock kind input.2.1) :=
    (measurable_generalTreeSignedClock kind).comp measurable_snd.fst
  have hsecond : Measurable (fun input : PhasePoint d × Param =>
      generalTreeContactSecond epsilon (generalTreeSignedClock kind input.2.1) input.1 input.2) :=
    (measurable_generalTreeContactSecond epsilon).comp (htime.prodMk (measurable_fst.prodMk measurable_snd))
  have hforward : Measurable (fun input : PhasePoint d × Param =>
      ((generalTreeSignedClock kind input.2.1), definition73SerialOutput kind epsilon
        (generalTreeSignedClock kind input.2.1, (input.1,
          generalTreeContactSecond epsilon (generalTreeSignedClock kind input.2.1) input.1 input.2)))) :=
    htime.prodMk ((continuous_definition73SerialOutput kind epsilon).measurable.comp
      (htime.prodMk (measurable_fst.prodMk hsecond)))
  unfold generalTreeContactOutput
  dsimp only
  split_ifs
  · exact hforward
  · exact (definition73LocalTimePhaseBranchSwap d).measurable.comp hforward

/-- The incoming flux of the forward contact at the anchor. -/
def generalTreeContactFlux (anchor : PhasePoint d) (parameters : Param) : ℝ≥0∞ :=
  ENNReal.ofReal (-min (⟪anchor.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ) 0)

theorem measurable_generalTreeContactFlux :
    Measurable (fun input : PhasePoint d × Param => generalTreeContactFlux input.1 input.2) := by
  unfold generalTreeContactFlux
  have hw : Measurable (fun input : PhasePoint d × Param => ((input.2.2.1 : Velocity d))) :=
    measurable_subtype_coe.comp measurable_snd.snd.fst
  exact ENNReal.measurable_ofReal.comp
    ((((measurable_fst.snd.sub measurable_snd.snd.snd).inner hw).min measurable_const).neg)

/-- The contact step assembled from its output, flux and pinned incoming phase. -/
def generalTreeContactCore {count : ℕ} (previous : Finset M.Line → Lines →
      (Lines × Definition73GrowingHistoryPrefix d M count) × ℝ≥0∞)
    (owners : M.Line × M.Line) (other : M.Line) (pins : Finset M.Line) (base : Lines)
    (output : ℝ × (PhasePoint d × PhasePoint d)) (flux : ℝ≥0∞) (second : PhasePoint d) :
    (Lines × Definition73GrowingHistoryPrefix d M (count + 1)) × ℝ≥0∞ :=
  generalTreeAssemble owners output.2 output.1 flux
    (previous (insert other pins) (Function.update base other second))

theorem generalTreeFreeCore_config {count : ℕ} (previous : Finset M.Line → Lines →
      (Lines × Definition73GrowingHistoryPrefix d M count) × ℝ≥0∞)
    (owners : M.Line × M.Line) (free : M.Line) (pins : Finset M.Line) (base : Lines) (slot : Fin 2)
    (anchorPhase : PhasePoint d) (draw : PhasePoint d × ((ℝ × (PhasePoint d × PhasePoint d)) × ℝ≥0∞)) :
    (generalTreeFreeCore previous owners free pins base slot anchorPhase draw).1.1 =
      Function.update (Function.update (previous (insert free pins)
        (Function.update (Function.update base owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2)).1.1
        owners.1 (topAtSlot slot anchorPhase draw.1).1) owners.2 (topAtSlot slot anchorPhase draw.1).2 := rfl

theorem generalTreeContactCore_config {count : ℕ} (previous : Finset M.Line → Lines →
      (Lines × Definition73GrowingHistoryPrefix d M count) × ℝ≥0∞)
    (owners : M.Line × M.Line) (other : M.Line) (pins : Finset M.Line) (base : Lines)
    (output : ℝ × (PhasePoint d × PhasePoint d)) (flux : ℝ≥0∞) (second : PhasePoint d) :
    (generalTreeContactCore previous owners other pins base output flux second).1.1 =
      Function.update (Function.update (previous (insert other pins) (Function.update base other second)).1.1
        owners.1 output.2.1) owners.2 output.2.2 := rfl

/-! ## Measurability in general position -/

theorem measurable_section14AngularDraw_of {X : Type*} [MeasurableSpace X] (kind : AtomKind) (slot : Fin 2)
    (epsilon : ℝ) {anchor : X → PhasePoint d} (hanchor : Measurable anchor)
    {parameters : X → Param} (hparameters : Measurable parameters) :
    Measurable (fun input => section14AngularDraw kind slot epsilon (anchor input) (parameters input)) := by
  have composed := (measurable_section14AngularDraw (d := d) kind slot epsilon).comp (hanchor.prodMk hparameters)
  exact composed

theorem measurable_generalTreeContactOutput_of {X : Type*} [MeasurableSpace X] (kind : AtomKind) (slot : Fin 2)
    (epsilon : ℝ) {anchor : X → PhasePoint d} (hanchor : Measurable anchor)
    {parameters : X → Param} (hparameters : Measurable parameters) :
    Measurable (fun input => generalTreeContactOutput kind slot epsilon (anchor input) (parameters input)) := by
  have composed := (measurable_generalTreeContactOutput (d := d) kind slot epsilon).comp
    (hanchor.prodMk hparameters)
  exact composed

theorem measurable_generalTreeContactFlux_of {X : Type*} [MeasurableSpace X]
    {anchor : X → PhasePoint d} (hanchor : Measurable anchor)
    {parameters : X → Param} (hparameters : Measurable parameters) :
    Measurable (fun input => generalTreeContactFlux (anchor input) (parameters input)) := by
  have composed := (measurable_generalTreeContactFlux (d := d)).comp (hanchor.prodMk hparameters)
  exact composed

theorem measurable_generalTreeContactSecond_of {X : Type*} [MeasurableSpace X] (kind : AtomKind) (epsilon : ℝ)
    {anchor : X → PhasePoint d} (hanchor : Measurable anchor)
    {parameters : X → Param} (hparameters : Measurable parameters) :
    Measurable (fun input => generalTreeContactSecond epsilon (generalTreeSignedClock kind (parameters input).1)
      (anchor input) (parameters input)) := by
  have clock := (measurable_generalTreeSignedClock kind).comp hparameters.fst
  have composed := (measurable_generalTreeContactSecond (d := d) epsilon).comp
    (clock.prodMk (hanchor.prodMk hparameters))
  exact composed

/-! ## The step selection -/

variable (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)

/-- The anchored slot of the step at index `count`. -/
def generalTreeSlot (count : ℕ) (index : Fin M.atomCount) (pins : Finset M.Line) : Fin 2 :=
  if (actualBottomOwnerPair schedule presentations index).1 ∈ pins then 0
  else if (actualBottomOwnerPair schedule presentations index).2 ∈ pins then 1
  else if ∃ pin ∈ pins, prefixRep schedule presentations count pin =
      prefixRep schedule presentations count (actualBottomOwnerPair schedule presentations index).1 then 0
  else 1

/-- The anchor line in the selected slot. -/
def generalTreeAnchor (count : ℕ) (index : Fin M.atomCount) (pins : Finset M.Line) : M.Line :=
  if generalTreeSlot schedule presentations count index pins = 0 then
    (actualBottomOwnerPair schedule presentations index).1
  else (actualBottomOwnerPair schedule presentations index).2

/-- The other owner, pinned below the atom. -/
def generalTreeOther (count : ℕ) (index : Fin M.atomCount) (pins : Finset M.Line) : M.Line :=
  if generalTreeSlot schedule presentations count index pins = 0 then
    (actualBottomOwnerPair schedule presentations index).2
  else (actualBottomOwnerPair schedule presentations index).1

/-- **The pinned-line angular realization of the actual backward prefix.** -/
def generalTreeRealize (epsilon : ℝ) :
    (count : ℕ) → count ≤ M.atomCount → Finset M.Line → Lines → (Fin count → Param) →
      (Lines × Definition73GrowingHistoryPrefix d M count) × ℝ≥0∞
  | 0, _, _, base, _ => ((base, backwardZeroHistory path base), 1)
  | count + 1, bound, pins, base, parameters =>
      let index : Fin M.atomCount := ⟨count, Nat.lt_of_succ_le bound⟩
      let previous := fun (pins' : Finset M.Line) (base' : Lines) =>
        generalTreeRealize epsilon count (Nat.le_of_succ_le bound) pins' base'
          (fun earlier => parameters earlier.castSucc)
      let kind := M.atomKind (schedule.atomAt index)
      let slot := generalTreeSlot schedule presentations count index pins
      let anchor := generalTreeAnchor schedule presentations count index pins
      let other := generalTreeOther schedule presentations count index pins
      let last := parameters (Fin.last count)
      if (actualBottomOwnerPair schedule presentations index).1 ∈ pins ∨
          (actualBottomOwnerPair schedule presentations index).2 ∈ pins then
        generalTreeFreeCore previous (actualBottomOwnerPair schedule presentations index) other pins base slot
          (base anchor) (section14AngularDraw kind slot epsilon (base anchor) last)
      else
        let anchorPhase := (previous (insert other pins) base).1.1 anchor
        generalTreeContactCore previous (actualBottomOwnerPair schedule presentations index) other pins base
          (generalTreeContactOutput kind slot epsilon anchorPhase last)
          (generalTreeContactFlux anchorPhase last)
          (generalTreeContactSecond epsilon (generalTreeSignedClock kind last.1) anchorPhase last)

theorem generalTreeRealize_zero (epsilon : ℝ) (bound : 0 ≤ M.atomCount) (pins : Finset M.Line)
    (base : Lines) (parameters : Fin 0 → Param) :
    generalTreeRealize schedule path presentations epsilon 0 bound pins base parameters =
      ((base, backwardZeroHistory path base), 1) := rfl

theorem generalTreeRealize_succ (epsilon : ℝ) (count : ℕ) (bound : count + 1 ≤ M.atomCount)
    (pins : Finset M.Line) (base : Lines) (parameters : Fin (count + 1) → Param) :
    generalTreeRealize schedule path presentations epsilon (count + 1) bound pins base parameters =
      if (actualBottomOwnerPair schedule presentations ⟨count, Nat.lt_of_succ_le bound⟩).1 ∈ pins ∨
          (actualBottomOwnerPair schedule presentations ⟨count, Nat.lt_of_succ_le bound⟩).2 ∈ pins then
        generalTreeFreeCore
          (fun pins' base' => generalTreeRealize schedule path presentations epsilon count
            (Nat.le_of_succ_le bound) pins' base' (fun earlier => parameters earlier.castSucc))
          (actualBottomOwnerPair schedule presentations ⟨count, Nat.lt_of_succ_le bound⟩)
          (generalTreeOther schedule presentations count ⟨count, Nat.lt_of_succ_le bound⟩ pins) pins base
          (generalTreeSlot schedule presentations count ⟨count, Nat.lt_of_succ_le bound⟩ pins)
          (base (generalTreeAnchor schedule presentations count ⟨count, Nat.lt_of_succ_le bound⟩ pins))
          (section14AngularDraw (M.atomKind (schedule.atomAt ⟨count, Nat.lt_of_succ_le bound⟩))
            (generalTreeSlot schedule presentations count ⟨count, Nat.lt_of_succ_le bound⟩ pins) epsilon
            (base (generalTreeAnchor schedule presentations count ⟨count, Nat.lt_of_succ_le bound⟩ pins))
            (parameters (Fin.last count)))
      else
        generalTreeContactCore
          (fun pins' base' => generalTreeRealize schedule path presentations epsilon count
            (Nat.le_of_succ_le bound) pins' base' (fun earlier => parameters earlier.castSucc))
          (actualBottomOwnerPair schedule presentations ⟨count, Nat.lt_of_succ_le bound⟩)
          (generalTreeOther schedule presentations count ⟨count, Nat.lt_of_succ_le bound⟩ pins) pins base
          (generalTreeContactOutput (M.atomKind (schedule.atomAt ⟨count, Nat.lt_of_succ_le bound⟩))
            (generalTreeSlot schedule presentations count ⟨count, Nat.lt_of_succ_le bound⟩ pins) epsilon
            ((generalTreeRealize schedule path presentations epsilon count (Nat.le_of_succ_le bound)
              (insert (generalTreeOther schedule presentations count ⟨count, Nat.lt_of_succ_le bound⟩ pins) pins)
              base (fun earlier => parameters earlier.castSucc)).1.1
              (generalTreeAnchor schedule presentations count ⟨count, Nat.lt_of_succ_le bound⟩ pins))
            (parameters (Fin.last count)))
          (generalTreeContactFlux
            ((generalTreeRealize schedule path presentations epsilon count (Nat.le_of_succ_le bound)
              (insert (generalTreeOther schedule presentations count ⟨count, Nat.lt_of_succ_le bound⟩ pins) pins)
              base (fun earlier => parameters earlier.castSucc)).1.1
              (generalTreeAnchor schedule presentations count ⟨count, Nat.lt_of_succ_le bound⟩ pins))
            (parameters (Fin.last count)))
          (generalTreeContactSecond epsilon
            (generalTreeSignedClock (M.atomKind (schedule.atomAt ⟨count, Nat.lt_of_succ_le bound⟩))
              (parameters (Fin.last count)).1)
            ((generalTreeRealize schedule path presentations epsilon count (Nat.le_of_succ_le bound)
              (insert (generalTreeOther schedule presentations count ⟨count, Nat.lt_of_succ_le bound⟩ pins) pins)
              base (fun earlier => parameters earlier.castSucc)).1.1
              (generalTreeAnchor schedule presentations count ⟨count, Nat.lt_of_succ_le bound⟩ pins))
            (parameters (Fin.last count))) := rfl

/-- The anchor and the other line are the two owners, in the slot order. -/
theorem generalTreeAnchor_other_owners (count : ℕ) (index : Fin M.atomCount) (pins : Finset M.Line) :
    (generalTreeSlot schedule presentations count index pins = 0 ∧
      generalTreeAnchor schedule presentations count index pins = (actualBottomOwnerPair schedule presentations index).1 ∧
      generalTreeOther schedule presentations count index pins = (actualBottomOwnerPair schedule presentations index).2) ∨
    (generalTreeSlot schedule presentations count index pins = 1 ∧
      generalTreeAnchor schedule presentations count index pins = (actualBottomOwnerPair schedule presentations index).2 ∧
      generalTreeOther schedule presentations count index pins = (actualBottomOwnerPair schedule presentations index).1) := by
  unfold generalTreeAnchor generalTreeOther
  by_cases slot : generalTreeSlot schedule presentations count index pins = 0
  · exact Or.inl ⟨slot, ite_eq_left slot, ite_eq_left slot⟩
  · refine Or.inr ⟨?_, ite_eq_right slot, ite_eq_right slot⟩
    have := (generalTreeSlot schedule presentations count index pins).isLt
    apply Fin.ext
    have value : (generalTreeSlot schedule presentations count index pins).val ≠ 0 :=
      fun h => slot (Fin.ext h)
    change (generalTreeSlot schedule presentations count index pins).val = 1
    omega

/-! ## Measurability -/

theorem measurable_generalTreeFreeCore {count : ℕ} {X : Type*} [MeasurableSpace X]
    (previous : X → Finset M.Line → Lines → (Lines × Definition73GrowingHistoryPrefix d M count) × ℝ≥0∞)
    (hprevious : ∀ (pins' : Finset M.Line) {f : X → Lines}, Measurable f →
      Measurable (fun input => previous input pins' (f input)))
    (owners : M.Line × M.Line) (free : M.Line) (pins : Finset M.Line) (slot : Fin 2)
    {base : X → Lines} (hbase : Measurable base) {anchorPhase : X → PhasePoint d}
    (hanchor : Measurable anchorPhase)
    {draw : X → PhasePoint d × ((ℝ × (PhasePoint d × PhasePoint d)) × ℝ≥0∞)} (hdraw : Measurable draw) :
    Measurable (fun input => generalTreeFreeCore (previous input) owners free pins (base input) slot
      (anchorPhase input) (draw input)) := by
  have hpair : Measurable (fun input => topAtSlot slot (anchorPhase input) (draw input).1) := by
    unfold topAtSlot
    split_ifs
    · exact hanchor.prodMk hdraw.fst
    · exact hdraw.fst.prodMk hanchor
  have hnext : Measurable (fun input => Function.update (Function.update (base input) owners.1
      (draw input).2.1.2.1) owners.2 (draw input).2.1.2.2) :=
    (measurable_update' (a := owners.2)).comp
      (((measurable_update' (a := owners.1)).comp (hbase.prodMk hdraw.snd.fst.snd.fst)).prodMk
        hdraw.snd.fst.snd.snd)
  exact (measurable_generalTreeAssemble owners).comp
    ((hpair.prodMk (hdraw.snd.fst.fst.prodMk hdraw.snd.snd)).prodMk (hprevious (insert free pins) hnext))

theorem measurable_generalTreeContactCore {count : ℕ} {X : Type*} [MeasurableSpace X]
    (previous : X → Finset M.Line → Lines → (Lines × Definition73GrowingHistoryPrefix d M count) × ℝ≥0∞)
    (hprevious : ∀ (pins' : Finset M.Line) {f : X → Lines}, Measurable f →
      Measurable (fun input => previous input pins' (f input)))
    (owners : M.Line × M.Line) (other : M.Line) (pins : Finset M.Line)
    {base : X → Lines} (hbase : Measurable base)
    {output : X → ℝ × (PhasePoint d × PhasePoint d)} (houtput : Measurable output)
    {flux : X → ℝ≥0∞} (hflux : Measurable flux) {second : X → PhasePoint d} (hsecond : Measurable second) :
    Measurable (fun input => generalTreeContactCore (previous input) owners other pins (base input)
      (output input) (flux input) (second input)) := by
  have hnext : Measurable (fun input => Function.update (base input) other (second input)) :=
    (measurable_update' (a := other)).comp (hbase.prodMk hsecond)
  exact (measurable_generalTreeAssemble owners).comp
    ((houtput.snd.prodMk (houtput.fst.prodMk hflux)).prodMk (hprevious (insert other pins) hnext))

theorem measurable_generalTreeRealize (epsilon : ℝ) (count : ℕ) (bound : count ≤ M.atomCount)
    (pins : Finset M.Line) :
    Measurable (fun input : Lines × (Fin count → Param) =>
      generalTreeRealize schedule path presentations epsilon count bound pins input.1 input.2) := by
  induction count generalizing pins with
  | zero =>
      exact ((measurable_fst.prodMk ((measurable_backwardZeroHistory path).comp measurable_fst)).prodMk
        measurable_const)
  | succ count ih =>
      have hearlier : Measurable (fun input : Lines × (Fin (count + 1) → Param) =>
          fun earlier : Fin count => input.2 earlier.castSucc) :=
        Measurable.of_eval fun earlier => (measurable_pi_apply earlier.castSucc).comp measurable_snd
      have hlast : Measurable (fun input : Lines × (Fin (count + 1) → Param) => input.2 (Fin.last count)) :=
        (measurable_pi_apply (Fin.last count)).comp measurable_snd
      have hprevious : ∀ (pins' : Finset M.Line) {f : Lines × (Fin (count + 1) → Param) → Lines},
          Measurable f → Measurable (fun input => generalTreeRealize schedule path presentations epsilon count
            (Nat.le_of_succ_le bound) pins' (f input) (fun earlier => input.2 earlier.castSucc)) :=
        fun pins' _ hf => (ih (Nat.le_of_succ_le bound) pins').comp (hf.prodMk hearlier)
      let index : Fin M.atomCount := ⟨count, Nat.lt_of_succ_le bound⟩
      let kind := M.atomKind (schedule.atomAt index)
      let slot := generalTreeSlot schedule presentations count index pins
      let anchor := generalTreeAnchor schedule presentations count index pins
      let other := generalTreeOther schedule presentations count index pins
      let previous := fun (input : Lines × (Fin (count + 1) → Param)) (pins' : Finset M.Line) (base' : Lines) =>
        generalTreeRealize schedule path presentations epsilon count (Nat.le_of_succ_le bound) pins' base'
          (fun earlier => input.2 earlier.castSucc)
      have hbaseAnchor : Measurable (fun input : Lines × (Fin (count + 1) → Param) => input.1 anchor) :=
        (measurable_pi_apply anchor).comp measurable_fst
      have hdraw : Measurable (fun input : Lines × (Fin (count + 1) → Param) =>
          section14AngularDraw kind slot epsilon (input.1 anchor) (input.2 (Fin.last count))) :=
        measurable_section14AngularDraw_of kind slot epsilon hbaseAnchor hlast
      have hanchor : Measurable (fun input : Lines × (Fin (count + 1) → Param) =>
          (previous input (insert other pins) input.1).1.1 anchor) :=
        (measurable_pi_apply anchor).comp (hprevious (insert other pins) measurable_fst).fst.fst
      have houtput : Measurable (fun input : Lines × (Fin (count + 1) → Param) =>
          generalTreeContactOutput kind slot epsilon ((previous input (insert other pins) input.1).1.1 anchor)
            (input.2 (Fin.last count))) :=
        measurable_generalTreeContactOutput_of kind slot epsilon hanchor hlast
      have hflux : Measurable (fun input : Lines × (Fin (count + 1) → Param) =>
          generalTreeContactFlux ((previous input (insert other pins) input.1).1.1 anchor)
            (input.2 (Fin.last count))) :=
        measurable_generalTreeContactFlux_of hanchor hlast
      have hsecond : Measurable (fun input : Lines × (Fin (count + 1) → Param) =>
          generalTreeContactSecond epsilon (generalTreeSignedClock kind (input.2 (Fin.last count)).1)
            ((previous input (insert other pins) input.1).1.1 anchor) (input.2 (Fin.last count))) :=
        measurable_generalTreeContactSecond_of kind epsilon hanchor hlast
      have freeCase := measurable_generalTreeFreeCore previous hprevious
        (actualBottomOwnerPair schedule presentations index) other pins slot measurable_fst hbaseAnchor hdraw
      have contactCase := measurable_generalTreeContactCore previous hprevious
        (actualBottomOwnerPair schedule presentations index) other pins measurable_fst houtput hflux hsecond
      by_cases pinned : (actualBottomOwnerPair schedule presentations index).1 ∈ pins ∨
          (actualBottomOwnerPair schedule presentations index).2 ∈ pins
      · have eq : (fun input : Lines × (Fin (count + 1) → Param) =>
            generalTreeRealize schedule path presentations epsilon (count + 1) bound pins input.1 input.2) =
            (fun input => generalTreeFreeCore (previous input) (actualBottomOwnerPair schedule presentations index)
              other pins input.1 slot (input.1 anchor)
              (section14AngularDraw kind slot epsilon (input.1 anchor) (input.2 (Fin.last count)))) := by
          funext input
          rw [generalTreeRealize_succ, ite_eq_left pinned]
        rw [eq]
        exact freeCase
      · have eq : (fun input : Lines × (Fin (count + 1) → Param) =>
            generalTreeRealize schedule path presentations epsilon (count + 1) bound pins input.1 input.2) =
            (fun input => generalTreeContactCore (previous input) (actualBottomOwnerPair schedule presentations index)
              other pins input.1
              (generalTreeContactOutput kind slot epsilon ((previous input (insert other pins) input.1).1.1 anchor)
                (input.2 (Fin.last count)))
              (generalTreeContactFlux ((previous input (insert other pins) input.1).1.1 anchor)
                (input.2 (Fin.last count)))
              (generalTreeContactSecond epsilon (generalTreeSignedClock kind (input.2 (Fin.last count)).1)
                ((previous input (insert other pins) input.1).1.1 anchor) (input.2 (Fin.last count)))) := by
          funext input
          rw [generalTreeRealize_succ, ite_eq_right pinned]
        rw [eq]
        exact contactCase

/-! ## Locality -/

/-- **Locality.** The realized phase of a line at the level depends only on the
input phases of the lines in its class. -/
theorem generalTreeRealize_local (epsilon : ℝ) (count : ℕ) (bound : count ≤ M.atomCount)
    (pins : Finset M.Line) (base base' : Lines) (parameters : Fin count → Param) (line : M.Line)
    (agree : ∀ other, prefixRep schedule presentations count other =
      prefixRep schedule presentations count line → base other = base' other) :
    (generalTreeRealize schedule path presentations epsilon count bound pins base parameters).1.1 line =
      (generalTreeRealize schedule path presentations epsilon count bound pins base' parameters).1.1 line := by
  induction count generalizing pins base base' line with
  | zero => exact agree line rfl
  | succ count ih =>
      have lt : count < M.atomCount := Nat.lt_of_succ_le bound
      let index : Fin M.atomCount := ⟨count, lt⟩
      let o := actualBottomOwnerPair schedule presentations index
      have distinct : o.1 ≠ o.2 := actualBottomOwnerPair_distinct schedule path presentations index
      have up (a b : M.Line) (same : prefixRep schedule presentations count a =
          prefixRep schedule presentations count b) :
          prefixRep schedule presentations (count + 1) a = prefixRep schedule presentations (count + 1) b :=
        prefixRep_succ_eq_of_eq schedule presentations count same
      have joined : prefixRep schedule presentations (count + 1) o.1 =
          prefixRep schedule presentations (count + 1) o.2 := prefixRep_succ_owners schedule presentations count lt
      have slotCases := generalTreeAnchor_other_owners schedule presentations count index pins
      have anchorOwner : generalTreeAnchor schedule presentations count index pins = o.1 ∨
          generalTreeAnchor schedule presentations count index pins = o.2 := by
        rcases slotCases with ⟨_, h, _⟩ | ⟨_, h, _⟩
        · exact Or.inl h
        · exact Or.inr h
      have otherOwner : generalTreeOther schedule presentations count index pins = o.1 ∨
          generalTreeOther schedule presentations count index pins = o.2 := by
        rcases slotCases with ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact Or.inr h
        · exact Or.inl h
      have ownerUp (owner : M.Line) (isOwner : owner = o.1 ∨ owner = o.2) :
          prefixRep schedule presentations (count + 1) owner = prefixRep schedule presentations (count + 1) o.1 := by
        rcases isOwner with h | h
        · rw [h]
        · rw [h]
          exact joined.symm
      -- agreement on the joined class gives agreement of the anchor data
      have anchorAgree (inClass : prefixRep schedule presentations (count + 1) o.1 =
            prefixRep schedule presentations (count + 1) line) (pins' : Finset M.Line) :
          (generalTreeRealize schedule path presentations epsilon count (Nat.le_of_succ_le bound) pins' base
              (fun earlier => parameters earlier.castSucc)).1.1 (generalTreeAnchor schedule presentations count index pins) =
            (generalTreeRealize schedule path presentations epsilon count (Nat.le_of_succ_le bound) pins' base'
              (fun earlier => parameters earlier.castSucc)).1.1 (generalTreeAnchor schedule presentations count index pins) := by
        apply ih
        intro other' same'
        exact agree other' ((up other' _ same').trans ((ownerUp _ anchorOwner).trans inClass))
      have baseAnchor (inClass : prefixRep schedule presentations (count + 1) o.1 =
            prefixRep schedule presentations (count + 1) line) :
          base (generalTreeAnchor schedule presentations count index pins) =
            base' (generalTreeAnchor schedule presentations count index pins) :=
        agree _ ((ownerUp _ anchorOwner).trans inClass)
      rw [generalTreeRealize_succ, generalTreeRealize_succ]
      by_cases isOwnerLine : line = o.1 ∨ line = o.2
      · have inClass : prefixRep schedule presentations (count + 1) o.1 =
            prefixRep schedule presentations (count + 1) line := (ownerUp line isOwnerLine).symm
        have readUpdate {f g : Lines} {a b a' b' : PhasePoint d} (ha : a = a') (hb : b = b') :
            Function.update (Function.update f o.1 a) o.2 b line =
              Function.update (Function.update g o.1 a') o.2 b' line := by
          subst ha
          subst hb
          rcases isOwnerLine with h | h
          · rw [h, Function.update_of_ne distinct, Function.update_self, Function.update_of_ne distinct,
              Function.update_self]
          · rw [h, Function.update_self, Function.update_self]
        split_ifs
        · rw [generalTreeFreeCore_config, generalTreeFreeCore_config]
          exact readUpdate (by rw [baseAnchor inClass]) (by rw [baseAnchor inClass])
        · rw [generalTreeContactCore_config, generalTreeContactCore_config]
          exact readUpdate (by rw [anchorAgree inClass]) (by rw [anchorAgree inClass])
      · have notFirst : line ≠ o.1 := fun h => isOwnerLine (Or.inl h)
        have notSecond : line ≠ o.2 := fun h => isOwnerLine (Or.inr h)
        have ownerJoin (owner : M.Line) (isOwner : owner = o.1 ∨ owner = o.2)
            (same : prefixRep schedule presentations count owner = prefixRep schedule presentations count line) :
            prefixRep schedule presentations (count + 1) o.1 = prefixRep schedule presentations (count + 1) line :=
          (ownerUp owner isOwner).symm.trans (up owner line same)
        split_ifs
        · rw [generalTreeFreeCore_config, generalTreeFreeCore_config, Function.update_of_ne notSecond,
            Function.update_of_ne notFirst, Function.update_of_ne notSecond, Function.update_of_ne notFirst]
          apply ih
          intro other' same'
          by_cases isOwner : other' = o.1 ∨ other' = o.2
          · have inClass := ownerJoin other' isOwner same'
            rcases isOwner with h | h
            · rw [h, Function.update_of_ne distinct, Function.update_self, Function.update_of_ne distinct,
                Function.update_self, baseAnchor inClass]
            · rw [h, Function.update_self, Function.update_self, baseAnchor inClass]
          · have n1 : other' ≠ o.1 := fun h => isOwner (Or.inl h)
            have n2 : other' ≠ o.2 := fun h => isOwner (Or.inr h)
            rw [Function.update_of_ne n2, Function.update_of_ne n1, Function.update_of_ne n2,
              Function.update_of_ne n1]
            exact agree other' (up other' line same')
        · rw [generalTreeContactCore_config, generalTreeContactCore_config, Function.update_of_ne notSecond,
            Function.update_of_ne notFirst, Function.update_of_ne notSecond, Function.update_of_ne notFirst]
          apply ih
          intro other' same'
          by_cases isOther : other' = generalTreeOther schedule presentations count index pins
          · have inClass := ownerJoin other' (isOther ▸ otherOwner) same'
            rw [isOther, Function.update_self, Function.update_self, anchorAgree inClass]
          · rw [Function.update_of_ne isOther, Function.update_of_ne isOther]
            exact agree other' (up other' line same')

end

end Boltzmann.Molecule.Section14GeneralTree
