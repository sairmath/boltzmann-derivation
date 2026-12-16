module

public import Boltzmann.Estimates.Section92ActualCanonicalCThreeNativeEvent
public import Boltzmann.Molecule.MixedFixedRootCompositionTwoC
public import Boltzmann.Molecule.ActualMixedTwoNativeInsertion
public import Boltzmann.Molecule.Definition93OrientedTwoAtomCutCarriers

/-!
# The `{33A}` fold plumbing: `{2}` contact support and the distinct-layer near window

Locked arXiv:2408.07818v3: Proposition 9.1(1), (9.2)--(9.3), printed p. 75;
Proposition 9.3(1), (9.22) and its proof (9.26)--(9.29), printed pp. 78--79;
Definition 8.12 (the copied fixed ends), printed pp. 71--72; Definition
9.4(3b), (9.47), printed p. 83; the time domain (7.5), printed p. 63.

A good `{33A}` component `{m, n}` of the actual co-spine fold is refined into
two consecutive kept nodes: the `{2}` atom `n` is integrated first, then the
`{3}` atom `m`.  This module supplies two pieces of fold plumbing.

**(A) `{2}` contact support.**  At the fold node right after the kept `{2}`
step of `n` (any of the three kinds `twoC`, `sameSideTwo`, `mixedTwo`), the
lift is nonzero only where the two fixed-end lines of `n` meet: there is a
clock `t` in the atom's window `(a, b)` at which the two lines are at
distance `ε` (the radial equation of (9.3)), with the incoming orientation
`(v₀ - v₁) · ω < 0` of (9.3) (the outgoing orientation for a C atom whose
fixed ends are both top).  The two fixed-end values are written in the next
state's own edge variables: by Definition 8.12 each fixed end of the fixed
output copies the free-output anchor edge `copySource` of its affected class
(`copiedBoundary_eq_copySource`).  The support is DERIVED, not assumed: a
nonzero kernel integral has a parent of the step's own kernel with nonzero
previous lift and the same free reader (`KeptStep.ae_kernel_freeReader`);
the standing regular-contact support of that parent makes its fixed child a
regular collision state whose fixed ends are the copied free values
(`original_regular_outputs`), and the clock window is read at the same parent.
`lineContactEvent` is a closed (hence measurable) event containing this
support, in the shape consumed by the event step of
`Section92ActualThirtyThreeAFoldEvent`.  The integration with the tube
estimate (the node event `farEvent ∪ nearEvent`, the chart identification
with `contactEvent`, and the node cost) is `Section92ActualThirtyThreeANodeCost`.

**(C) Distinct layers, near half.**  If `ℓ[m] ≠ ℓ[n]` and the support has
`|t_m − t_n| < r`, the clock of `m` lies within `r` of the common layer
boundary `c = min(ℓ[m], ℓ[n]) · τ` (`near_clock_of_distinct_layers`; adjacency
is not needed).  The support of the `m` node is derived from the two layer
windows of the time domain (7.5) read at the `n` node's parent, and the fold
step at `m` is HUB's published step with the state-independent window
`(c − r, c + r)`, cost `ofReal (2 r) · collisionLocalizationMass γ d · C`.

Nonclaims: no tube/volume estimate of the contact event (the far half of
(9.22) and the first alternatives of (9.47) are not treated here), no
`{2}` kernel mass identity, no fold over a whole word, no rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualThirtyThreeAFoldSupport

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchorFree
open MixedFixedRootComposition MixedFixedRootComposition.Blocks ActualNativeFreeSpine
open GeneralCutRawStateRecovery
open Section92ActualCanonicalPrefixJoint
open scoped ENNReal InnerProductSpace

noncomputable section

/-! ## Lines of two particles -/

section Lines

variable {d : ℕ}

/-- The radial equation of (9.3): the lines `z₀`, `z₁` are at distance `ε`
at the clock `t`. -/
def LinesMeet (epsilon t : ℝ) (z₀ z₁ : PhasePoint d) : Prop :=
  ‖z₀.1 - z₁.1 + t • (z₀.2 - z₁.2)‖ = epsilon

/-- The incoming orientation `(v₀ - v₁) · ω < 0` of (9.3) at the clock `t`:
Definition 7.3's strict incoming branch. -/
def IncomingAt (t : ℝ) (z₀ z₁ : PhasePoint d) : Prop :=
  t ∈ definition73IncomingTimes (z₀.1 - z₁.1) (z₀.2 - z₁.2)

/-- The outgoing orientation `(v₀ - v₁) · ω > 0` at the clock `t`. -/
def OutgoingAt (t : ℝ) (z₀ z₁ : PhasePoint d) : Prop :=
  0 < ⟪z₀.2 - z₁.2, z₀.1 - z₁.1 + t • (z₀.2 - z₁.2)⟫_ℝ

private theorem swap_separation (t : ℝ) (z₀ z₁ : PhasePoint d) :
    z₁.1 - z₀.1 + t • (z₁.2 - z₀.2) = -(z₀.1 - z₁.1 + t • (z₀.2 - z₁.2)) := by
  module

private theorem swap_velocity (z₀ z₁ : PhasePoint d) : z₁.2 - z₀.2 = -(z₀.2 - z₁.2) := by
  module

theorem linesMeet_comm {epsilon t : ℝ} {z₀ z₁ : PhasePoint d} :
    LinesMeet epsilon t z₀ z₁ ↔ LinesMeet epsilon t z₁ z₀ := by
  unfold LinesMeet
  rw [swap_separation t z₀ z₁, norm_neg]

theorem incomingAt_comm {t : ℝ} {z₀ z₁ : PhasePoint d} :
    IncomingAt t z₀ z₁ ↔ IncomingAt t z₁ z₀ := by
  unfold IncomingAt definition73IncomingTimes
  simp only [Set.mem_ofPred_eq]
  rw [swap_separation t z₀ z₁, swap_velocity z₀ z₁, inner_neg_neg]

theorem outgoingAt_comm {t : ℝ} {z₀ z₁ : PhasePoint d} :
    OutgoingAt t z₀ z₁ ↔ OutgoingAt t z₁ z₀ := by
  unfold OutgoingAt
  rw [swap_separation t z₀ z₁, swap_velocity z₀ z₁, inner_neg_neg]

private theorem separation_eq (t : ℝ) (z₀ z₁ : PhasePoint d) :
    z₀.1 - z₁.1 + t • (z₀.2 - z₁.2) = (z₀.1 + t • z₀.2) - (z₁.1 + t • z₁.2) := by
  module

/-- The serial output of Definition 7.3 keeps both particle positions at the
collision clock (C: (7.3); O: (7.4)). -/
theorem serialOutput_positions (kind : AtomKind) (epsilon t : ℝ)
    (pair : PhasePoint d × PhasePoint d) :
    (definition73SerialOutput kind epsilon (t, pair)).1.1 +
        t • (definition73SerialOutput kind epsilon (t, pair)).1.2 =
      pair.1.1 + t • pair.1.2 ∧
    (definition73SerialOutput kind epsilon (t, pair)).2.1 +
        t • (definition73SerialOutput kind epsilon (t, pair)).2.2 =
      pair.2.1 + t • pair.2.2 := by
  cases kind with
  | C =>
      simp only [definition73SerialOutput]
      constructor <;> module
  | O => exact ⟨rfl, rfl⟩

/-- The C collision of Definition 7.3 reverses the orientation of the
relative motion at the contact: incoming lines leave outgoing. -/
theorem serialOutput_C_outgoing {epsilon : ℝ} (positive : 0 < epsilon) (t : ℝ)
    (pair : PhasePoint d × PhasePoint d)
    (radius : ‖pair.1.1 - pair.2.1 + t • (pair.1.2 - pair.2.2)‖ = epsilon)
    (incoming : IncomingAt t pair.1 pair.2) :
    OutgoingAt t (definition73SerialOutput .C epsilon (t, pair)).1
      (definition73SerialOutput .C epsilon (t, pair)).2 := by
  let s := pair.1.1 - pair.2.1 + t • (pair.1.2 - pair.2.2)
  let u := pair.1.2 - pair.2.2
  let w := epsilon⁻¹ • s
  let c := ⟪u, w⟫_ℝ
  have velocity : (definition73SerialOutput .C epsilon (t, pair)).1.2 -
      (definition73SerialOutput .C epsilon (t, pair)).2.2 = u - (2 * c) • w := by
    simp only [definition73SerialOutput, HardSphere.postVelocity, HardSphere.postPartnerVelocity,
      HardSphere.collisionCoefficient, definition73ContactNormal, u, c, w, s]
    module
  have separation : (definition73SerialOutput .C epsilon (t, pair)).1.1 -
      (definition73SerialOutput .C epsilon (t, pair)).2.1 +
        t • ((definition73SerialOutput .C epsilon (t, pair)).1.2 -
          (definition73SerialOutput .C epsilon (t, pair)).2.2) = s := by
    rw [separation_eq, (serialOutput_positions .C epsilon t pair).1,
      (serialOutput_positions .C epsilon t pair).2, ← separation_eq]
  have negative : ⟪u, s⟫_ℝ < 0 := incoming
  have square : ⟪s, s⟫_ℝ = epsilon ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    exact congrArg (fun r : ℝ => r ^ 2) radius
  have value : ⟪u - (2 * c) • w, s⟫_ℝ = -⟪u, s⟫_ℝ := by
    have nonzero : epsilon ≠ 0 := positive.ne'
    simp only [c, w, inner_sub_left, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      square]
    field_simp
    ring
  unfold OutgoingAt
  rw [separation, velocity, value]
  linarith

end Lines

/-! ## Regular contact at one atom -/

section Regular

variable {d : ℕ} {M : RawIncidence} {atom : M.Atom}

/-- The literal slot edges of one side of a presentation. -/
def slotEdge (P : M.Definition73AtomBranchPresentation atom) (side : Side) (slot : Fin 2) :
    M.Edge :=
  match side with
  | .bottom => P.bottomEdgeAtSlot slot
  | .top => P.topEdgeAtSlot slot

theorem incoming_slots (P : M.Definition73AtomBranchPresentation atom)
    (z : Definition73AllEdgePhaseConfiguration d M) :
    P.incomingPhasePair z = (z (P.bottomEdgeAtSlot 0), z (P.bottomEdgeAtSlot 1)) := by
  simp only [RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair,
    RawIncidence.Definition73AtomBranchPresentation.bottomEdgeAtSlot,
    RawIncidence.Definition73AtomBranchPresentation.bottomPortAtSlot_zero,
    RawIncidence.Definition73AtomBranchPresentation.bottomPortAtSlot_one]

theorem outgoing_slots (P : M.Definition73AtomBranchPresentation atom)
    (z : Definition73AllEdgePhaseConfiguration d M) :
    P.outgoingPhasePair z = (z (P.topEdgeAtSlot 0), z (P.topEdgeAtSlot 1)) := by
  simp only [RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair,
    RawIncidence.Definition73AtomBranchPresentation.topEdgeAtSlot,
    RawIncidence.Definition73AtomBranchPresentation.topPortAtSlot_zero,
    RawIncidence.Definition73AtomBranchPresentation.topPortAtSlot_one]

/-- At a regular contact of one atom (Definition 7.3), a line of the first
particle and a line of the second particle, each read on either side of the
atom, are at distance `ε` at the atom's clock. -/
theorem regular_lines_meet (P : M.Definition73AtomBranchPresentation atom) {epsilon : ℝ}
    {state : Definition73AllEdgeRealAssociatedVariables d M}
    (regular : state ∈ P.definition73RegularContactStateSet epsilon) (side₀ side₁ : Side) :
    LinesMeet epsilon (state.2 atom) (state.1 (slotEdge P side₀ 0))
      (state.1 (slotEdge P side₁ 1)) := by
  obtain ⟨_, radius, out⟩ := regular
  rw [incoming_slots] at radius out
  rw [outgoing_slots] at out
  have positions := serialOutput_positions (M.atomKind atom) epsilon (state.2 atom)
    (state.1 (P.bottomEdgeAtSlot 0), state.1 (P.bottomEdgeAtSlot 1))
  rw [← out] at positions
  have first : (state.1 (slotEdge P side₀ 0)).1 + state.2 atom • (state.1 (slotEdge P side₀ 0)).2 =
      (state.1 (P.bottomEdgeAtSlot 0)).1 + state.2 atom • (state.1 (P.bottomEdgeAtSlot 0)).2 := by
    cases side₀ with
    | bottom => rfl
    | top => exact positions.1
  have second : (state.1 (slotEdge P side₁ 1)).1 + state.2 atom • (state.1 (slotEdge P side₁ 1)).2 =
      (state.1 (P.bottomEdgeAtSlot 1)).1 + state.2 atom • (state.1 (P.bottomEdgeAtSlot 1)).2 := by
    cases side₁ with
    | bottom => rfl
    | top => exact positions.2
  unfold LinesMeet
  rw [separation_eq, first, second, ← separation_eq]
  exact radius

/-- The incoming pair of a regular contact has the incoming orientation. -/
theorem regular_incoming (P : M.Definition73AtomBranchPresentation atom) {epsilon : ℝ}
    {state : Definition73AllEdgeRealAssociatedVariables d M}
    (regular : state ∈ P.definition73RegularContactStateSet epsilon) :
    IncomingAt (state.2 atom) (state.1 (P.bottomEdgeAtSlot 0)) (state.1 (P.bottomEdgeAtSlot 1)) := by
  obtain ⟨incoming, _, _⟩ := regular
  rw [incoming_slots] at incoming
  exact incoming

/-- At an O atom the outgoing pair is the incoming pair (7.4). -/
theorem regular_O_top (P : M.Definition73AtomBranchPresentation atom) {epsilon : ℝ}
    {state : Definition73AllEdgeRealAssociatedVariables d M}
    (regular : state ∈ P.definition73RegularContactStateSet epsilon)
    (kind : M.atomKind atom = .O) :
    state.1 (P.topEdgeAtSlot 0) = state.1 (P.bottomEdgeAtSlot 0) ∧
      state.1 (P.topEdgeAtSlot 1) = state.1 (P.bottomEdgeAtSlot 1) := by
  obtain ⟨_, _, out⟩ := regular
  rw [incoming_slots, outgoing_slots, kind] at out
  exact ⟨congrArg Prod.fst out, congrArg Prod.snd out⟩

/-- At a C atom the outgoing pair of a regular contact has the outgoing
orientation. -/
theorem regular_C_outgoing (P : M.Definition73AtomBranchPresentation atom) {epsilon : ℝ}
    (positive : 0 < epsilon) {state : Definition73AllEdgeRealAssociatedVariables d M}
    (regular : state ∈ P.definition73RegularContactStateSet epsilon)
    (kind : M.atomKind atom = .C) :
    OutgoingAt (state.2 atom) (state.1 (P.topEdgeAtSlot 0)) (state.1 (P.topEdgeAtSlot 1)) := by
  obtain ⟨incoming, radius, out⟩ := regular
  rw [incoming_slots] at incoming radius out
  rw [outgoing_slots, kind] at out
  have key := serialOutput_C_outgoing positive (state.2 atom)
    (state.1 (P.bottomEdgeAtSlot 0), state.1 (P.bottomEdgeAtSlot 1)) radius incoming
  rw [← out] at key
  exact key

end Regular

/-! ## Definition 8.12: the copied fixed ends in the free variables -/

section Copy

variable (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)

/-- Definition 8.12: the free-output edge (the anchor of the affected
original class) whose value is copied to a fixed end of the fixed output of
a cut of a FULL molecule. It depends only on the combinatorics. -/
def copySource (full : data.IsFull)
    (edge : Definition73FixedEdge (generalCutOutputData data wf selection false).incidence) :
    (generalCutOutputData data wf selection true).incidence.Edge :=
  (generalCutAnchorFreeStar data wf selection (Classical.choose
    (fixedEdge_new_of_full data wf selection full
      (generalCutOutputFixedEdge data wf selection false edge)))).val

/-- The copied boundary of a free state reads that state at `copySource`. -/
theorem copiedBoundary_eq_copySource (full : data.IsFull) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence)
    (edge : Definition73FixedEdge (generalCutOutputData data wf selection false).incidence) :
    copiedBoundary data wf selection full d state edge =
      state.1 (copySource data wf selection full edge) := by
  obtain ⟨copy, named⟩ := Classical.choose_spec (fixedEdge_new_of_full data wf selection full
    (generalCutOutputFixedEdge data wf selection false edge))
  exact copiedBoundary_apply data wf selection full state edge _ copy named

end Copy

/-! ## A parent of the kept kernel witnesses a nonzero lift -/

section Witness

/-- A nonzero integral has a point where an almost-sure property holds and
the integrand is nonzero. -/
theorem exists_ne_zero_of_lintegral_ne_zero {X : Type*} [MeasurableSpace X]
    {mu : Measure X} {U : X → ℝ≥0∞} {P : X → Prop} (ae : ∀ᵐ x ∂mu, P x)
    (nonzero : (∫⁻ x, U x ∂mu) ≠ 0) : ∃ x, U x ≠ 0 ∧ P x := by
  by_contra none
  apply nonzero
  have zero : ∀ᵐ x ∂mu, U x = 0 := by
    filter_upwards [ae] with x hx
    by_contra other
    exact none ⟨x, other, hx⟩
  calc (∫⁻ x, U x ∂mu) = ∫⁻ _, 0 ∂mu := lintegral_congr_ae zero
    _ = 0 := lintegral_zero

/-- A nonzero normalized integral of ANY kept step of a co-spine has a parent
of that step's own kernel at which the integrand is nonzero and whose free
reader is the current free state. -/
theorem kept_parent_of_ne_zero {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom} (step : KeptStep data wf selection)
    (full : data.IsFull) {dimension : ℕ} (epsilon : ℝ) (c : ℝ≥0∞)
    (U : Definition73AllEdgeRealAssociatedVariables dimension data.incidence → ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension
      (generalCutOutputData data wf selection true).incidence)
    (nonzero : c * (∫⁻ parent, U parent ∂step.kernel full dimension epsilon free) ≠ 0) :
    ∃ parent, U parent ≠ 0 ∧
      ActualNativeKeptFreeReadback.freeReader data wf selection dimension parent = free :=
  exists_ne_zero_of_lintegral_ne_zero (step.ae_kernel_freeReader full dimension epsilon free)
    (right_ne_zero_of_mul nonzero)

/-- The actual fold version: a nonzero lift after a kept node has a parent of
the node's kernel with nonzero previous lift and the same free reader. -/
theorem after_kept_parent {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (selection : Finset R.data.incidence.Atom)
    (step : KeptStep R.data R.wf selection)
    (next : CoSpineOn (R.peel selection).data (R.peel selection).wf) (epsilon : ℝ)
    (current : CPSAt dimension R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection step next.1 next.2⟩)
    (F : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (scalar : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension (R.peel selection).data.incidence)
    (nonzero : (current.afterKept R selection step next epsilon).lift F scalar free ≠ 0) :
    ∃ parent, current.lift F scalar parent ≠ 0 ∧
      ActualNativeKeptFreeReadback.freeReader R.data R.wf selection dimension parent = free :=
  kept_parent_of_ne_zero step R.full epsilon _ (current.lift F scalar) free nonzero

/-- The free reader keeps every free clock at its original atom. -/
theorem freeReader_time {data : MoleculeData} (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) {dimension : ℕ}
    (parent : Definition73AllEdgeRealAssociatedVariables dimension data.incidence)
    (atom : (generalCutOutputData data wf selection true).incidence.Atom) :
    (ActualNativeKeptFreeReadback.freeReader data wf selection dimension parent).2 atom =
      parent.2 (generalCutOutputAtomEquiv data wf selection true atom).val := rfl

end Witness

/-! ## (A) The `{2}` contact support -/

section TwoContact

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "Free" => generalCutOutputData data wf S true
local notation "Fixed" => generalCutOutputData data wf S false
local notation "awf" => generalCutOutputData_wellFormed data wf S true
local notation "bwf" => generalCutOutputData_wellFormed data wf S false

/-- The fixed child of a regular parent whose free reader is `free` is a
regular collision state of the fixed output, with fixed ends the copied
values of `free` and with the parent's clock at the cut atom. -/
theorem copied_regular_child (full : data.IsFull) {dimension : ℕ} (epsilon : ℝ)
    (pB : (Fixed).incidence.Definition73AtomBranchPresentationFamily)
    (parent : Definition73AllEdgeRealAssociatedVariables dimension data.incidence)
    (regular : ∀ atom, parent ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (free : Definition73AllEdgeRealAssociatedVariables dimension (Free).incidence)
    (read : ActualNativeKeptFreeReadback.freeReader data wf S dimension parent = free) :
    let child := ActualNormalCFixedReadback.actualFixedReader data wf site parent
    (∀ atom, child ∈ (pB atom).definition73RegularContactStateSet epsilon) ∧
      (∀ edge : Definition73FixedEdge (Fixed).incidence,
        child.1 edge.val = free.1 (copySource data wf S full edge)) ∧
      ∀ atom, child.2 atom = parent.2 site := by
  intro child
  obtain ⟨_, fixedRegular, copied⟩ := original_regular_outputs data wf S full
    (canonicalFamily wf) (canonicalFamily awf) pB epsilon parent regular
  refine ⟨fixedRegular, fun edge => ?_, fun atom =>
    ActualNormalCFixedReadback.actualFixedReader_time data wf site parent atom⟩
  have value := copied edge
  change child.1 edge.val = copiedBoundary data wf S full dimension
    (ActualNativeKeptFreeReadback.freeReader data wf S dimension parent) edge at value
  rw [value, read, copiedBoundary_eq_copySource]

private theorem only_atom (sole : (Fixed).incidence.Atom)
    (allAtoms : (Finset.univ : Finset (Fixed).incidence.Atom) = {sole})
    (other : (Fixed).incidence.Atom) : other = sole :=
  Finset.mem_singleton.mp (allAtoms ▸ Finset.mem_univ other)

private theorem pair_cases {α : Type*} {x y a b : α} (hx : x = a ∨ x = b)
    (hy : y = a ∨ y = b) (ne : x ≠ y) : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact absurd (hx.trans hy.symm) ne
  · exact Or.inl ⟨hx, hy⟩
  · exact Or.inr ⟨hx, hy⟩
  · exact absurd (hx.trans hy.symm) ne

private theorem single_atom_top_edge {M : RawIncidence} (atom : M.Atom)
    (onlyAtom : ∀ other : M.Atom, other = atom)
    (noEmpty : ∀ edge : M.Edge, M.edgeForm edge ≠ .emptyEnd)
    (P : M.Definition73AtomBranchPresentation atom) (edge : M.Edge) (top : M.IsTopEnd edge) :
    edge = P.topEdgeAtSlot 0 ∨ edge = P.topEdgeAtSlot 1 := by
  rcases ((M.isTopEnd_iff edge).mp top).2 with empty | ⟨port, member, atSide⟩
  · exact False.elim (noEmpty edge empty)
  · have portMember := (M.mem_topPortsAt atom port).mpr ⟨onlyAtom _, atSide⟩
    have incident := (M.mem_portsOfEdge edge port).mp member
    rcases P.top_exhaustive port portMember with first | second
    · exact Or.inl (incident.symm.trans (congrArg M.portEdge first))
    · exact Or.inr (incident.symm.trans (congrArg M.portEdge second))

private theorem fixed_atom_kind (atom : (Fixed).incidence.Atom) :
    (Fixed).incidence.atomKind atom = data.incidence.atomKind site := by
  rw [generalCutOutput_atomKind data wf S false atom,
    ActualNormalCFixedReadback.fixedAtom_original data wf site atom]
  rfl

/-- **Contact lines of the C `{2}` leaf.**  For a regular parent of the
`twoC` node whose free reader is `free`, the two fixed-end lines of the
`{2}` atom, read at their copied free edges, meet at distance `ε` at the
parent's clock of the atom: incoming when both fixed ends are bottom,
outgoing when both are top. -/
theorem twoC_fixed_lines (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsTwo Finset.univ Finset.univ) (side : Side)
    (bottomShape : side = .bottom → ∀ edge : (Fixed).incidence.Edge,
      edge ∈ (Fixed).incidence.fixedEndEdges ↔ (Fixed).incidence.IsBottomEnd edge)
    (topShape : side = .top → ∀ edge : (Fixed).incidence.Edge,
      edge ∈ (Fixed).incidence.fixedEndEdges ↔ (Fixed).incidence.IsTopEnd edge)
    {dimension : ℕ} (epsilon : ℝ) (positive : 0 < epsilon)
    (parent : Definition73AllEdgeRealAssociatedVariables dimension data.incidence)
    (regular : ∀ atom, parent ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (free : Definition73AllEdgeRealAssociatedVariables dimension (Free).incidence)
    (read : ActualNativeKeptFreeReadback.freeReader data wf S dimension parent = free)
    (f₀ f₁ : Definition73FixedEdge (Fixed).incidence) (distinct : f₀.val ≠ f₁.val) :
    LinesMeet epsilon (parent.2 site) (free.1 (copySource data wf S full f₀))
        (free.1 (copySource data wf S full f₁)) ∧
      (side = .bottom → IncomingAt (parent.2 site) (free.1 (copySource data wf S full f₀))
        (free.1 (copySource data wf S full f₁))) ∧
      (side = .top → OutgoingAt (parent.2 site) (free.1 (copySource data wf S full f₀))
        (free.1 (copySource data wf S full f₁))) := by
  obtain ⟨sole, allAtoms, _⟩ := shape
  have onlyAtom := only_atom data wf site sole allAtoms
  let P := canonicalFamily bwf sole
  obtain ⟨childRegular, childCopied, childTime⟩ := copied_regular_child data wf site full epsilon
    (canonicalFamily bwf) parent regular free read
  have regularAt := childRegular sole
  have clock := childTime sole
  have kindAt : (Fixed).incidence.atomKind sole = .C :=
    (fixed_atom_kind data wf site sole).trans kind
  rw [← childCopied f₀, ← childCopied f₁, ← clock]
  have noEmpty := ReviewerP814MixedTwoNativeInsertion.fixed_output_no_empty data wf S
  cases side with
  | bottom =>
      have slots (f : Definition73FixedEdge (Fixed).incidence) :
          f.val = P.bottomEdgeAtSlot 0 ∨ f.val = P.bottomEdgeAtSlot 1 :=
        (OrientedTwoAtomCutCarriers.single_atom_bottom_shape (bwf).linePathWellFormed
          (bwf).parentAcyclic sole onlyAtom noEmpty P f.val).mp
            ((bottomShape rfl f.val).mp f.property)
      have meet := regular_lines_meet P regularAt .bottom .bottom
      have incoming := regular_incoming P regularAt
      rcases pair_cases (slots f₀) (slots f₁) distinct with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
      · rw [h₀, h₁]
        exact ⟨meet, fun _ => incoming, fun same => absurd same (by decide)⟩
      · rw [h₀, h₁]
        exact ⟨linesMeet_comm.mp meet, fun _ => incomingAt_comm.mp incoming,
          fun same => absurd same (by decide)⟩
  | top =>
      have slots (f : Definition73FixedEdge (Fixed).incidence) :
          f.val = P.topEdgeAtSlot 0 ∨ f.val = P.topEdgeAtSlot 1 :=
        single_atom_top_edge sole onlyAtom noEmpty P f.val ((topShape rfl f.val).mp f.property)
      have meet := regular_lines_meet P regularAt .top .top
      have outgoing := regular_C_outgoing P positive regularAt kindAt
      rcases pair_cases (slots f₀) (slots f₁) distinct with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
      · rw [h₀, h₁]
        exact ⟨meet, fun same => absurd same (by decide), fun _ => outgoing⟩
      · rw [h₀, h₁]
        exact ⟨linesMeet_comm.mp meet, fun same => absurd same (by decide),
          fun _ => outgoingAt_comm.mp outgoing⟩

/-- **Contact lines of an O `{2}` leaf with both fixed ends on one side.**
At an O atom both fixed-end lines are incoming lines (7.4). -/
theorem sameSide_fixed_lines (full : data.IsFull) (kind : data.incidence.atomKind site = .O)
    (shape : (Fixed).incidence.PieceIsTwo Finset.univ Finset.univ)
    (sameSide :
      (∀ edge : (Fixed).incidence.Edge,
        edge ∈ (Fixed).incidence.fixedEndEdges ↔ (Fixed).incidence.IsBottomEnd edge) ∨
      (∀ edge : (Fixed).incidence.Edge,
        edge ∈ (Fixed).incidence.fixedEndEdges ↔ (Fixed).incidence.IsTopEnd edge))
    {dimension : ℕ} (epsilon : ℝ)
    (parent : Definition73AllEdgeRealAssociatedVariables dimension data.incidence)
    (regular : ∀ atom, parent ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (free : Definition73AllEdgeRealAssociatedVariables dimension (Free).incidence)
    (read : ActualNativeKeptFreeReadback.freeReader data wf S dimension parent = free)
    (f₀ f₁ : Definition73FixedEdge (Fixed).incidence) (distinct : f₀.val ≠ f₁.val) :
    LinesMeet epsilon (parent.2 site) (free.1 (copySource data wf S full f₀))
        (free.1 (copySource data wf S full f₁)) ∧
      IncomingAt (parent.2 site) (free.1 (copySource data wf S full f₀))
        (free.1 (copySource data wf S full f₁)) := by
  obtain ⟨sole, allAtoms, _⟩ := shape
  have onlyAtom := only_atom data wf site sole allAtoms
  let P := canonicalFamily bwf sole
  obtain ⟨childRegular, childCopied, childTime⟩ := copied_regular_child data wf site full epsilon
    (canonicalFamily bwf) parent regular free read
  have regularAt := childRegular sole
  have clock := childTime sole
  have kindAt : (Fixed).incidence.atomKind sole = .O :=
    (fixed_atom_kind data wf site sole).trans kind
  rw [← childCopied f₀, ← childCopied f₁, ← clock]
  have noEmpty := ReviewerP814MixedTwoNativeInsertion.fixed_output_no_empty data wf S
  have incoming := regular_incoming P regularAt
  rcases sameSide with bottomShape | topShape
  · have slots (f : Definition73FixedEdge (Fixed).incidence) :
        f.val = P.bottomEdgeAtSlot 0 ∨ f.val = P.bottomEdgeAtSlot 1 :=
      (OrientedTwoAtomCutCarriers.single_atom_bottom_shape (bwf).linePathWellFormed
        (bwf).parentAcyclic sole onlyAtom noEmpty P f.val).mp ((bottomShape f.val).mp f.property)
    have meet := regular_lines_meet P regularAt .bottom .bottom
    rcases pair_cases (slots f₀) (slots f₁) distinct with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · rw [h₀, h₁]
      exact ⟨meet, incoming⟩
    · rw [h₀, h₁]
      exact ⟨linesMeet_comm.mp meet, incomingAt_comm.mp incoming⟩
  · have slots (f : Definition73FixedEdge (Fixed).incidence) :
        f.val = P.topEdgeAtSlot 0 ∨ f.val = P.topEdgeAtSlot 1 :=
      single_atom_top_edge sole onlyAtom noEmpty P f.val ((topShape f.val).mp f.property)
    have meet := regular_lines_meet P regularAt .top .top
    have same := regular_O_top P regularAt kindAt
    have topIncoming : IncomingAt ((ActualNormalCFixedReadback.actualFixedReader data wf site
        parent).2 sole)
        ((ActualNormalCFixedReadback.actualFixedReader data wf site parent).1 (P.topEdgeAtSlot 0))
        ((ActualNormalCFixedReadback.actualFixedReader data wf site parent).1
          (P.topEdgeAtSlot 1)) := by
      rw [same.1, same.2]
      exact incoming
    rcases pair_cases (slots f₀) (slots f₁) distinct with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · rw [h₀, h₁]
      exact ⟨meet, topIncoming⟩
    · rw [h₀, h₁]
      exact ⟨linesMeet_comm.mp meet, incomingAt_comm.mp topIncoming⟩

/-- **Contact lines of the O `{2}` leaf with one top and one bottom fixed
end.**  The factory presentation puts the fixed ends at top slot 0 and
bottom slot 1 (two different particles); at an O atom both are incoming
lines (7.4). -/
theorem mixed_fixed_lines (full : data.IsFull)
    (shape : (Fixed).incidence.PieceIsTwo Finset.univ Finset.univ)
    (upper lower : (Fixed).incidence.Port)
    (upperSide : (Fixed).incidence.portSide upper = .top)
    (lowerSide : (Fixed).incidence.portSide lower = .bottom)
    (upperFixed : (Fixed).incidence.edgeForm ((Fixed).incidence.portEdge upper) =
      .nonemptyEnd .fixed)
    (lowerFixed : (Fixed).incidence.edgeForm ((Fixed).incidence.portEdge lower) =
      .nonemptyEnd .fixed)
    {dimension : ℕ} (epsilon : ℝ)
    (parent : Definition73AllEdgeRealAssociatedVariables dimension data.incidence)
    (regular : ∀ atom, parent ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (free : Definition73AllEdgeRealAssociatedVariables dimension (Free).incidence)
    (read : ActualNativeKeptFreeReadback.freeReader data wf S dimension parent = free)
    (f₀ f₁ : Definition73FixedEdge (Fixed).incidence) (distinct : f₀.val ≠ f₁.val) :
    LinesMeet epsilon (parent.2 site) (free.1 (copySource data wf S full f₀))
        (free.1 (copySource data wf S full f₁)) ∧
      IncomingAt (parent.2 site) (free.1 (copySource data wf S full f₀))
        (free.1 (copySource data wf S full f₁)) := by
  obtain ⟨one, pB, kindAt, _, _, fixedShape, _⟩ :=
    ReviewerP814MixedTwoNativeInsertion.exists_actual_mixed_two_family data wf S
      (canonicalSchedule bwf) shape upper lower upperSide lowerSide upperFixed lowerFixed
  let atom := (canonicalSchedule bwf).atomAt (Fin.cast one.symm (0 : Fin 1))
  let P := pB atom
  obtain ⟨childRegular, childCopied, childTime⟩ := copied_regular_child data wf site full epsilon
    pB parent regular free read
  have regularAt := childRegular atom
  have clock := childTime atom
  rw [← childCopied f₀, ← childCopied f₁, ← clock]
  have meet := regular_lines_meet P regularAt .top .bottom
  have same := regular_O_top P regularAt kindAt
  have incoming : IncomingAt ((ActualNormalCFixedReadback.actualFixedReader data wf site
      parent).2 atom)
      ((ActualNormalCFixedReadback.actualFixedReader data wf site parent).1 (P.topEdgeAtSlot 0))
      ((ActualNormalCFixedReadback.actualFixedReader data wf site parent).1
        (P.bottomEdgeAtSlot 1)) := by
    rw [same.1]
    exact regular_incoming P regularAt
  have slots (f : Definition73FixedEdge (Fixed).incidence) :
      f.val = P.topEdgeAtSlot 0 ∨ f.val = P.bottomEdgeAtSlot 1 :=
    (fixedShape f.val).mp f.property
  rcases pair_cases (slots f₀) (slots f₁) distinct with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rw [h₀, h₁]
    exact ⟨meet, incoming⟩
  · rw [h₀, h₁]
    exact ⟨linesMeet_comm.mp meet, incomingAt_comm.mp incoming⟩

end TwoContact

/-! ## The contact event in the next free state -/

section Event

variable {d : ℕ}

/-- The contact of the two fixed ends of a `{2}` atom read in the next free
state: at the clock `t`, the lines of the copied values of any two distinct
fixed ends meet at distance `ε`, with the orientation `orient`. -/
def FixedLinesContact (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (full : data.IsFull) (epsilon t : ℝ)
    (orient : ℝ → PhasePoint d → PhasePoint d → Prop)
    (free : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence) : Prop :=
  ∀ f₀ f₁ : Definition73FixedEdge (generalCutOutputData data wf selection false).incidence,
    f₀.val ≠ f₁.val →
      LinesMeet epsilon t (free.1 (copySource data wf selection full f₀))
          (free.1 (copySource data wf selection full f₁)) ∧
        orient t (free.1 (copySource data wf selection full f₀))
          (free.1 (copySource data wf selection full f₁))

/-- The orientation of the fixed-end lines of the C `{2}` leaf: incoming for
two bottom fixed ends, outgoing for two top fixed ends. -/
def twoCOrientation (side : Side) : ℝ → PhasePoint d → PhasePoint d → Prop :=
  match side with
  | .bottom => IncomingAt
  | .top => OutgoingAt

/-- The closed set of pairs of lines meeting at distance `ε` at some clock
of the closed window `[a, b]`. -/
def lineContactPairs (epsilon a b : ℝ) : Set (PhasePoint d × PhasePoint d) :=
  {pair | ∃ t ∈ Set.Icc a b, LinesMeet epsilon t pair.1 pair.2}

theorem isClosed_lineContactPairs (epsilon a b : ℝ) :
    IsClosed (lineContactPairs (d := d) epsilon a b) := by
  haveI : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have closed : IsClosed {p : (PhasePoint d × PhasePoint d) × Set.Icc a b |
      ‖p.1.1.1 - p.1.2.1 + (p.2 : ℝ) • (p.1.1.2 - p.1.2.2)‖ = epsilon} :=
    isClosed_eq (by fun_prop) continuous_const
  have image := isClosedMap_fst_of_compactSpace _ closed
  convert image using 1
  ext pair
  constructor
  · rintro ⟨t, member, meet⟩
    exact ⟨(pair, ⟨t, member⟩), meet, rfl⟩
  · rintro ⟨⟨other, t⟩, meet, rfl⟩
    exact ⟨t, t.2, meet⟩

theorem measurableSet_lineContactPairs (epsilon a b : ℝ) :
    MeasurableSet (lineContactPairs (d := d) epsilon a b) :=
  (isClosed_lineContactPairs epsilon a b).measurableSet

/-- The measurable event, on the states of a molecule, that the lines of two
given edges meet at distance `ε` at some clock of `[a, b]`. -/
def lineContactEvent {M : RawIncidence} (epsilon a b : ℝ) (e₀ e₁ : M.Edge) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  (fun state => (state.1 e₀, state.1 e₁)) ⁻¹' lineContactPairs epsilon a b

theorem measurableSet_lineContactEvent {M : RawIncidence} (epsilon a b : ℝ) (e₀ e₁ : M.Edge) :
    MeasurableSet (lineContactEvent (d := d) epsilon a b e₀ e₁) :=
  (measurableSet_lineContactPairs epsilon a b).preimage
    (((measurable_pi_apply e₀).comp measurable_fst).prodMk
      ((measurable_pi_apply e₁).comp measurable_fst))

/-- A `{2}` contact at a clock of `(a, b)` puts the free state in the closed
contact event of any two distinct copied fixed ends. -/
theorem fixedLinesContact_mem_event (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (full : data.IsFull) (epsilon a b : ℝ)
    (orient : ℝ → PhasePoint d → PhasePoint d → Prop)
    (free : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence)
    (contact : ∃ t ∈ Set.Ioo a b,
      FixedLinesContact data wf selection full epsilon t orient free)
    (f₀ f₁ : Definition73FixedEdge (generalCutOutputData data wf selection false).incidence)
    (distinct : f₀.val ≠ f₁.val) :
    free ∈ lineContactEvent epsilon a b (copySource data wf selection full f₀)
      (copySource data wf selection full f₁) := by
  obtain ⟨t, window, lines⟩ := contact
  exact ⟨t, Set.Ioo_subset_Icc_self window, (lines f₀ f₁ distinct).1⟩

end Event

/-! ## (A) at the actual fold nodes right after a kept `{2}` step -/

section FoldTwo

variable {target : MoleculeData} {dimension : ℕ}

/-- **(A), C `{2}` node, parent form.**  A nonzero lift right after the kept
`twoC` node has a parent of the node's own kernel with nonzero previous lift,
the same free reader, and the fixed-end contact of the `{2}` atom at the
parent's clock of the atom. -/
theorem twoC_after_kept_contact_parent (R : FreeRemainder target) (site : R.data.incidence.Atom)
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
    (scalar : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension
      (R.peel (Finset.univ.erase site)).data.incidence)
    (nonzero : (current.afterKept R (Finset.univ.erase site)
      (.twoC site kind shape side sideShape) next epsilon).lift F scalar free ≠ 0) :
    ∃ parent, current.lift F scalar parent ≠ 0 ∧
      ActualNativeKeptFreeReadback.freeReader R.data R.wf (Finset.univ.erase site)
        dimension parent = free ∧
      FixedLinesContact R.data R.wf (Finset.univ.erase site) R.full epsilon (parent.2 site)
        (twoCOrientation side) free := by
  obtain ⟨parent, liftNonzero, read⟩ := after_kept_parent R (Finset.univ.erase site)
    (.twoC site kind shape side sideShape) next epsilon current F scalar free nonzero
  refine ⟨parent, liftNonzero, read, fun f₀ f₁ distinct => ?_⟩
  have lines := twoC_fixed_lines R.data R.wf site R.full kind shape side
    (fun same => by subst same; exact sideShape) (fun same => by subst same; exact sideShape)
    epsilon positive parent (supported scalar parent liftNonzero) free read f₀ f₁ distinct
  refine ⟨lines.1, ?_⟩
  cases side with
  | bottom => exact lines.2.1 rfl
  | top => exact lines.2.2 rfl

/-- **(A), C `{2}` node, window form.**  With the clock window of the `{2}`
atom read at the previous node, a nonzero lift after the kept `twoC` node
forces the contact of the two fixed-end lines at a clock of `(a, b)`. -/
theorem twoC_after_kept_contact (R : FreeRemainder target) (site : R.data.incidence.Atom)
    (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
      false).incidence.PieceIsTwo Finset.univ Finset.univ)
    (side : Side) {sideShape : _}
    (next : CoSpineOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .kept (Finset.univ.erase site) (.twoC site kind shape side sideShape) next.1 next.2⟩)
    (epsilon a b : ℝ) (positive : 0 < epsilon)
    (F : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (supported : ∀ scalar parent, current.lift F scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (clock : ∀ scalar parent, current.lift F scalar parent ≠ 0 → parent.2 site ∈ Set.Ioo a b)
    (scalar : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension
      (R.peel (Finset.univ.erase site)).data.incidence)
    (nonzero : (current.afterKept R (Finset.univ.erase site)
      (.twoC site kind shape side sideShape) next epsilon).lift F scalar free ≠ 0) :
    ∃ t ∈ Set.Ioo a b,
      FixedLinesContact R.data R.wf (Finset.univ.erase site) R.full epsilon t
        (twoCOrientation side) free := by
  obtain ⟨parent, liftNonzero, _, lines⟩ := twoC_after_kept_contact_parent R site kind shape
    side next current epsilon positive F supported scalar free nonzero
  exact ⟨parent.2 site, clock scalar parent liftNonzero, lines⟩

/-- **(A), same-side O `{2}` node, parent form.** -/
theorem sameSideTwo_after_kept_contact_parent {child : MoleculeData}
    (R : FreeRemainder target) (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsTwo Finset.univ Finset.univ)
    (sameSide :
      (∀ edge : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
          false).incidence.Edge,
        edge ∈ (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
          false).incidence.fixedEndEdges ↔
        (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
          false).incidence.IsBottomEnd edge) ∨
      (∀ edge : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
          false).incidence.Edge,
        edge ∈ (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
          false).incidence.fixedEndEdges ↔
        (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
          false).incidence.IsTopEnd edge))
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
    (scalar : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension
      (R.peel (Finset.univ.erase deletion.site.atom)).data.incidence)
    (nonzero : (current.afterKept R (Finset.univ.erase deletion.site.atom)
      (.sameSideTwo deletion shape sameSide) next epsilon).lift F scalar free ≠ 0) :
    ∃ parent, current.lift F scalar parent ≠ 0 ∧
      ActualNativeKeptFreeReadback.freeReader R.data R.wf
        (Finset.univ.erase deletion.site.atom) dimension parent = free ∧
      FixedLinesContact R.data R.wf (Finset.univ.erase deletion.site.atom) R.full epsilon
        (parent.2 deletion.site.atom) IncomingAt free := by
  obtain ⟨parent, liftNonzero, read⟩ := after_kept_parent R
    (Finset.univ.erase deletion.site.atom) (.sameSideTwo deletion shape sameSide) next epsilon
    current F scalar free nonzero
  exact ⟨parent, liftNonzero, read, fun f₀ f₁ distinct =>
    sameSide_fixed_lines R.data R.wf deletion.site.atom R.full deletion.site.isO shape sameSide
      epsilon parent (supported scalar parent liftNonzero) free read f₀ f₁ distinct⟩

/-- **(A), same-side O `{2}` node, window form.** -/
theorem sameSideTwo_after_kept_contact {child : MoleculeData}
    (R : FreeRemainder target) (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsTwo Finset.univ Finset.univ)
    (sameSide :
      (∀ edge : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
          false).incidence.Edge,
        edge ∈ (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
          false).incidence.fixedEndEdges ↔
        (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
          false).incidence.IsBottomEnd edge) ∨
      (∀ edge : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
          false).incidence.Edge,
        edge ∈ (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
          false).incidence.fixedEndEdges ↔
        (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
          false).incidence.IsTopEnd edge))
    (next : CoSpineOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .kept (Finset.univ.erase deletion.site.atom) (.sameSideTwo deletion shape sameSide)
          next.1 next.2⟩)
    (epsilon a b : ℝ)
    (F : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (supported : ∀ scalar parent, current.lift F scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (clock : ∀ scalar parent, current.lift F scalar parent ≠ 0 →
      parent.2 deletion.site.atom ∈ Set.Ioo a b)
    (scalar : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension
      (R.peel (Finset.univ.erase deletion.site.atom)).data.incidence)
    (nonzero : (current.afterKept R (Finset.univ.erase deletion.site.atom)
      (.sameSideTwo deletion shape sameSide) next epsilon).lift F scalar free ≠ 0) :
    ∃ t ∈ Set.Ioo a b,
      FixedLinesContact R.data R.wf (Finset.univ.erase deletion.site.atom) R.full epsilon t
        IncomingAt free := by
  obtain ⟨parent, liftNonzero, _, lines⟩ := sameSideTwo_after_kept_contact_parent R deletion
    shape sameSide next current epsilon F supported scalar free nonzero
  exact ⟨parent.2 deletion.site.atom, clock scalar parent liftNonzero, lines⟩

/-- **(A), top/bottom O `{2}` node, parent form.** -/
theorem mixedTwo_after_kept_contact_parent {child : MoleculeData}
    (R : FreeRemainder target) (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsTwo Finset.univ Finset.univ)
    (upper lower : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.Port)
    (upperSide : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.portSide upper = .top)
    (lowerSide : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.portSide lower = .bottom)
    (upperFixed : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.edgeForm ((generalCutOutputData R.data R.wf
        (Finset.univ.erase deletion.site.atom) false).incidence.portEdge upper) =
          .nonemptyEnd .fixed)
    (lowerFixed : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.edgeForm ((generalCutOutputData R.data R.wf
        (Finset.univ.erase deletion.site.atom) false).incidence.portEdge lower) =
          .nonemptyEnd .fixed)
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
    (scalar : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension
      (R.peel (Finset.univ.erase deletion.site.atom)).data.incidence)
    (nonzero : (current.afterKept R (Finset.univ.erase deletion.site.atom)
      (.mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed)
      next epsilon).lift F scalar free ≠ 0) :
    ∃ parent, current.lift F scalar parent ≠ 0 ∧
      ActualNativeKeptFreeReadback.freeReader R.data R.wf
        (Finset.univ.erase deletion.site.atom) dimension parent = free ∧
      FixedLinesContact R.data R.wf (Finset.univ.erase deletion.site.atom) R.full epsilon
        (parent.2 deletion.site.atom) IncomingAt free := by
  obtain ⟨parent, liftNonzero, read⟩ := after_kept_parent R
    (Finset.univ.erase deletion.site.atom)
    (.mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed) next epsilon
    current F scalar free nonzero
  exact ⟨parent, liftNonzero, read, fun f₀ f₁ distinct =>
    mixed_fixed_lines R.data R.wf deletion.site.atom R.full shape upper lower upperSide lowerSide
      upperFixed lowerFixed epsilon parent (supported scalar parent liftNonzero) free read
      f₀ f₁ distinct⟩

/-- **(A), top/bottom O `{2}` node, window form.** -/
theorem mixedTwo_after_kept_contact {child : MoleculeData}
    (R : FreeRemainder target) (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsTwo Finset.univ Finset.univ)
    (upper lower : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.Port)
    (upperSide : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.portSide upper = .top)
    (lowerSide : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.portSide lower = .bottom)
    (upperFixed : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.edgeForm ((generalCutOutputData R.data R.wf
        (Finset.univ.erase deletion.site.atom) false).incidence.portEdge upper) =
          .nonemptyEnd .fixed)
    (lowerFixed : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.edgeForm ((generalCutOutputData R.data R.wf
        (Finset.univ.erase deletion.site.atom) false).incidence.portEdge lower) =
          .nonemptyEnd .fixed)
    (next : CoSpineOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .kept (Finset.univ.erase deletion.site.atom)
          (.mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed)
          next.1 next.2⟩)
    (epsilon a b : ℝ)
    (F : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (supported : ∀ scalar parent, current.lift F scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (clock : ∀ scalar parent, current.lift F scalar parent ≠ 0 →
      parent.2 deletion.site.atom ∈ Set.Ioo a b)
    (scalar : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension
      (R.peel (Finset.univ.erase deletion.site.atom)).data.incidence)
    (nonzero : (current.afterKept R (Finset.univ.erase deletion.site.atom)
      (.mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed)
      next epsilon).lift F scalar free ≠ 0) :
    ∃ t ∈ Set.Ioo a b,
      FixedLinesContact R.data R.wf (Finset.univ.erase deletion.site.atom) R.full epsilon t
        IncomingAt free := by
  obtain ⟨parent, liftNonzero, _, lines⟩ := mixedTwo_after_kept_contact_parent R deletion
    shape upper lower upperSide lowerSide upperFixed lowerFixed next current epsilon F supported
    scalar free nonzero
  exact ⟨parent.2 deletion.site.atom, clock scalar parent liftNonzero, lines⟩

end FoldTwo

/-! ## (C) Distinct layers, near half -/

section DistinctLayers

/-- **Distinct layers, near clocks.**  If the clocks of two atoms lie in their
open layer windows of (7.5), the layers differ and `|t_m − t_n| < r`, then
`t_m` lies within `r` of the common boundary `min(ℓ_m, ℓ_n) · τ`.  Adjacency
of the layers is not needed. -/
theorem near_clock_of_distinct_layers {tau r tm tn : ℝ} {lm ln : ℕ} (tauNonneg : 0 ≤ tau)
    (hm : ((lm : ℝ) - 1) * tau < tm ∧ tm < (lm : ℝ) * tau)
    (hn : ((ln : ℝ) - 1) * tau < tn ∧ tn < (ln : ℝ) * tau)
    (distinct : lm ≠ ln) (near : |tm - tn| < r) :
    tm ∈ Set.Ioo (((min lm ln : ℕ) : ℝ) * tau - r) (((min lm ln : ℕ) : ℝ) * tau + r) := by
  have rPositive : 0 < r := lt_of_le_of_lt (abs_nonneg _) near
  rw [abs_lt] at near
  rcases Nat.lt_or_gt_of_ne distinct with lower | higher
  · rw [min_eq_left lower.le]
    have gap : (lm : ℝ) * tau ≤ ((ln : ℝ) - 1) * tau := by
      apply mul_le_mul_of_nonneg_right _ tauNonneg
      have cast : (lm : ℝ) + 1 ≤ ln := by exact_mod_cast lower
      linarith
    constructor <;> linarith [hm.1, hm.2, hn.1, hn.2, near.1, near.2]
  · rw [min_eq_right higher.le]
    have gap : (ln : ℝ) * tau ≤ ((lm : ℝ) - 1) * tau := by
      apply mul_le_mul_of_nonneg_right _ tauNonneg
      have cast : (ln : ℝ) + 1 ≤ lm := by exact_mod_cast higher
      linarith
    constructor <;> linarith [hm.1, hm.2, hn.1, hn.2, near.1, near.2]

variable {target : MoleculeData} {dimension : ℕ}

/-- The layer of the original atom of an atom of the free output of the cut
at `n`. -/
def freeAtomLayer (R : FreeRemainder target) (n : R.data.incidence.Atom)
    (m : (R.peel (Finset.univ.erase n)).data.incidence.Atom) : ℕ :=
  (R.data.layers.atomLayer
    (generalCutOutputAtomEquiv R.data R.wf (Finset.univ.erase n) true m).val).1

/-- The common layer boundary `min(ℓ[m], ℓ[n]) · τ`: data of the molecule,
independent of every state. -/
def layerBoundary (R : FreeRemainder target) (n : R.data.incidence.Atom)
    (m : (R.peel (Finset.univ.erase n)).data.incidence.Atom) (tau : PositiveLayerWidth) : ℝ :=
  ((min (freeAtomLayer R n m) (R.data.layers.atomLayer n).1 : ℕ) : ℝ) * (tau.1 : ℝ)

/-- **(C) support at the node of `m`.**  Right after ANY kept step at `n`, a
nonzero lift puts the clock of `m` within `r` of the layer boundary. The
support is derived from the time domain (7.5) and the near condition read at
the parent of the node of `n`. -/
theorem distinct_layers_after_kept_clock (R : FreeRemainder target) (n : R.data.incidence.Atom)
    (step : KeptStep R.data R.wf (Finset.univ.erase n))
    (next : CoSpineOn (R.peel (Finset.univ.erase n)).data (R.peel (Finset.univ.erase n)).wf)
    (epsilon : ℝ)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase n) next.1 (.leaf _ _), .kept (Finset.univ.erase n) step next.1 next.2⟩)
    (F : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (m : (R.peel (Finset.univ.erase n)).data.incidence.Atom) (tau : PositiveLayerWidth) (r : ℝ)
    (domain : ∀ scalar parent, current.lift F scalar parent ≠ 0 →
      parent.2 ∈ definition73RealAssociatedTimeDomain R.data.layers tau)
    (near : ∀ scalar parent, current.lift F scalar parent ≠ 0 →
      |parent.2 (generalCutOutputAtomEquiv R.data R.wf (Finset.univ.erase n) true m).val -
        parent.2 n| < r)
    (distinct : freeAtomLayer R n m ≠ (R.data.layers.atomLayer n).1)
    (scalar : ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables dimension
      (R.peel (Finset.univ.erase n)).data.incidence)
    (nonzero : (current.afterKept R (Finset.univ.erase n) step next epsilon).lift F scalar state ≠ 0) :
    state.2 m ∈ Set.Ioo (layerBoundary R n m tau - r) (layerBoundary R n m tau + r) := by
  obtain ⟨parent, liftNonzero, read⟩ := after_kept_parent R (Finset.univ.erase n) step next
    epsilon current F scalar state nonzero
  have dom := domain scalar parent liftNonzero
  have time : state.2 m =
      parent.2 (generalCutOutputAtomEquiv R.data R.wf (Finset.univ.erase n) true m).val := by
    rw [← read]
    rfl
  rw [time]
  exact near_clock_of_distinct_layers (NNReal.coe_nonneg _) (dom.1 _) (dom.1 n) distinct
    (near scalar parent liftNonzero)

private theorem boundary_window_volume (c r : ℝ) :
    volume (Set.Ioo (c - r) (c + r)) = ENNReal.ofReal (2 * r) := by
  rw [Real.volume_Ioo]
  congr 1
  ring

/-- **(C) the C `{3}` step at `m`.**  The `{3}` C atom `m` of a `{33A}`
component whose `{2}` atom `n` is integrated at the previous node, with
`ℓ[m] ≠ ℓ[n]` and near clocks, pays the window `(c − r, c + r)` around the
layer boundary `c`: cost `ofReal (2 r) · collisionLocalizationMass γ d · C`.
The window support is derived (`distinct_layers_after_kept_clock`); the step
is HUB's published `normal_c_kept_gaussian_inventory_step`. -/
theorem distinct_layers_near_normal_c_step (R : FreeRemainder target)
    (n : R.data.incidence.Atom) (stepN : KeptStep R.data R.wf (Finset.univ.erase n))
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
    (positiveDimension : 0 < dimension) (epsilon gamma : ℝ)
    (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (C : ℝ≥0∞) (finiteC : C ≠ ⊤)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G)
    (measurableAfter : (current.afterKept R (Finset.univ.erase n) stepN
      ⟨.cut (Finset.univ.erase m) next.1 (.leaf _ _),
        .kept (Finset.univ.erase m) (.normalC m kind shape geometry) next.1 next.2⟩ epsilon).JointMeasurable)
    (supported : ∀ scalar parent,
      (current.afterKept R (Finset.univ.erase n) stepN
        ⟨.cut (Finset.univ.erase m) next.1 (.leaf _ _),
          .kept (Finset.univ.erase m) (.normalC m kind shape geometry) next.1 next.2⟩ epsilon).lift
        (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily (R.peel (Finset.univ.erase n)).wf
        atom).definition73RegularContactStateSet epsilon)
    (previous : ∀ scalar parent,
      (current.afterKept R (Finset.univ.erase n) stepN
        ⟨.cut (Finset.univ.erase m) next.1 (.leaf _ _),
          .kept (Finset.univ.erase m) (.normalC m kind shape geometry) next.1 next.2⟩ epsilon).lift
        (fun _ original => G original) scalar parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ (R.peel (Finset.univ.erase n)).data.incidence.bottomEndEdges,
          ‖(parent.1 edge).2‖ ^ 2))) / ENNReal.ofReal (nativeUnpaidSpeed
          (.kept (Finset.univ.erase m) (.normalC m kind shape geometry) next.1 next.2)
            dimension parent))
    (tau : PositiveLayerWidth) (r : ℝ)
    (domain : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      parent.2 ∈ definition73RealAssociatedTimeDomain R.data.layers tau)
    (near : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      |parent.2 (generalCutOutputAtomEquiv R.data R.wf (Finset.univ.erase n) true m).val -
        parent.2 n| < r)
    (distinct : freeAtomLayer R n m ≠ (R.data.layers.atomLayer n).1)
    (scalar : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension
      ((R.peel (Finset.univ.erase n)).peel (Finset.univ.erase m)).data.incidence) :
    let Cnext := ENNReal.ofReal (2 * r) * collisionLocalizationMass gamma dimension * C
    let value := ((current.afterKept R (Finset.univ.erase n) stepN
      ⟨.cut (Finset.univ.erase m) next.1 (.leaf _ _),
        .kept (Finset.univ.erase m) (.normalC m kind shape geometry) next.1 next.2⟩ epsilon).afterKept
      (R.peel (Finset.univ.erase n)) (Finset.univ.erase m) (.normalC m kind shape geometry)
        next epsilon).lift (fun _ original => G original) scalar free
    value ≤ (Cnext * ENNReal.ofReal (Real.exp (-gamma *
      ∑ edge ∈ ((R.peel (Finset.univ.erase n)).peel (Finset.univ.erase m)).data.incidence.bottomEndEdges,
        ‖(free.1 edge).2‖ ^ 2))) /
      ENNReal.ofReal (nativeUnpaidSpeed next.2 dimension free) ∧ Cnext ≠ ⊤ ∧ value ≠ ⊤ := by
  intro Cnext value
  have clock : ∀ scalar parent,
      (current.afterKept R (Finset.univ.erase n) stepN
        ⟨.cut (Finset.univ.erase m) next.1 (.leaf _ _),
          .kept (Finset.univ.erase m) (.normalC m kind shape geometry) next.1 next.2⟩ epsilon).lift
        (fun _ original => G original) scalar parent ≠ 0 →
      parent.2 m ∈ Set.Ioo (layerBoundary R n m tau - r) (layerBoundary R n m tau + r) :=
    fun scalar parent nonzero => distinct_layers_after_kept_clock R n stepN
      ⟨.cut (Finset.univ.erase m) next.1 (.leaf _ _),
        .kept (Finset.univ.erase m) (.normalC m kind shape geometry) next.1 next.2⟩ epsilon current
      (fun _ original => G original) m tau r domain near distinct scalar parent nonzero
  have estimate := Section92ActualCanonicalCThreeNativeEvent.normal_c_kept_gaussian_inventory_step
    (R.peel (Finset.univ.erase n)) m kind shape geometry next
    (current.afterKept R (Finset.univ.erase n) stepN
      ⟨.cut (Finset.univ.erase m) next.1 (.leaf _ _),
        .kept (Finset.univ.erase m) (.normalC m kind shape geometry) next.1 next.2⟩ epsilon) positiveDimension epsilon gamma
    (layerBoundary R n m tau - r) (layerBoundary R n m tau + r) positive gammaPositive C finiteC
    G measurableG measurableAfter supported previous clock scalar free
  dsimp only at estimate
  rw [boundary_window_volume] at estimate
  exact estimate

/-- **(C) the O `{3}` step at `m`.**  As `distinct_layers_near_normal_c_step`,
for an O atom `m`, through HUB's `normal_o_three_kept_gaussian_inventory_step`. -/
theorem distinct_layers_near_normal_o_three_step {child : MoleculeData}
    (R : FreeRemainder target)
    (n : R.data.incidence.Atom) (stepN : KeptStep R.data R.wf (Finset.univ.erase n))
    (deletion : ODeletion (R.peel (Finset.univ.erase n)).data child)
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
    (positiveDimension : 0 < dimension) (epsilon gamma : ℝ)
    (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (C : ℝ≥0∞) (finiteC : C ≠ ⊤)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G)
    (measurableAfter : (current.afterKept R (Finset.univ.erase n) stepN
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape) next.1 next.2⟩ epsilon).JointMeasurable)
    (supported : ∀ scalar parent,
      (current.afterKept R (Finset.univ.erase n) stepN
        ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
          .kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape) next.1 next.2⟩ epsilon).lift
        (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily (R.peel (Finset.univ.erase n)).wf
        atom).definition73RegularContactStateSet epsilon)
    (previous : ∀ scalar parent,
      (current.afterKept R (Finset.univ.erase n) stepN
        ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
          .kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape) next.1 next.2⟩ epsilon).lift
        (fun _ original => G original) scalar parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ (R.peel (Finset.univ.erase n)).data.incidence.bottomEndEdges,
          ‖(parent.1 edge).2‖ ^ 2))) / ENNReal.ofReal (nativeUnpaidSpeed
          (.kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape)
            next.1 next.2) dimension parent))
    (tau : PositiveLayerWidth) (r : ℝ)
    (domain : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      parent.2 ∈ definition73RealAssociatedTimeDomain R.data.layers tau)
    (near : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      |parent.2 (generalCutOutputAtomEquiv R.data R.wf (Finset.univ.erase n) true
        deletion.site.atom).val - parent.2 n| < r)
    (distinct : freeAtomLayer R n deletion.site.atom ≠ (R.data.layers.atomLayer n).1)
    (scalar : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension
      ((R.peel (Finset.univ.erase n)).peel (Finset.univ.erase deletion.site.atom)).data.incidence) :
    let Cnext := ENNReal.ofReal (2 * r) * collisionLocalizationMass gamma dimension * C
    let value := ((current.afterKept R (Finset.univ.erase n) stepN
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape) next.1 next.2⟩ epsilon).afterKept
      (R.peel (Finset.univ.erase n)) (Finset.univ.erase deletion.site.atom)
        (.normalThree deletion shape) next epsilon).lift (fun _ original => G original) scalar free
    value ≤ (Cnext * ENNReal.ofReal (Real.exp (-gamma *
      ∑ edge ∈ ((R.peel (Finset.univ.erase n)).peel
        (Finset.univ.erase deletion.site.atom)).data.incidence.bottomEndEdges,
        ‖(free.1 edge).2‖ ^ 2))) /
      ENNReal.ofReal (nativeUnpaidSpeed next.2 dimension free) ∧ Cnext ≠ ⊤ ∧ value ≠ ⊤ := by
  intro Cnext value
  have clock : ∀ scalar parent,
      (current.afterKept R (Finset.univ.erase n) stepN
        ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
          .kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape) next.1 next.2⟩ epsilon).lift
        (fun _ original => G original) scalar parent ≠ 0 →
      parent.2 deletion.site.atom ∈ Set.Ioo (layerBoundary R n deletion.site.atom tau - r)
        (layerBoundary R n deletion.site.atom tau + r) :=
    fun scalar parent nonzero => distinct_layers_after_kept_clock R n stepN
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape) next.1 next.2⟩ epsilon current
      (fun _ original => G original) deletion.site.atom tau r domain near distinct scalar parent
      nonzero
  have estimate :=
    Section92ActualCanonicalCThreeNativeEvent.normal_o_three_kept_gaussian_inventory_step
      (R.peel (Finset.univ.erase n)) deletion shape next
      (current.afterKept R (Finset.univ.erase n) stepN
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape) next.1 next.2⟩ epsilon) positiveDimension epsilon gamma
      (layerBoundary R n deletion.site.atom tau - r) (layerBoundary R n deletion.site.atom tau + r)
      positive gammaPositive C finiteC G measurableG measurableAfter supported previous clock
      scalar free
  dsimp only at estimate
  rw [boundary_window_volume] at estimate
  exact estimate

end DistinctLayers

end

end Boltzmann.Estimates.Section92ActualThirtyThreeAFoldSupport
