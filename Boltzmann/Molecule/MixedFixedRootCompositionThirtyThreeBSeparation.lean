module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBSpine
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBSiteReverse
public import Boltzmann.Molecule.PortAtAtomEdgeInjective

/-!
# Discharging the (9.23) restriction of a `{33B}` co-spine on regular states

Locked arXiv:2408.07818v3, Proposition 9.3(2), its printed Case 3 and the
lower gaps of (9.23) (printed pp. 78–82), Definition 7.3 (pp. 64–65), and
Definitions 8.3 and 8.12 (pp. 68–72).

`restrictionB` (`MixedFixedRootCompositionThirtyThreeBSpine`) multiplies, over
the Case 3 `{33B}` leaves of a co-spine, the indicator of the leaf's separated
set `NonserialGeometry.Separated`, each read on the ORIGINAL state through the
actual readers of the outer cuts. This file proves that on the regular original
states every factor equals one as soon as the two atoms of every Case 3 leaf
are separated in the sense of (9.23) on the original molecule.

* `SeparatedAt M d ε F G state`: the (9.23) lower gaps at two atoms `F`, `G`
  of `M`: the clock gap `ε ^ υ ≤ |t_F - t_G|` and, at `F` and at `G`, the
  velocity gap `ε ^ υ ≤ ‖v_e - v_e'‖` of any two distinct edges at that atom.
* `TwoSidedLeaf.case3Pair` (the pair `(F, G)` of a Case 3 leaf, none for a
  serial leaf) and `case3Pairs spine`: the pairs of all Case 3 leaves of a
  co-spine as atoms of the CURRENT molecule, through the literal atom decoder
  `generalCutOutputAtomEquiv` of each actual cut (`outputAtomPair`): side
  `false` for the node's own leaf, side `true` for the pairs of the later
  nodes, which live in the free output. Selected nodes cut at
  `Finset.univ.erase site`.
* `separatedAt_outputState_of_diagonal`, `separatedAt_outputState`: per-cut
  transport, for either output side and an arbitrary actual cut. On the
  original affected-bond diagonal (in particular on a regular state,
  `originalAffectedBondDiagonal_of_regularContact`) every output edge at an
  output port reads the phase of the original edge at the literal original
  port (`outputState_portEdge_of_diagonal`, from `generalCutPhaseReader_port`),
  at the literal original atom; two distinct output edges at one atom come
  from two distinct original ports of one original atom, which carry distinct
  original edges (`portEdge_injective_on_portsAtAtom`: an end has one port, the
  two ports of a bond would form a parent loop); clocks are read literally. No
  fullness is used.
* `restrictionB_eq_one_of_separated`: induction along the co-spine. Regularity
  passes to the free output by `original_regular_outputs`; at a Case 3 node the
  leaf's exhaustiveness turns `SeparatedAt` at `(F, G)` into membership in
  `NonserialGeometry.Separated` (`TwoSidedLeaf.separationFactor_eq_one_of_separated`).
* `lintegral_mul_restrictionB_of_separated`: the actual source measure is
  carried by the regular states (`ae_definition73ScheduledRegularJointMeasure_contact`),
  so the restriction factor drops out of the integral of every test that
  vanishes at the regular states which are not separated.

## Nonclaims

`SeparatedAt` on the original state is a hypothesis; it is not derived here
from any word, molecule geometry or degeneracy bound. Its intended producer
(not available in this file) is GAIN's "no weak degeneracy on the lower
carrier" export for the `{33B}` leaves, through HUB's (9.23) dispatch
`Section92ThirtyThreeBAnalysisDispatch.lower_thirtyThreeB_all_incident_gaps`.
Nothing is claimed off the regular states or for states that are not
separated, the epsilon threshold `SmallB` is not touched, no measurability of
the test is needed, and no estimate is stated.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open RawIncidence.OvSegment.GeneralCutPhaseReader RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

/-! ## The (9.23) lower gaps at two atoms -/

/-- **The (9.23) lower gaps at two atoms** `F`, `G` of `M`: the clock gap, and
at each of `F` and `G` the velocity gap of any two distinct edges at that atom,
are at least `epsilon ^ upsilon d`. -/
def SeparatedAt (M : RawIncidence) (d : ℕ) (epsilon : ℝ) (F G : M.Atom)
    (state : Definition73AllEdgeRealAssociatedVariables d M) : Prop :=
  epsilon ^ RawIncidence.upsilon d ≤ |state.2 F - state.2 G| ∧
    ∀ atom, (atom = F ∨ atom = G) → ∀ edge edge' : M.Edge, edge ≠ edge' →
      (∃ side, M.EdgeAtAtomOnSide atom side edge) →
      (∃ side, M.EdgeAtAtomOnSide atom side edge') →
      epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖

namespace TwoSidedLeaf

variable {L : MoleculeData} {lwf : L.WellFormed}

/-- The two atoms `(F, G)` of a Case 3 leaf; none for a serial leaf. -/
def case3Pair : TwoSidedLeaf L lwf → List (L.incidence.Atom × L.incidence.Atom)
  | .serial _ => []
  | .nonserial g => [(g.F, g.G)]

/-- **The leaf restriction factor is one on separated states**: the two atoms of
a Case 3 leaf exhaust the leaf, so `SeparatedAt` at `(F, G)` is membership in
`NonserialGeometry.Separated`. -/
theorem separationFactor_eq_one_of_separated (leaf : TwoSidedLeaf L lwf) {d : ℕ}
    {epsilon : ℝ} (state : Definition73AllEdgeRealAssociatedVariables d L.incidence)
    (separated : ∀ pair ∈ leaf.case3Pair,
      SeparatedAt L.incidence d epsilon pair.1 pair.2 state) :
    leaf.separationFactor d epsilon state = 1 := by
  cases leaf with
  | serial g => rfl
  | nonserial g =>
      have gap : SeparatedAt L.incidence d epsilon g.F g.G state :=
        separated (g.F, g.G) (List.mem_singleton.mpr rfl)
      have member : state ∈ g.Separated d epsilon :=
        ⟨gap.1, fun atom edge edge' different incident incident' =>
          gap.2 atom (g.exhaustive atom) edge edge' different incident incident'⟩
      change (g.Separated d epsilon).indicator 1 state = 1
      rw [Set.indicator_of_mem member]
      rfl

end TwoSidedLeaf

/-! ## The Case 3 atom pairs of a co-spine -/

/-- A pair of output atoms read as a pair of atoms of the cut molecule, through
the literal atom decoder of the actual cut. -/
def outputAtomPair (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (pair : (Out data wf selection side).incidence.Atom ×
      (Out data wf selection side).incidence.Atom) :
    data.incidence.Atom × data.incidence.Atom :=
  ((generalCutOutputAtomEquiv data wf selection side pair.1).val,
    (generalCutOutputAtomEquiv data wf selection side pair.2).val)

/-- **The Case 3 atom pairs of a co-spine**, as atoms of the current molecule:
the node's own Case 3 leaf through the fixed-output decoder, the pairs of the
later nodes through the free-output decoder. -/
def case3Pairs {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : CoSpineB tree) : List (data.incidence.Atom × data.incidence.Atom) :=
  match spine with
  | .leaf _ _ => []
  | .kept selection _ _ next => (case3Pairs next).map (outputAtomPair _ wf selection true)
  | .thirtyThreeB selection leaf _ next =>
      leaf.case3Pair.map (outputAtomPair _ wf selection false) ++
        (case3Pairs next).map (outputAtomPair _ wf selection true)
  | .normalSelect deletion _ _ next =>
      (case3Pairs next).map (outputAtomPair _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true)
  | .collisionSelect path site _ _ _ next =>
      (case3Pairs next).map (outputAtomPair _ path (Finset.univ.erase site) true)

/-! ## Per-cut transport of the lower gaps -/

section Transport

variable (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)

/-- On the original affected-bond diagonal, the edge of an output port reads,
in the output state, the phase of the original edge at the literal original
port. -/
theorem outputState_portEdge_of_diagonal (side : Bool) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed selection d state.1)
    (port : (Out data wf selection side).incidence.Port) :
    (generalCutOutputState data wf selection side
        (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state)).1
        ((Out data wf selection side).incidence.portEdge port) =
      state.1 (data.incidence.portEdge (generalCutOutputPortEquiv data wf selection side port).val) := by
  rw [generalCutOutputState_phase, twoSite_output_port_edge]
  exact generalCutPhaseReader_port wf.linePathWellFormed wf.parentAcyclic selection d state.1
    diagonal _

/-- Two ports at one atom with the same edge are equal (well-formedness and
parent acyclicity). -/
private theorem port_eq_of_portEdge_eq (M : RawIncidence) (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic) {atom : M.Atom} {first second : M.Port}
    (firstAtom : M.portAtom first = atom) (secondAtom : M.portAtom second = atom)
    (same : M.portEdge first = M.portEdge second) : first = second := by
  have injective := M.portEdge_injective_on_portsAtAtom path acyclic atom
  have ports := @injective ⟨first, (M.mem_portsAtAtom atom first).mpr firstAtom⟩
    ⟨second, (M.mem_portsAtAtom atom second).mpr secondAtom⟩ same
  exact congrArg Subtype.val ports

/-- **Per-cut transport of (9.23)**, on the original affected-bond diagonal:
the lower gaps at the original atoms of two output atoms give the lower gaps at
those output atoms of the output state read through the actual cut, for either
output side. -/
theorem separatedAt_outputState_of_diagonal (side : Bool) {d : ℕ} {epsilon : ℝ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed selection d state.1)
    (F G : (Out data wf selection side).incidence.Atom)
    (separated : SeparatedAt data.incidence d epsilon
      (generalCutOutputAtomEquiv data wf selection side F).val
      (generalCutOutputAtomEquiv data wf selection side G).val state) :
    SeparatedAt (Out data wf selection side).incidence d epsilon F G
      (generalCutOutputState data wf selection side
        (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state)) := by
  constructor
  · rw [generalCutOutputState_time, generalCutOutputState_time, generalCutOriginalState_time,
      generalCutOriginalState_time]
    exact separated.1
  · intro atom atomCases edge edge' different incident incident'
    obtain ⟨edgeSide, incident⟩ := incident
    obtain ⟨edgeSide', incident'⟩ := incident'
    obtain ⟨port, portAtom, -, rfl⟩ :=
      ((Out data wf selection side).incidence.edgeAtAtomOnSide_iff _ _ _).mp incident
    obtain ⟨port', portAtom', -, rfl⟩ :=
      ((Out data wf selection side).incidence.edgeAtAtomOnSide_iff _ _ _).mp incident'
    have atomRead : data.incidence.portAtom
        (generalCutOutputPortEquiv data wf selection side port).val =
          (generalCutOutputAtomEquiv data wf selection side atom).val := by
      rw [← twoSite_output_port_atom data wf selection side port, portAtom]
    have atomRead' : data.incidence.portAtom
        (generalCutOutputPortEquiv data wf selection side port').val =
          (generalCutOutputAtomEquiv data wf selection side atom).val := by
      rw [← twoSite_output_port_atom data wf selection side port', portAtom']
    have distinct : data.incidence.portEdge
        (generalCutOutputPortEquiv data wf selection side port).val ≠
          data.incidence.portEdge (generalCutOutputPortEquiv data wf selection side port').val := by
      intro same
      have originalPorts := port_eq_of_portEdge_eq data.incidence wf.linePathWellFormed
        wf.parentAcyclic atomRead atomRead' same
      have outputPorts : port = port' :=
        (generalCutOutputPortEquiv data wf selection side).injective (Subtype.ext originalPorts)
      exact different (congrArg (Out data wf selection side).incidence.portEdge outputPorts)
    have originalCases : (generalCutOutputAtomEquiv data wf selection side atom).val =
          (generalCutOutputAtomEquiv data wf selection side F).val ∨
        (generalCutOutputAtomEquiv data wf selection side atom).val =
          (generalCutOutputAtomEquiv data wf selection side G).val := by
      rcases atomCases with same | same
      · exact Or.inl (by rw [same])
      · exact Or.inr (by rw [same])
    rw [outputState_portEdge_of_diagonal data wf selection side state diagonal port,
      outputState_portEdge_of_diagonal data wf selection side state diagonal port']
    exact separated.2 _ originalCases _ _ distinct
      ⟨_, (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨_, atomRead, rfl, rfl⟩⟩
      ⟨_, (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨_, atomRead', rfl, rfl⟩⟩

/-- **Per-cut transport of (9.23) on regular states**: for a state regular at
every atom (for any presentation family), the lower gaps at the original atoms
of two output atoms give the lower gaps at those output atoms of the output
state read through the actual cut, for either output side. -/
theorem separatedAt_outputState
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (side : Bool) {d : ℕ} {epsilon : ℝ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (F G : (Out data wf selection side).incidence.Atom)
    (separated : SeparatedAt data.incidence d epsilon
      (generalCutOutputAtomEquiv data wf selection side F).val
      (generalCutOutputAtomEquiv data wf selection side G).val state) :
    SeparatedAt (Out data wf selection side).incidence d epsilon F G
      (generalCutOutputState data wf selection side
        (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state)) :=
  separatedAt_outputState_of_diagonal data wf selection side state
    (originalAffectedBondDiagonal_of_regularContact wf.linePathWellFormed selection d
      presentations epsilon state regular) F G separated

/-- The free output state of a regular state of a full parent is regular. -/
private theorem freeReader_regular_of_regular (full : data.IsFull) {d : ℕ} {epsilon : ℝ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) :
    ∀ atom, ActualNativeKeptFreeReadback.freeReader data wf selection d state ∈
      (canonicalFamily (generalCutOutputData_wellFormed data wf selection true)
        atom).definition73RegularContactStateSet epsilon :=
  (original_regular_outputs data wf selection full (canonicalFamily wf)
    (canonicalFamily (generalCutOutputData_wellFormed data wf selection true))
    (canonicalFamily (generalCutOutputData_wellFormed data wf selection false)) epsilon state
    regular).1

end Transport

/-! ## The restriction factor on separated regular states -/

/-- **The (9.23) restriction factor is one on separated regular states**: on an
original state regular at every atom at which the two atoms of every Case 3
leaf of the co-spine are separated in the sense of (9.23), `restrictionB`
equals one. -/
theorem restrictionB_eq_one_of_separated {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree) (full : data.IsFull) (d : ℕ)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (separated : ∀ pair ∈ case3Pairs spine,
      SeparatedAt data.incidence d epsilon pair.1 pair.2 state) :
    restrictionB spine d epsilon state = 1 := by
  induction spine with
  | leaf _ _ => rfl
  | @kept data wf selection step free next ih =>
      have later : ∀ pair ∈ (case3Pairs next).map (outputAtomPair data wf selection true),
          SeparatedAt data.incidence d epsilon pair.1 pair.2 state := separated
      change restrictionB next d epsilon
        (ActualNativeKeptFreeReadback.freeReader data wf selection d state) = 1
      exact ih (generalCutOutput_free_isFull data wf selection full) _
        (freeReader_regular_of_regular data wf selection full state regular)
        (fun pair member => separatedAt_outputState data wf selection (canonicalFamily wf) true
          state regular pair.1 pair.2 (later _ (List.mem_map.mpr ⟨pair, member, rfl⟩)))
  | @thirtyThreeB data wf selection leaf free next ih =>
      have pairs : ∀ pair ∈ leaf.case3Pair.map (outputAtomPair data wf selection false) ++
          (case3Pairs next).map (outputAtomPair data wf selection true),
          SeparatedAt data.incidence d epsilon pair.1 pair.2 state := separated
      have own : ∀ pair ∈ leaf.case3Pair, SeparatedAt (Out data wf selection false).incidence d
          epsilon pair.1 pair.2 (leafReader data wf selection d state) :=
        fun pair member => separatedAt_outputState data wf selection (canonicalFamily wf) false
          state regular pair.1 pair.2
          (pairs _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨pair, member, rfl⟩))))
      have rest : restrictionB next d epsilon
          (ActualNativeKeptFreeReadback.freeReader data wf selection d state) = 1 :=
        ih (generalCutOutput_free_isFull data wf selection full) _
          (freeReader_regular_of_regular data wf selection full state regular)
          (fun pair member => separatedAt_outputState data wf selection (canonicalFamily wf) true
            state regular pair.1 pair.2
            (pairs _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨pair, member, rfl⟩)))))
      change leaf.separationFactor d epsilon (leafReader data wf selection d state) *
        restrictionB next d epsilon
          (ActualNativeKeptFreeReadback.freeReader data wf selection d state) = 1
      rw [rest, leaf.separationFactor_eq_one_of_separated _ own, mul_one]
  | @normalSelect source target deletion shape free next ih =>
      have later : ∀ pair ∈ (case3Pairs next).map (outputAtomPair source
          deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true),
          SeparatedAt source.incidence d epsilon pair.1 pair.2 state := separated
      change restrictionB next d epsilon (ActualNativeKeptFreeReadback.freeReader source
        deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) d state) = 1
      exact ih (generalCutOutput_free_isFull source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) _
        (freeReader_regular_of_regular source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full state regular)
        (fun pair member => separatedAt_outputState source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) (canonicalFamily deletion.sourceWellFormed) true
          state regular pair.1 pair.2 (later _ (List.mem_map.mpr ⟨pair, member, rfl⟩)))
  | @collisionSelect source path site kind shape free next ih =>
      have later : ∀ pair ∈ (case3Pairs next).map (outputAtomPair source path
          (Finset.univ.erase site) true),
          SeparatedAt source.incidence d epsilon pair.1 pair.2 state := separated
      change restrictionB next d epsilon (ActualNativeKeptFreeReadback.freeReader source path
        (Finset.univ.erase site) d state) = 1
      exact ih (generalCutOutput_free_isFull source path (Finset.univ.erase site) full) _
        (freeReader_regular_of_regular source path (Finset.univ.erase site) full state regular)
        (fun pair member => separatedAt_outputState source path (Finset.univ.erase site)
          (canonicalFamily path) true state regular pair.1 pair.2
          (later _ (List.mem_map.mpr ⟨pair, member, rfl⟩)))

/-- **The (9.23) restriction drops out of the actual source integral**: if the
test vanishes at every regular state at which some Case 3 pair is not separated,
then multiplying it by `restrictionB` does not change its integral against the
actual source measure, which is carried by the regular states. -/
theorem lintegral_mul_restrictionB_of_separated {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree) (full : data.IsFull) (d : ℕ)
    (epsilon : ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (separated : ∀ state,
      (∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) →
      Q state ≠ 0 → ∀ pair ∈ case3Pairs spine,
        SeparatedAt data.incidence d epsilon pair.1 pair.2 state) :
    ∫⁻ state, Q state * restrictionB spine d epsilon state ∂actualSource data wf d epsilon =
      ∫⁻ state, Q state ∂actualSource data wf d epsilon := by
  have support : ∀ᵐ state ∂actualSource data wf d epsilon,
      ∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon :=
    (canonicalSchedule wf).ae_definition73ScheduledRegularJointMeasure_contact
      wf.linePathWellFormed (canonicalFamily wf) epsilon
  apply lintegral_congr_ae
  filter_upwards [support] with state regular
  by_cases zero : Q state = 0
  · rw [zero, zero_mul]
  · rw [restrictionB_eq_one_of_separated spine full d epsilon state regular
      (separated state regular zero), mul_one]

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
