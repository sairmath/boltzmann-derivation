module

public import Boltzmann.Molecule.Definition73OvSegmentTimeCells
public import Boltzmann.Molecule.Definition73SharedBondStateUpdate

/-!
# Order-connected cells of the original maximal ov-segments

Locked source: arXiv:2408.07818v3, Definition 3.1(1c),(2),(4),
Definitions 3.7--3.8 and Remark 7.4(1), printed pages 25--28 and
64--65. A represented maximal edge class is transported through the
existing exact equivalence to its actual nonempty, nodup, bottom-to-top
O-serial edge list. The proved finset reader identifies that list with
the original class before any statement about its time cell is used.

For such an actual edge chain, its literal union cell is characterized
by the outer incidences: strictly after every top incidence of its first
edge, and at or before every bottom incidence of its last edge. This is
proved by induction, splitting at the first actual O-event. Opposite
incidences derive the actual parent bond, and strict parent-time order
propagates the outer bounds. No contiguity or interval equality is assumed.
The characterization implies order-connectedness on the nonnegative axis.

All original real atom times remain arbitrary, and the incoming endpoint
convention is preserved. Cells may be empty, including when relevant times
are negative. No nonemptiness, horizon intersection, phase equality,
regular-contact, time-injectivity, trajectory-piece or maximal-piece
premise is supplied. This is not an associated reduction or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Set
open scoped NNReal

noncomputable section

variable {M : RawIncidence}

private theorem bottom_bound_last_of_oSerial_chain
    (hpath : M.LinePathWellFormed) (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    (head : M.Edge) (tail : List M.Edge)
    (chain : (head :: tail).IsChain M.OSerialNext) (query : ℝ≥0)
    (bound : ∀ atom, M.EdgeAtAtomOnSide atom .bottom head → (query : ℝ) ≤ times atom) :
    ∀ atom, M.EdgeAtAtomOnSide atom .bottom ((head :: tail).getLast (by simp)) →
      (query : ℝ) ≤ times atom := by
  induction tail generalizing head with
  | nil => exact bound
  | cons next rest ih =>
      rcases List.isChain_cons_cons.mp chain with ⟨step, remaining⟩
      rcases step with ⟨atom, _, serial⟩
      have nextBound : ∀ parent, M.EdgeAtAtomOnSide parent .bottom next →
          (query : ℝ) ≤ times parent := by
        intro parent incidence
        have parentRelation : M.Parent parent atom :=
          ⟨next, hpath.definition73EdgeForm_eq_bond_of_bottom_top
            incidence serial.2.1, incidence, serial.2.1⟩
        exact (bound atom serial.1).trans (horder parent atom parentRelation).le
      simpa only [List.getLast_cons_cons] using ih next remaining nextBound

private theorem mem_oSerial_chain_cells_iff_bounds
    (hpath : M.LinePathWellFormed) (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    (head : M.Edge) (tail : List M.Edge)
    (chain : (head :: tail).IsChain M.OSerialNext) (query : ℝ≥0) :
    (∃ edge ∈ head :: tail, query ∈ definition73EdgeTimeCell times edge) ↔
      (∀ atom, M.EdgeAtAtomOnSide atom .top head → times atom < (query : ℝ)) ∧
      (∀ atom, M.EdgeAtAtomOnSide atom .bottom ((head :: tail).getLast (by simp)) →
        (query : ℝ) ≤ times atom) := by
  induction tail generalizing head with
  | nil =>
      constructor
      · rintro ⟨edge, member, cell⟩
        have equal : edge = head := by simpa only [List.mem_singleton] using member
        subst edge
        exact cell
      · intro bounds
        exact ⟨head, by simp, bounds⟩
  | cons next rest ih =>
      rcases List.isChain_cons_cons.mp chain with ⟨step, remaining⟩
      rcases step with ⟨atom, _, serial⟩
      simp only [List.getLast_cons_cons]
      constructor
      · rintro ⟨edge, member, cell⟩
        rcases List.mem_cons.mp member with equal | member
        · subst edge
          refine ⟨cell.1, ?_⟩
          have nextBound : ∀ parent, M.EdgeAtAtomOnSide parent .bottom next →
              (query : ℝ) ≤ times parent := by
            intro parent incidence
            have parentRelation : M.Parent parent atom :=
              ⟨next, hpath.definition73EdgeForm_eq_bond_of_bottom_top
                incidence serial.2.1, incidence, serial.2.1⟩
            exact (cell.2 atom serial.1).trans (horder parent atom parentRelation).le
          exact bottom_bound_last_of_oSerial_chain hpath times horder
            next rest remaining query nextBound
        · have bounds := (ih next remaining).mp ⟨edge, member, cell⟩
          refine ⟨?_, bounds.2⟩
          intro child incidence
          have parentRelation : M.Parent atom child :=
            ⟨head, hpath.definition73EdgeForm_eq_bond_of_bottom_top
              serial.1 incidence, serial.1, incidence⟩
          exact (horder atom child parentRelation).trans (bounds.1 atom serial.2.1)
      · rintro ⟨lowerBound, upperBound⟩
        by_cases before : (query : ℝ) ≤ times atom
        · refine ⟨head, by simp, lowerBound, ?_⟩
          intro other incidence
          have equal := hpath.eq_atom_of_edgeAtAtomOnSide incidence serial.1
          simpa only [equal] using before
        · have after : times atom < (query : ℝ) := lt_of_not_ge before
          have nextLower : ∀ other, M.EdgeAtAtomOnSide other .top next →
              times other < (query : ℝ) := by
            intro other incidence
            have equal := hpath.eq_atom_of_edgeAtAtomOnSide incidence serial.2.1
            simpa only [equal] using after
          obtain ⟨edge, member, cell⟩ := (ih next remaining).mpr ⟨nextLower, upperBound⟩
          exact ⟨edge, List.mem_cons_of_mem head member, cell⟩

/-- Exact outer-incidence description through the existing ordered-segment
equivalence. Its first and last edges are the actual original representatives,
not endpoints selected by an assumed interval or contiguity condition. -/
theorem mem_definition73OvSegmentTimeCell_iff_outerIncidences
    (hpath : M.LinePathWellFormed) (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    (segment : M.MaximalOvSegment) (query : ℝ≥0) :
    let oriented := ((RawIncidence.OvSegment.maximalOrientedOvSegmentEquiv hpath).symm segment).1
    query ∈ definition73OvSegmentTimeCell times segment ↔
      (∀ atom, M.EdgeAtAtomOnSide atom .top oriented.firstEdge → times atom < (query : ℝ)) ∧
      (∀ atom, M.EdgeAtAtomOnSide atom .bottom oriented.lastEdge → (query : ℝ) ≤ times atom) := by
  let oriented := ((RawIncidence.OvSegment.maximalOrientedOvSegmentEquiv hpath).symm segment).1
  have bridge : oriented.edges.toFinset = segment.1 :=
    RawIncidence.OvSegment.maximalOrientedOvSegmentEquiv_symm_toFinset hpath segment
  obtain ⟨head, tail, edges⟩ := List.exists_cons_of_ne_nil oriented.nonempty
  have chain : (head :: tail).IsChain M.OSerialNext := by
    rw [← edges]
    exact oriented.chain
  have representation :
      query ∈ definition73OvSegmentTimeCell times segment ↔
        ∃ edge ∈ head :: tail, query ∈ definition73EdgeTimeCell times edge := by
    change (∃ edge ∈ segment.1, query ∈ definition73EdgeTimeCell times edge) ↔ _
    simp only [← bridge, edges, List.mem_toFinset]
  have exactBounds := representation.trans
    (mem_oSerial_chain_cells_iff_bounds hpath times horder head tail chain query)
  change query ∈ definition73OvSegmentTimeCell times segment ↔
    (∀ atom, M.EdgeAtAtomOnSide atom .top oriented.firstEdge → times atom < (query : ℝ)) ∧
    (∀ atom, M.EdgeAtAtomOnSide atom .bottom oriented.lastEdge → (query : ℝ) ≤ times atom)
  simpa only [RawIncidence.OvSegment.firstEdge, RawIncidence.OvSegment.lastEdge,
    edges, List.head_cons] using exactBounds

/-- The literal union cell of each original represented maximal ov-segment
is order-connected. Its actual ordered-list representation and boundary
inequalities are derived; no nonempty-cell or physical-piece premise is used. -/
theorem ordConnected_definition73OvSegmentTimeCell
    (hpath : M.LinePathWellFormed) (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    (segment : M.MaximalOvSegment) :
    OrdConnected (definition73OvSegmentTimeCell times segment) := by
  let oriented := ((RawIncidence.OvSegment.maximalOrientedOvSegmentEquiv hpath).symm segment).1
  have bounds (query : ℝ≥0) :
      query ∈ definition73OvSegmentTimeCell times segment ↔
        (∀ atom, M.EdgeAtAtomOnSide atom .top oriented.firstEdge → times atom < (query : ℝ)) ∧
        (∀ atom, M.EdgeAtAtomOnSide atom .bottom oriented.lastEdge → (query : ℝ) ≤ times atom) :=
    hpath.mem_definition73OvSegmentTimeCell_iff_outerIncidences times horder segment query
  refine ⟨?_⟩
  intro first firstMember last lastMember query between
  apply (bounds query).mpr
  have firstBounds := (bounds first).mp firstMember
  have lastBounds := (bounds last).mp lastMember
  have lower : (first : ℝ) ≤ (query : ℝ) := NNReal.coe_le_coe.mpr between.1
  have upper : (query : ℝ) ≤ (last : ℝ) := NNReal.coe_le_coe.mpr between.2
  exact ⟨fun atom incidence ↦ (firstBounds.1 atom incidence).trans_le lower,
    fun atom incidence ↦ upper.trans (lastBounds.2 atom incidence)⟩

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
