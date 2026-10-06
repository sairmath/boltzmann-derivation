module

public import Boltzmann.Molecule.Definition73AssembledGeneralPositionContinuity
public import Boltzmann.Estimates.ActualBottomSectorTrace

/-!
# Original regular-contact positions stay in their original line tubes

The existing actual C/O serial-position join supplies the original path
identity. Its unchanged proof is exposed for this spatial consumer.

The finite clock sum uses the existing complete nodup ORIGINAL traversal.
Every original edge is covered, including the singleton empty-line case.
Regular C/O contact, rather than an assumed join or support law, supplies
the serial position identity. The final theorem uses the SAME original
literal-minus bottom unit-cell sector and original lattice centers.

This is a pointwise spatial producer, not a finite trace estimate. No atom
clock is bounded by one layer width, no source-AE support is transferred,
and no factorization through a first cut's free reader is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualOriginalEdgePositionTube

open Classical Boltzmann.Kinetic Boltzmann.Molecule
open RawIncidence ActualBottomSectorTrace

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The finite sum of absolute ORIGINAL atom clocks along this actual walk. -/
def traversalClockSum {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (times : Definition73RealAtomTimes M) : ℝ :=
  (walk.atoms.map fun atom => |times atom|).sum

private theorem traversalClockSum_nonneg
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (times : Definition73RealAtomTimes M) :
    0 ≤ traversalClockSum walk times := by
  apply List.sum_nonneg
  intro value member
  obtain ⟨atom, _, rfl⟩ := List.mem_map.mp member
  exact abs_nonneg (times atom)

/-- A genuine original C/O serial transition costs at most twice its
absolute event clock times the SAME all-edge speed cap. -/
theorem serial_position_difference_le
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (L : ℝ) (cap : ∀ edge : M.Edge, ‖(state.1 edge).2‖ ≤ L)
    {atom : M.Atom} {lower upper : M.Edge}
    (serial : M.SerialAt atom lower upper) :
    ‖(state.1 upper).1 - (state.1 lower).1‖ ≤ 2 * L * |state.2 atom| := by
  -- The existing actual regular-contact join, not a new join assumption.
  have join := LineTraversal.position_join_of_allRegular_serial hpath
    (presentations atom) epsilon state (hregular atom) serial
  change (state.1 lower).1 + state.2 atom • (state.1 lower).2 =
    (state.1 upper).1 + state.2 atom • (state.1 upper).2 at join
  have upperEq : (state.1 upper).1 =
      (state.1 lower).1 + state.2 atom • (state.1 lower).2 -
        state.2 atom • (state.1 upper).2 :=
    (eq_sub_iff_add_eq).mpr join.symm
  have difference : (state.1 upper).1 - (state.1 lower).1 =
      state.2 atom • ((state.1 lower).2 - (state.1 upper).2) := by
    rw [upperEq, smul_sub]
    abel
  calc
    _ = |state.2 atom| * ‖(state.1 lower).2 - (state.1 upper).2‖ := by
      rw [difference, norm_smul, Real.norm_eq_abs]
    _ ≤ |state.2 atom| * (L + L) :=
      mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (cap lower) (cap upper)))
        (abs_nonneg _)
    _ = 2 * L * |state.2 atom| := by ring

/-- Every edge listed by an actual parent-bond traversal is controlled by
its literal incoming position and the finite original clock sum. -/
theorem traversal_position_difference_le
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (L : ℝ) (hL : 0 ≤ L)
    (cap : ∀ edge : M.Edge, ‖(state.1 edge).2‖ ≤ L) :
    ∀ edge ∈ walk.edges,
      ‖(state.1 edge).1 - (state.1 incoming).1‖ ≤
        2 * L * traversalClockSum walk state.2 := by
  induction walk with
  | @finish incoming top atom serial =>
      intro edge member
      simp only [LineTraversal.edges, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · simp only [sub_self, norm_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) hL)
          (traversalClockSum_nonneg _ _)
      · simpa only [traversalClockSum, LineTraversal.atoms, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero] using
          serial_position_difference_le hpath presentations epsilon state hregular L cap serial
  | @step incoming bond top child parent serial parentVia rest ih =>
      intro edge member
      simp only [LineTraversal.edges, List.mem_cons] at member
      rcases member with rfl | member
      · simp only [sub_self, norm_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) hL)
          (traversalClockSum_nonneg _ _)
      · calc
          _ = ‖((state.1 edge).1 - (state.1 bond).1) +
              ((state.1 bond).1 - (state.1 incoming).1)‖ := by congr 1; abel
          _ ≤ ‖(state.1 edge).1 - (state.1 bond).1‖ +
              ‖(state.1 bond).1 - (state.1 incoming).1‖ := norm_add_le _ _
          _ ≤ 2 * L * traversalClockSum rest state.2 + 2 * L * |state.2 child| :=
            add_le_add (ih edge member)
              (serial_position_difference_le hpath presentations epsilon state
                hregular L cap serial)
          _ = _ := by
            simp only [traversalClockSum, LineTraversal.atoms, List.map_cons, List.sum_cons]
            ring

/-- The existing certified complete original line traversal supplies the
clock sum. The genuine singleton empty line has zero traversal cost. -/
def originalLineClockSum (hpath : M.LinePathWellFormed)
    (times : Definition73RealAtomTimes M) (line : M.Line) : ℝ :=
  if empty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd then 0
  else traversalClockSum (hpath.definition73CertifiedLineTraversal line empty).2.1 times

/-- The SAME original bottom radius controls every original owned edge.
Exact certified coverage, not a supplied traversal selector or connectivity
surrogate, converts the traversal estimate to the entire original carrier. -/
theorem original_edge_position_tube
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (L : ℝ) (hL : 0 ≤ L)
    (cap : ∀ edge : M.Edge, ‖(state.1 edge).2‖ ≤ L)
    (center : M.Line → Position d) (radius : M.Line → ℝ)
    (bottom : ∀ line : M.Line,
      ‖(state.1 (hpath.lineEnds.bottomEndOf line).1).1 - center line‖ ≤ radius line)
    (edge : M.Edge) :
    ‖(state.1 edge).1 - center (M.lineOfEdge edge)‖ ≤
      radius (M.lineOfEdge edge) +
        2 * L * originalLineClockSum hpath state.2 (M.lineOfEdge edge) := by
  let line := M.lineOfEdge edge
  change ‖(state.1 edge).1 - center line‖ ≤
    radius line + 2 * L * originalLineClockSum hpath state.2 line
  have owned : edge ∈ M.edgesOfLine line := (M.mem_edgesOfLine line edge).mpr rfl
  by_cases empty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd
  · have edgeEq : edge = (hpath.lineEnds.bottomEndOf line).1 := by
      simpa only [hpath.edgesOfLine_eq_singleton_of_bottom_emptyEnd line empty,
        Finset.mem_singleton] using owned
    have bound : ‖(state.1 edge).1 - center line‖ ≤ radius line := by
      rw [edgeEq]
      exact bottom line
    simpa only [originalLineClockSum, dite_eq_left empty, mul_zero, add_zero] using bound
  · let chosen := hpath.definition73CertifiedLineTraversal line empty
    have member : edge ∈ chosen.2.1.edges := by
      apply List.mem_toFinset.mp
      rw [chosen.2.2.2.2]
      exact owned
    have bound := traversal_position_difference_le chosen.2.1 hpath presentations
      epsilon state hregular L hL cap edge member
    have total : ‖(state.1 edge).1 - center line‖ ≤
        radius line + 2 * L * traversalClockSum chosen.2.1 state.2 := by
      calc
        _ = ‖((state.1 edge).1 - (state.1 (hpath.lineEnds.bottomEndOf line).1).1) +
            ((state.1 (hpath.lineEnds.bottomEndOf line).1).1 - center line)‖ := by
              congr 1
              abel
        _ ≤ ‖(state.1 edge).1 - (state.1 (hpath.lineEnds.bottomEndOf line).1).1‖ +
            ‖(state.1 (hpath.lineEnds.bottomEndOf line).1).1 - center line‖ := norm_add_le _ _
        _ ≤ 2 * L * traversalClockSum chosen.2.1 state.2 + radius line :=
          add_le_add bound (bottom line)
        _ = _ := add_comm _ _
    simpa only [originalLineClockSum, dite_eq_right empty] using total

/-- The literal minus-shift cell gives the actual original bottom radius
`sqrt(d) + |startTime| * L`; no replacement by an unshifted cell is made. -/
theorem original_bottom_position_le_of_sector
    (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (alpha : data.incidence.BottomEnd → (Fin d → ℤ))
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (sector : state ∈ originalBottomCellSector ctx data lowest alpha)
    (L : ℝ) (cap : ∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ L)
    (bottom : data.incidence.BottomEnd) :
    ‖(state.1 bottom.1).1 - latticePosition (alpha bottom)‖ ≤
      Real.sqrt (d : ℝ) + |(definition73BottomEndStartTime lowest ctx.parameters.tau bottom : ℝ)| * L := by
  have cell := sector bottom
  change ‖(state.1 bottom.1).1 -
      (definition73BottomEndStartTime lowest ctx.parameters.tau bottom : ℝ) •
        (state.1 bottom.1).2 - latticePosition (alpha bottom)‖ ≤ Real.sqrt (d : ℝ) at cell
  let start : ℝ := definition73BottomEndStartTime lowest ctx.parameters.tau bottom
  have displacement : ‖start • (state.1 bottom.1).2‖ ≤ |start| * L := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (cap bottom.1) (abs_nonneg _)
  calc
    _ = ‖((state.1 bottom.1).1 - start • (state.1 bottom.1).2 -
        latticePosition (alpha bottom)) + start • (state.1 bottom.1).2‖ := by
          congr 1
          abel
    _ ≤ ‖(state.1 bottom.1).1 - start • (state.1 bottom.1).2 -
        latticePosition (alpha bottom)‖ + ‖start • (state.1 bottom.1).2‖ := norm_add_le _ _
    _ ≤ _ := add_le_add cell displacement

/-- Concrete C855-sector spatial support on ALL ORIGINAL edges, using
regular contact and the actual complete original paths. Empty edges retain
their original bottom variable and center, and contribute no traversal cost. -/
theorem original_edge_position_tube_of_sector
    (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (hpath : data.incidence.LinePathWellFormed)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (alpha : data.incidence.BottomEnd → (Fin d → ℤ))
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hregular : ∀ atom, state ∈
      (presentations atom).definition73RegularContactStateSet ctx.parameters.epsilon)
    (sector : state ∈ originalBottomCellSector ctx data lowest alpha)
    (L : ℝ) (hL : 0 ≤ L)
    (cap : ∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ L)
    (edge : data.incidence.Edge) :
    let line := data.incidence.lineOfEdge edge
    let bottom := hpath.lineEnds.bottomEndOf line
    ‖(state.1 edge).1 - latticePosition (alpha bottom)‖ ≤
      (Real.sqrt (d : ℝ) + |(definition73BottomEndStartTime lowest ctx.parameters.tau bottom : ℝ)| * L) +
        2 * L * originalLineClockSum hpath state.2 line := by
  exact original_edge_position_tube hpath presentations ctx.parameters.epsilon state
    hregular L hL cap
    (fun line => latticePosition (alpha (hpath.lineEnds.bottomEndOf line)))
    (fun line => Real.sqrt (d : ℝ) +
      |(definition73BottomEndStartTime lowest ctx.parameters.tau
        (hpath.lineEnds.bottomEndOf line) : ℝ)| * L)
    (fun line => original_bottom_position_le_of_sector ctx data lowest alpha state
      sector L cap (hpath.lineEnds.bottomEndOf line)) edge

end

end Boltzmann.Estimates.ActualOriginalEdgePositionTube
