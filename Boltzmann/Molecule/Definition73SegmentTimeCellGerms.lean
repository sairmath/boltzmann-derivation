module

public import Boltzmann.Molecule.Definition73EdgeTimeCellGerms
public import Boltzmann.Molecule.Definition73OvSegmentTimeCells

/-!
# Original side-incidence germs inside segment time cells

Locked source: arXiv:2408.07818v3, Definitions 3.1(1c)--(2),(4),
3.7--3.8 and Remark 7.4(1), printed pages 25--28 and 64--65.
An original incident edge supplies its literal side-approach germ to any
actual trajectory piece whose carrier contains that edge's time cell.
This inclusion theorem derives the germ directly from original incidences;
it does not assume that an auxiliary edge piece exists.

Strict parent order supplies the interval between opposite incidences.
When an opposite incidence is absent, the corresponding half-line supplies
the germ. At time zero, an incoming incidence uses actual membership in
the carrier, exactly as in the original side-approach definition.

An actual member edge of a represented maximal ov-segment then supplies
the same germ to a piece with the literal union-cell carrier. All original
end states and singleton segments are retained. No phase alignment,
particle participation, contact, C-only condition, time injectivity,
maximality, event correspondence or associated reduction is assumed or
proved by these temporal statements.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Set Boltzmann.HardSphere
open scoped NNReal Topology

noncomputable section

variable {M : RawIncidence}

/-- A genuine original side incidence gives a side approach whenever its
literal edge-time cell is contained in the actual piece carrier. -/
theorem approachesTimeFromSide_of_definition73EdgeTimeCell_subset
    (hpath : M.LinePathWellFormed) (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    (hnonnegative : ∀ atom, 0 ≤ times atom)
    {d N : ℕ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (piece : TrajectoryLinearPiece gamma horizon) {edge : M.Edge} {atom : M.Atom}
    (side : Side) (incidence : M.EdgeAtAtomOnSide atom side edge)
    (carrierSubset : definition73EdgeTimeCell times edge ⊆ piece.times) :
    piece.ApproachesTimeFromSide side ⟨times atom, hnonnegative atom⟩ := by
  let event : ℝ≥0 := ⟨times atom, hnonnegative atom⟩
  have opposite_order {parent child : M.Atom}
      (bottom : M.EdgeAtAtomOnSide parent .bottom edge)
      (top : M.EdgeAtAtomOnSide child .top edge) : times child < times parent :=
    horder parent child ⟨edge,
      hpath.definition73EdgeForm_eq_bond_of_bottom_top bottom top, bottom, top⟩
  cases side with
  | bottom =>
      change event ∈ closure (piece.times ∩ Iio event) ∨
        (event = 0 ∧ event ∈ piece.times)
      by_cases atZero : event = 0
      · right
        refine ⟨atZero, carrierSubset ?_⟩
        constructor
        · intro child top
          exact opposite_order incidence top
        · intro other bottom
          have equal := hpath.eq_atom_of_edgeAtAtomOnSide bottom incidence
          change times atom ≤ times other
          exact le_of_eq (congrArg times equal.symm)
      · left
        by_cases hasChild : ∃ child : M.Atom, M.EdgeAtAtomOnSide child .top edge
        · obtain ⟨child, top⟩ := hasChild
          let earlier : ℝ≥0 := ⟨times child, hnonnegative child⟩
          have before : earlier < event := opposite_order incidence top
          have subset : Ioo earlier event ⊆ definition73EdgeTimeCell times edge ∩ Iio event := by
            intro query member
            refine ⟨⟨?_, ?_⟩, member.2⟩
            · intro other otherTop
              have equal := hpath.eq_atom_of_edgeAtAtomOnSide otherTop top
              have bound : times child < (query : ℝ) := member.1
              simpa only [equal] using bound
            · intro other otherBottom
              have equal := hpath.eq_atom_of_edgeAtAtomOnSide otherBottom incidence
              have bound : (query : ℝ) ≤ times atom := member.2.le
              simpa only [equal] using bound
          apply closure_mono (subset.trans (Set.inter_subset_inter_left _ carrierSubset))
          rw [closure_Ioo before.ne]
          change earlier ≤ event ∧ event ≤ event
          exact ⟨before.le, le_rfl⟩
        · have subset : Iio event ⊆ definition73EdgeTimeCell times edge ∩ Iio event := by
            intro query member
            refine ⟨⟨?_, ?_⟩, member⟩
            · intro child top
              exact False.elim (hasChild ⟨child, top⟩)
            · intro other bottom
              have equal := hpath.eq_atom_of_edgeAtAtomOnSide bottom incidence
              have bound : (query : ℝ) ≤ times atom := (show query < event from member).le
              simpa only [equal] using bound
          have positive : 0 < event := lt_of_le_of_ne bot_le (Ne.symm atZero)
          apply closure_mono (subset.trans (Set.inter_subset_inter_left _ carrierSubset))
          rw [closure_Iio' (show (Iio event).Nonempty from ⟨0, positive⟩)]
          change event ≤ event
          exact le_rfl
  | top =>
      change event ∈ closure (piece.times ∩ Ioi event)
      by_cases hasParent : ∃ parent : M.Atom, M.EdgeAtAtomOnSide parent .bottom edge
      · obtain ⟨parent, bottom⟩ := hasParent
        let later : ℝ≥0 := ⟨times parent, hnonnegative parent⟩
        have before : event < later := opposite_order bottom incidence
        have subset : Ioo event later ⊆ definition73EdgeTimeCell times edge ∩ Ioi event := by
          intro query member
          refine ⟨⟨?_, ?_⟩, member.1⟩
          · intro other otherTop
            have equal := hpath.eq_atom_of_edgeAtAtomOnSide otherTop incidence
            have bound : times atom < (query : ℝ) := member.1
            simpa only [equal] using bound
          · intro other otherBottom
            have equal := hpath.eq_atom_of_edgeAtAtomOnSide otherBottom bottom
            have bound : (query : ℝ) ≤ times parent := member.2.le
            simpa only [equal] using bound
        apply closure_mono (subset.trans (Set.inter_subset_inter_left _ carrierSubset))
        rw [closure_Ioo before.ne]
        change event ≤ event ∧ event ≤ later
        exact ⟨le_rfl, before.le⟩
      · have subset : Ioi event ⊆ definition73EdgeTimeCell times edge ∩ Ioi event := by
          intro query member
          refine ⟨⟨?_, ?_⟩, member⟩
          · intro other top
            have equal := hpath.eq_atom_of_edgeAtAtomOnSide top incidence
            have bound : times atom < (query : ℝ) := member
            simpa only [equal] using bound
          · intro parent bottom
            exact False.elim (hasParent ⟨parent, bottom⟩)
        apply closure_mono (subset.trans (Set.inter_subset_inter_left _ carrierSubset))
        rw [closure_Ioi]
        change event ≤ event
        exact le_rfl

/-- Every actually incident member edge supplies the required side germ
to a piece whose carrier is its original maximal-ov-segment union cell. -/
theorem approachesTimeFromSide_of_times_eq_definition73OvSegmentTimeCell
    (hpath : M.LinePathWellFormed) (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    (hnonnegative : ∀ atom, 0 ≤ times atom)
    (segment : M.MaximalOvSegment)
    {d N : ℕ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (piece : TrajectoryLinearPiece gamma horizon) {edge : M.Edge} {atom : M.Atom}
    (side : Side) (member : edge ∈ segment.1)
    (incidence : M.EdgeAtAtomOnSide atom side edge)
    (carrier : piece.times = definition73OvSegmentTimeCell times segment) :
    piece.ApproachesTimeFromSide side ⟨times atom, hnonnegative atom⟩ := by
  apply hpath.approachesTimeFromSide_of_definition73EdgeTimeCell_subset
    times horder hnonnegative piece side incidence
  intro query cell
  rw [carrier]
  exact ⟨edge, member, cell⟩

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
