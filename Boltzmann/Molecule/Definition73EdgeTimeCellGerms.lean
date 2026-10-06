module

public import Boltzmann.Molecule.Definition73EdgeTimeCells
public import Boltzmann.Molecule.Definition73SharedBondStateUpdate
public import Boltzmann.Molecule.TopologicalReduction
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Actual incidence-cell approaches at the two sides of an event

Locked source: arXiv:2408.07818v3, Definitions 3.1(1c)--(2), 3.7--3.8
and Remark 7.4(1), printed pages 25--28 and 64--65. The original edge-time
cell approaches every event to which its edge is incident from the side
required by the forward incidence clause of topological reduction.
Only that forward implication is asserted.

Opposite-side incidences force an actual parent bond by the existing edge
arity theorem. Strict parent order therefore supplies a genuine open
interval contained in the relevant side of the cell. If there is no
opposite incidence, the corresponding half-line supplies the approach.
At time zero the bottom-side conclusion uses the original explicit
membership alternative; no negative-time germ is invented.

The reusable conclusion concerns any actual trajectory piece whose full
carrier is the literal incidence cell. That equality is explicit here;
an actual per-edge piece constructor discharges it separately. No C-atom,
regular-contact, phase-alignment, jump, maximality, particle identification,
time injectivity, horizon bound or physical realization is assumed. All
real event times are retained with their stated nonnegativity hypothesis.
There is no converse incidence, piece equivalence or Proposition 7.5 claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Set Boltzmann.HardSphere
open scoped NNReal Topology

noncomputable section

variable {M : RawIncidence}

/-- An original side incidence gives the existing literal side-approach
predicate for a piece with exactly that edge's time cell. The bottom
event at zero is handled by actual cell membership, not by closure of
an empty negative-time interval. -/
theorem approachesTimeFromSide_of_times_eq_definition73EdgeTimeCell
    (hpath : M.LinePathWellFormed) (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    (hnonnegative : ∀ atom, 0 ≤ times atom)
    {d N : ℕ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (piece : TrajectoryLinearPiece gamma horizon) {edge : M.Edge} {atom : M.Atom}
    (side : Side) (incidence : M.EdgeAtAtomOnSide atom side edge)
    (carrier : piece.times = definition73EdgeTimeCell times edge) :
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
        refine ⟨atZero, ?_⟩
        rw [carrier]
        constructor
        · intro child top
          exact opposite_order incidence top
        · intro other bottom
          have equal := hpath.eq_atom_of_edgeAtAtomOnSide bottom incidence
          change times atom ≤ times other
          exact le_of_eq (congrArg times equal.symm)
      · left
        rw [carrier]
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
          apply closure_mono subset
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
          apply closure_mono subset
          rw [closure_Iio' (show (Iio event).Nonempty from ⟨0, positive⟩)]
          change event ≤ event
          exact le_rfl
  | top =>
      change event ∈ closure (piece.times ∩ Ioi event)
      rw [carrier]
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
        apply closure_mono subset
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
        apply closure_mono subset
        rw [closure_Ioi]
        change event ≤ event
        exact le_rfl

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
