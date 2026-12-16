module

public import Boltzmann.Estimates.Prop1217ActualUpFirstSegmentShape
public import Boltzmann.Estimates.Prop1217NoneUpperSweep

/-!
# Intact original bottom segments survive actual degree-two cuts

The bottom endpoint supplies a bottom port at every atom of its nonempty
segment. If that original segment is nonfixed and remains intact, the
serial O partner and the C fixed-port count exclude degree two. Induct
over the same chosen trace with its preserved global no-top guard.
No strict-lower anchor, selected-layer assumption or new run is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- An intact nonfixed bottom segment contains no degree-two atom under
the actual global no-C-top-fixed guard. -/
theorem q1217_intact_bottom_segment_ne_two
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} (noTop : M.NoCTopFixedEndIn S S)
    (e : M.BottomEnd) (nonempty : M.edgeForm e.val ≠ .emptyEnd)
    (nonfixed : ∀ p : M.Port, M.SameMaximalOvSegment e.val (M.portEdge p) →
      M.edgeForm (M.portEdge p) ≠ .nonemptyEnd .fixed)
    (intact : M.SegmentIntact S e.val) {a : M.Atom}
    (member : a ∈ M.segmentAtoms e.val) : M.degreeIn S a ≠ 2 := by
  intro degree
  obtain ⟨p, owner, side, same⟩ := q1217_bottom_end_segment_port path e nonempty member
  have live : ∀ q : M.Port, M.SameMaximalOvSegment e.val (M.portEdge q) →
      M.portForm S q ≠ .nonemptyEnd .fixed := by
    intro q sameQ
    rw [M.portForm_of_intact ((M.segmentIntact_congr S sameQ).mp intact)]
    exact nonfixed q sameQ
  cases kind : M.atomKind a with
  | O =>
      obtain ⟨q, serial, fixed⟩ := M.serialPartner_fixed_of_degreeIn_two path acyclic regular
        top bottom (intact member) kind degree owner (live p same)
      exact live q (same.trans (M.sameMaximalOvSegment_of_serialPortsAt (owner ▸ kind) serial)) fixed
  | C =>
      have count : (M.fixedPortsIn S a).card = 2 := by
        have total := M.degreeIn_add_card_fixedPortsIn top bottom S a
        omega
      have subset : M.fixedPortsIn S a ⊆ M.bottomPortsAt a := by
        intro q fixedMember
        obtain ⟨qOwner, fixed⟩ := (M.mem_fixedPortsIn S a q).mp fixedMember
        apply (M.mem_bottomPortsAt a q).mpr
        refine ⟨qOwner, ?_⟩
        cases qSide : M.portSide q with
        | bottom => rfl
        | top => exact False.elim (noTop q (qOwner.symm ▸ intact member)
            (qOwner.symm ▸ kind) qSide fixed)
      have equal : M.fixedPortsIn S a = M.bottomPortsAt a :=
        Finset.eq_of_subset_of_card_le subset (by rw [count, M.card_bottomPortsAt bottom a])
      have fixed := (M.mem_bottomPortsAt a p).mpr ⟨owner, side⟩
      rw [← equal, M.mem_fixedPortsIn] at fixed
      exact live p same fixed.2

/-- Every actual degree-two trace preserves initially intact nonfixed
bottom segments, even when their first atom lies at the upper boundary. -/
theorem q1217_degreeTwo_preserves_bottom_segment
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A S T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun A S cuts T)
    (e : M.BottomEnd) (nonempty : M.edgeForm e.val ≠ .emptyEnd)
    (nonfixed : ∀ p : M.Port, M.SameMaximalOvSegment e.val (M.portEdge p) →
      M.edgeForm (M.portEdge p) ≠ .nonemptyEnd .fixed) :
    M.NoCTopFixedEndIn S S → M.SegmentIntact S e.val → M.SegmentIntact T e.val := by
  induction trace with
  | nil S => exact fun _ intact => intact
  | @cons S T n rest member degree tail ih =>
      intro noTop intact
      have alive := (Finset.mem_inter.mp member).2
      have next := M.opt1NoCTopFixedEndIn_erase path acyclic regular top bottom
        (Finset.Subset.refl S) alive degree noTop
      rw [Finset.erase_eq] at next
      apply ih next
      intro a onSegment
      refine Finset.mem_sdiff.mpr ⟨intact onSegment, ?_⟩
      intro removed
      have same : a = n := Finset.mem_singleton.mp removed
      exact q1217_intact_bottom_segment_ne_two path acyclic regular top bottom noTop e nonempty
        nonfixed intact (same ▸ onSegment) degree

/-- Fullness supplies the nonfixed source condition on the unchanged
original incidence; the selected trace and its terminal set are retained. -/
theorem q1217_full_degreeTwo_preserves_bottom_segment
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (full : M.IsFull) {A S T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun A S cuts T)
    (noTop : M.NoCTopFixedEndIn S S) (e : M.BottomEnd)
    (nonempty : M.edgeForm e.val ≠ .emptyEnd) (intact : M.SegmentIntact S e.val) :
    M.SegmentIntact T e.val :=
  q1217_degreeTwo_preserves_bottom_segment path acyclic regular top bottom trace e nonempty
    (fun p _ => M.isFull_iff_no_fixedEnd.mp full (M.portEdge p)) noTop intact

end Boltzmann.HardSphere
