module

public import Boltzmann.Estimates.Prop1215ActualBoundaryEntries

/-!
# The actual isolated selection does not break retained intact segments

Once the current state lies in the three-part band, the original isolated
lower components are closed under every bond of that state. An intact
maximal ov-segment is connected by genuine original bonds, so it cannot
meet both the isolated selection and a retained atom. This protects all
retained ports from newly fixed ends in the actual isolated cut.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Original isolated lower components are closed under bonds in every
actual state contained in the upper/lower/Y band. -/
theorem q1215_actual_isolated_closed_in_band
    {M : RawIncidence} (C : M.Opt1Setup) (S : Finset M.Atom) (inside : S ⊆ C.band) :
    ∀ a ∈ C.isolated, ∀ b ∈ S, M.BondAdjacent a b → b ∈ C.isolated := by
  obtain ⟨_, closed, separated⟩ := q1215_definition1214_isolated_geometry M C.hbond
    (C.refinement.atomsAtThin C.zetaD) (C.refinement.atomsAtThin C.zetaU ∪ C.Ycomp)
  intro a isolated b alive adjacent
  rcases Finset.mem_union.mp (inside alive) with boundary | inY
  · rcases Finset.mem_union.mp boundary with upper | lower
    · exact False.elim (separated a isolated b (Finset.mem_union_left _ upper) adjacent)
    · exact closed a isolated b lower adjacent
  · exact False.elim (separated a isolated b (Finset.mem_union_right _ inY) adjacent)

/-- No intact segment incident to a retained atom can meet the isolated
selection: genuine segment bond connectivity would put that atom in it too. -/
theorem q1215_actual_isolated_preserves_kept_segment
    {M : RawIncidence} (path : M.LinePathWellFormed)
    (C : M.Opt1Setup) (S : Finset M.Atom) (inside : S ⊆ C.band)
    {a : M.Atom} {e : M.Edge} (kept : a ∈ S \ C.isolated)
    (intact : M.SegmentIntact S e) (onSegment : a ∈ M.segmentAtoms e) :
    M.SegmentIntact (S \ C.isolated) e := by
  intro b bSegment
  refine Finset.mem_sdiff.mpr ⟨intact bSegment, ?_⟩
  intro bIsolated
  have connected := M.sat_segmentAtoms_sameBondComponent path.bondOrientation
    path.nonemptyEndArity path.emptyEndArity intact bSegment onSegment
  have aIsolated := (M.opt1_mem_of_sameBondComponent
    (q1215_actual_isolated_closed_in_band C S inside) connected).mp bIsolated
  exact (Finset.mem_sdiff.mp kept).2 aIsolated

/-- The actual isolated cut preserves the no-fixed-port property of any
retained selected region, including the original middle Y. -/
theorem q1215_actual_isolated_retained_noFixed
    {M : RawIncidence} (path : M.LinePathWellFormed)
    (C : M.Opt1Setup) (S : Finset M.Atom) (inside : S ⊆ C.band)
    (Y : Finset M.Atom) (free : M.yfeNoFixedEndIn S (S ∩ Y)) :
    M.yfeNoFixedEndIn (S \ C.isolated) ((S \ C.isolated) ∩ Y) := by
  intro p member fixed
  obtain ⟨kept, selected⟩ := Finset.mem_inter.mp member
  have old := free p (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp kept).1, selected⟩)
  obtain ⟨intact, broken, _, _, _, _⟩ := M.exists_cut_atom_of_mem_newlyFixedPortsAt
    Finset.sdiff_subset
    ((M.mem_newlyFixedPortsAt S (S \ C.isolated) (M.portAtom p) p).mpr ⟨rfl, old, fixed⟩)
  exact broken (q1215_actual_isolated_preserves_kept_segment path C S inside kept intact
    (M.portAtom_mem_segmentAtoms p))

end Boltzmann.HardSphere
