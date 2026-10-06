module

public import Boltzmann.Estimates.Prop1215ActualBoundarySweep

/-!
# Boundary degree-two cuts preserve every intact middle segment

An O-atom of degree two cannot lie on an intact segment containing another
atom. At a C-atom on a boundary, actual thin order forces the incident port
to face the middle, whereas the directional guard and degree two make that
same port fixed. This contradiction protects the entire segment, including
ports owned by O-atoms in the middle, without a segment-zone assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- A genuine boundary degree-two deletion preserves every currently
intact maximal ov-segment meeting the strict middle interval. -/
theorem q1215_boundary_two_preserves_middle_segment
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {layers : LayerData M} (R : layers.Refinement)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer layers.bounds)
    {S : Finset M.Atom} {n a : M.Atom} (alive : n ∈ S)
    (boundary : n ∈ R.atomsAtThin upper ∪ R.atomsAtThin lower)
    (degree : M.degreeIn S n = 2)
    (noTop : M.NoCTopFixedEndIn S (S ∩ R.atomsAtThin upper))
    (noBottom : M.NoCBottomFixedEndIn S (S ∩ R.atomsAtThin lower))
    (middle : a ∈ R.atomsThinIoo lower upper)
    {e : M.Edge} (intact : M.SegmentIntact S e) (onSegment : a ∈ M.segmentAtoms e) :
    M.SegmentIntact (S \ {n}) e := by
  have bounds := (R.mem_atomsThinIoo lower upper a).mp middle
  have different : n ≠ a := by
    intro equal
    rw [equal] at boundary
    rcases Finset.mem_union.mp boundary with high | low
    · have layer := ((R.mem_atomsAtThin upper a).mp high).2
      exact ThinLayer.lt_irrefl _ (layer ▸ bounds.2.2)
    · have layer := ((R.mem_atomsAtThin lower a).mp low).2
      exact ThinLayer.lt_irrefl _ (layer ▸ bounds.2.1)
  have untouched : n ∉ M.segmentAtoms e := by
    intro nSegment
    obtain ⟨r, owner, same⟩ := (M.mem_segmentAtoms e n).mp nSegment
    have nonfixed := M.portForm_ne_fixed_on_segment path regular intact
      nSegment onSegment different same
    have aSegment : a ∈ M.segmentAtoms (M.portEdge r) := by
      obtain ⟨p, pOwner, pSame⟩ := (M.mem_segmentAtoms e a).mp onSegment
      exact (M.mem_segmentAtoms (M.portEdge r) a).mpr
        ⟨p, pOwner, (M.sameMaximalOvSegment_symm same).trans pSame⟩
    cases kind : M.atomKind n with
    | O =>
        obtain ⟨p, serial, fixed⟩ := M.serialPartner_fixed_of_degreeIn_two path acyclic regular
          top bottom alive kind degree owner nonfixed
        have pSame := same.trans (M.sameMaximalOvSegment_of_serialPortsAt (owner ▸ kind) serial)
        exact M.portForm_ne_fixed_on_segment path regular intact nSegment onSegment different pSame fixed
    | C =>
        have count : (M.fixedPortsIn S n).card = 2 := by
          have total := M.degreeIn_add_card_fixedPortsIn top bottom S n
          omega
        rcases Finset.mem_union.mp boundary with high | low
        · have layer := ((R.mem_atomsAtThin upper n).mp high).2
          have side : M.portSide r = .bottom := by
            cases side : M.portSide r with
            | bottom => rfl
            | top =>
                have sees := M.seesAtom_of_cAtom_top path side (owner ▸ kind) aSegment
                  (fun equal => different (owner.symm.trans equal.symm))
                have ancestor := M.precedes_of_ovParent path (M.ovParent_of_seesAtom_top side sees)
                have mono := q1215_thin_parent_path_order M R ordered ancestor
                rw [owner, layer] at mono
                exact False.elim (ThinLayer.lt_irrefl _
                  (ThinLayer.lt_of_le_of_lt mono bounds.2.2))
          have subset : M.fixedPortsIn S n ⊆ M.bottomPortsAt n := by
            intro p member
            obtain ⟨pOwner, fixed⟩ := (M.mem_fixedPortsIn S n p).mp member
            apply (M.mem_bottomPortsAt n p).mpr
            refine ⟨pOwner, ?_⟩
            cases side : M.portSide p with
            | bottom => rfl
            | top => exact False.elim (noTop p (pOwner.symm ▸ Finset.mem_inter.mpr ⟨alive, high⟩)
                (pOwner.symm ▸ kind) side fixed)
          have equal : M.fixedPortsIn S n = M.bottomPortsAt n :=
            Finset.eq_of_subset_of_card_le subset (by rw [count, M.card_bottomPortsAt bottom n])
          have fixed := (M.mem_bottomPortsAt n r).mpr ⟨owner, side⟩
          rw [← equal, M.mem_fixedPortsIn] at fixed
          exact nonfixed fixed.2
        · have layer := ((R.mem_atomsAtThin lower n).mp low).2
          have side : M.portSide r = .top := by
            cases side : M.portSide r with
            | top => rfl
            | bottom =>
                have sees := M.seesAtom_of_cAtom_bottom path side (owner ▸ kind) aSegment
                  (fun equal => different (owner.symm.trans equal.symm))
                have ancestor := M.precedes_of_ovParent path (M.ovParent_of_seesAtom_bottom side sees)
                have mono := q1215_thin_parent_path_order M R ordered ancestor
                rw [owner, layer] at mono
                exact False.elim (ThinLayer.lt_irrefl _
                  (ThinLayer.lt_of_lt_of_le bounds.2.1 mono))
          have subset : M.fixedPortsIn S n ⊆ M.topPortsAt n := by
            intro p member
            obtain ⟨pOwner, fixed⟩ := (M.mem_fixedPortsIn S n p).mp member
            apply (M.mem_topPortsAt n p).mpr
            refine ⟨pOwner, ?_⟩
            cases side : M.portSide p with
            | top => rfl
            | bottom => exact False.elim (noBottom p (pOwner.symm ▸ Finset.mem_inter.mpr ⟨alive, low⟩)
                (pOwner.symm ▸ kind) side fixed)
          have equal : M.fixedPortsIn S n = M.topPortsAt n :=
            Finset.eq_of_subset_of_card_le subset (by rw [count, M.card_topPortsAt top n])
          have fixed := (M.mem_topPortsAt n r).mpr ⟨owner, side⟩
          rw [← equal, M.mem_fixedPortsIn] at fixed
          exact nonfixed fixed.2
  intro b member
  refine Finset.mem_sdiff.mpr ⟨intact member, ?_⟩
  intro removed
  exact untouched ((Finset.mem_singleton.mp removed) ▸ member)

end Boltzmann.HardSphere
