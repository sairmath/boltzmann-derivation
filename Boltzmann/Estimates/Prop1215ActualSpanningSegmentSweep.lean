module

public import Boltzmann.Estimates.Prop1215ActualMiddleSweepInvariant

/-!
# Actual boundary sweeps preserve segments spanning both boundaries

At each chosen degree-two atom use the opposite boundary endpoint as an
anchor. Thin order forces a C-port to face that anchor; the directional
guard and degree-two count would make that same intact port fixed. The
O-case uses the actual serial partner. Induct over the exact boundary sweep
while deriving its two guards, without an Opt1Geometry premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem two_preserves_anchored_segment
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
    (belowUpper : n ∈ R.atomsAtThin upper → (R.thinLayer a).Lt upper)
    (aboveLower : n ∈ R.atomsAtThin lower → lower.Lt (R.thinLayer a))
    {e : M.Edge} (intact : M.SegmentIntact S e) (onSegment : a ∈ M.segmentAtoms e) :
    M.SegmentIntact (S \ {n}) e := by
  have different : n ≠ a := by
    intro equal
    rcases Finset.mem_union.mp boundary with high | low
    · have layer := ((R.mem_atomsAtThin upper n).mp high).2
      have strict := belowUpper high
      rw [← equal, layer] at strict
      exact ThinLayer.lt_irrefl _ strict
    · have layer := ((R.mem_atomsAtThin lower n).mp low).2
      have strict := aboveLower low
      rw [← equal, layer] at strict
      exact ThinLayer.lt_irrefl _ strict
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
                  (ThinLayer.lt_of_le_of_lt mono (belowUpper high)))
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
                  (ThinLayer.lt_of_lt_of_le (aboveLower low) mono))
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


/-- One actual boundary degree-two deletion preserves every intact segment
containing an atom of each of the two strictly ordered thin boundaries. -/
theorem q1215_boundary_two_preserves_spanning_segment
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {layers : LayerData M} (R : layers.Refinement)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer layers.bounds) (zetaOrdered : lower.Lt upper)
    {S : Finset M.Atom} {n u d : M.Atom} (alive : n ∈ S)
    (boundary : n ∈ R.atomsAtThin upper ∪ R.atomsAtThin lower)
    (degree : M.degreeIn S n = 2)
    (noTop : M.NoCTopFixedEndIn S (S ∩ R.atomsAtThin upper))
    (noBottom : M.NoCBottomFixedEndIn S (S ∩ R.atomsAtThin lower))
    (high : u ∈ R.atomsAtThin upper) (low : d ∈ R.atomsAtThin lower)
    {e : M.Edge} (intact : M.SegmentIntact S e)
    (uSegment : u ∈ M.segmentAtoms e) (dSegment : d ∈ M.segmentAtoms e) :
    M.SegmentIntact (S \ {n}) e := by
  have separated : ¬ (n ∈ R.atomsAtThin upper ∧ n ∈ R.atomsAtThin lower) := by
    intro both
    have equal := ((R.mem_atomsAtThin lower n).mp both.2).2.symm.trans
      ((R.mem_atomsAtThin upper n).mp both.1).2
    exact ThinLayer.lt_irrefl _ (equal ▸ zetaOrdered)
  rcases Finset.mem_union.mp boundary with nHigh | nLow
  · apply two_preserves_anchored_segment path acyclic regular top bottom R ordered lower upper
      alive (Finset.mem_union_left _ nHigh) degree noTop noBottom (a := d) ?_ ?_ intact dSegment
    · intro _
      rw [((R.mem_atomsAtThin lower d).mp low).2]
      exact zetaOrdered
    · intro nLow
      exact False.elim (separated ⟨nHigh, nLow⟩)
  · apply two_preserves_anchored_segment path acyclic regular top bottom R ordered lower upper
      alive (Finset.mem_union_right _ nLow) degree noTop noBottom (a := u) ?_ ?_ intact uSegment
    · intro nHigh
      exact False.elim (separated ⟨nHigh, nLow⟩)
    · intro _
      rw [((R.mem_atomsAtThin upper u).mp high).2]
      exact zetaOrdered

/-- The same intact spanning segment survives the entire actual boundary
sweep, using the derived directional guards at every recursive step. -/
theorem q1215_boundary_sweep_preserves_spanning_segment
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {layers : LayerData M} (R : layers.Refinement)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer layers.bounds) (zetaOrdered : lower.Lt upper)
    (whole : R.atomsThinIcc lower upper = Finset.univ)
    {S T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun
      (R.atomsAtThin upper ∪ R.atomsAtThin lower) S cuts T)
    {u d : M.Atom} (high : u ∈ R.atomsAtThin upper) (low : d ∈ R.atomsAtThin lower)
    {e : M.Edge} (uSegment : u ∈ M.segmentAtoms e) (dSegment : d ∈ M.segmentAtoms e) :
    M.NoCTopFixedEndIn S (S ∩ R.atomsAtThin upper) →
      M.NoCBottomFixedEndIn S (S ∩ R.atomsAtThin lower) →
      M.SegmentIntact S e → M.SegmentIntact T e := by
  induction trace with
  | nil S => exact fun _ _ intact => intact
  | @cons S T n rest member degree tail ih =>
      intro noTop noBottom intact
      obtain ⟨boundary, alive⟩ := Finset.mem_inter.mp member
      have nextTop := q1215_thin_upper_noTop_erase_two path acyclic regular top bottom
        R ordered lower upper whole alive degree noTop
      have nextBottom := q1215_thin_lower_noBottom_erase_two M R path acyclic regular
        top bottom ordered lower upper whole alive degree noBottom
      rw [Finset.erase_eq] at nextTop nextBottom
      exact ih nextTop nextBottom
        (q1215_boundary_two_preserves_spanning_segment path acyclic regular top bottom
          R ordered lower upper zetaOrdered alive boundary degree noTop noBottom high low intact uSegment dSegment)

end Boltzmann.HardSphere
