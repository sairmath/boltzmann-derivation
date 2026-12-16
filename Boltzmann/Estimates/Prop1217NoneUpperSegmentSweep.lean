module

public import Boltzmann.Estimates.Prop1217NoneUpperSweep
public import Boltzmann.Estimates.Prop1215ActualSpanningSegmentSweep

/-!
# Upper-only deletion preserves the original none-Y segments

An intact segment meeting a strictly lower atom cannot be cut by a
chosen upper degree-two atom. Actual thin order, the serial O partner,
and the C fixed-port count prove this directly. Induction follows the
same upper-only trace, retaining all strict-lower atoms and their ports.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- One actual upper-only degree-two deletion preserves every intact
segment anchored strictly below upper, including the lowest thin fiber. -/
theorem q1217_upper_two_preserves_lower_segment
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {layers : LayerData M} (R : layers.Refinement)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (upper : ThinLayer layers.bounds)
    {S : Finset M.Atom} {n a : M.Atom} (alive : n ∈ S)
    (high : n ∈ R.atomsAtThin upper) (degree : M.degreeIn S n = 2)
    (noTop : M.NoCTopFixedEndIn S S) (belowUpper : (R.thinLayer a).Lt upper)
    {e : M.Edge} (intact : M.SegmentIntact S e) (onSegment : a ∈ M.segmentAtoms e) :
    M.SegmentIntact (S \ {n}) e := by
  have different : n ≠ a := by
    intro equal
    have layer := ((R.mem_atomsAtThin upper n).mp high).2
    rw [← equal, layer] at belowUpper
    exact ThinLayer.lt_irrefl _ belowUpper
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
        have layer := ((R.mem_atomsAtThin upper n).mp high).2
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
                (ThinLayer.lt_of_le_of_lt mono belowUpper))
        have subset : M.fixedPortsIn S n ⊆ M.bottomPortsAt n := by
          intro p member
          obtain ⟨pOwner, fixed⟩ := (M.mem_fixedPortsIn S n p).mp member
          apply (M.mem_bottomPortsAt n p).mpr
          refine ⟨pOwner, ?_⟩
          cases side : M.portSide p with
          | bottom => rfl
          | top => exact False.elim (noTop p (pOwner.symm ▸ alive)
              (pOwner.symm ▸ kind) side fixed)
        have equal : M.fixedPortsIn S n = M.bottomPortsAt n :=
          Finset.eq_of_subset_of_card_le subset (by rw [count, M.card_bottomPortsAt bottom n])
        have fixed := (M.mem_bottomPortsAt n r).mpr ⟨owner, side⟩
        rw [← equal, M.mem_fixedPortsIn] at fixed
        exact nonfixed fixed.2
  intro b member
  refine Finset.mem_sdiff.mpr ⟨intact member, ?_⟩
  intro removed
  exact untouched ((Finset.mem_singleton.mp removed) ▸ member)

/-- The exact upper-only trace retains every initially present strict-lower atom. -/
theorem q1217_upper_sweep_retains_lower
    {M : RawIncidence} {layers : LayerData M} (R : layers.Refinement)
    (upper : ThinLayer layers.bounds) {S T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun (R.atomsAtThin upper) S cuts T) :
    S ∩ R.atomsThinIio upper ⊆ T := by
  induction trace with
  | nil S => exact Finset.inter_subset_left
  | @cons S T n rest member degree tail ih =>
      intro a input
      obtain ⟨alive, below⟩ := Finset.mem_inter.mp input
      have strict := ((R.mem_atomsThinIio upper a).mp below).2
      have different : a ≠ n := by
        intro equal
        have layer := ((R.mem_atomsAtThin upper n).mp (Finset.mem_inter.mp member).1).2
        rw [equal, layer] at strict
        exact ThinLayer.lt_irrefl _ strict
      exact ih (Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨alive, fun singleton => different (Finset.mem_singleton.mp singleton)⟩, below⟩)

/-- Same-trace preservation of intact segments meeting the none middle. -/
theorem q1217_upper_sweep_preserves_lower_segments
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {layers : LayerData M} (R : layers.Refinement)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (upper : ThinLayer layers.bounds) {S T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun (R.atomsAtThin upper) S cuts T) :
    M.NoCTopFixedEndIn S S → ∀ a ∈ R.atomsThinIio upper, ∀ e : M.Edge,
      M.SegmentIntact S e → a ∈ M.segmentAtoms e → M.SegmentIntact T e := by
  induction trace with
  | nil S => exact fun _ _ _ _ intact _ => intact
  | @cons S T n rest member degree tail ih =>
      intro noTop a below e intact onSegment
      obtain ⟨high, alive⟩ := Finset.mem_inter.mp member
      have next := M.opt1NoCTopFixedEndIn_erase path acyclic regular top bottom
        (Finset.Subset.refl S) alive degree noTop
      rw [Finset.erase_eq] at next
      exact ih next a below e
        (q1217_upper_two_preserves_lower_segment path acyclic regular top bottom
          R ordered upper alive high degree noTop ((R.mem_atomsThinIio upper a).mp below).2
          intact onSegment) onSegment

/-- Every originally free selected strict-lower subset keeps all ports
nonfixed throughout the actual upper-only sweep, including O-bottom ports. -/
theorem q1217_upper_sweep_lower_noFixed
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {layers : LayerData M} (R : layers.Refinement)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (upper : ThinLayer layers.bounds) {S T Y : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun (R.atomsAtThin upper) S cuts T)
    (noTop : M.NoCTopFixedEndIn S S) (inside : Y ⊆ R.atomsThinIio upper)
    (free : M.yfeNoFixedEndIn S (S ∩ Y)) : M.yfeNoFixedEndIn T (T ∩ Y) := by
  intro p member fixed
  obtain ⟨alive, inY⟩ := Finset.mem_inter.mp member
  have old := free p (Finset.mem_inter.mpr ⟨trace.remaining_subset alive, inY⟩)
  obtain ⟨intact, broken, _, _, _, _⟩ := M.exists_cut_atom_of_mem_newlyFixedPortsAt
    trace.remaining_subset ((M.mem_newlyFixedPortsAt S T (M.portAtom p) p).mpr ⟨rfl, old, fixed⟩)
  exact broken (q1217_upper_sweep_preserves_lower_segments path acyclic regular top bottom
    R ordered upper trace noTop (M.portAtom p) (inside inY) (M.portEdge p) intact
    (M.portAtom_mem_segmentAtoms p))

end Boltzmann.HardSphere
