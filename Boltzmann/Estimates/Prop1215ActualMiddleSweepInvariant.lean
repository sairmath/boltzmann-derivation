module

public import Boltzmann.Estimates.Prop1215ActualMiddleSegmentSweep

/-!
# Middle atoms and their intact segments survive the actual boundary sweep

Induct over the literal boundary-only degree-two execution. Thin order
keeps both endpoint guards; the local segment protection theorem then
preserves every initially intact segment meeting the middle. In particular
any selected subset of the middle retains its original no-fixed-port property.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- A boundary-only sweep retains every middle atom that was present at
entry, independently of any endpoint or full-source hypothesis. -/
theorem q1215_boundary_sweep_retains_middle
    {M : RawIncidence} {layers : LayerData M} (R : layers.Refinement)
    (lower upper : ThinLayer layers.bounds)
    {S T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun
      (R.atomsAtThin upper ∪ R.atomsAtThin lower) S cuts T) :
    S ∩ R.atomsThinIoo lower upper ⊆ T := by
  induction trace with
  | nil S => exact Finset.inter_subset_left
  | @cons S T n rest member degree tail ih =>
      intro a input
      obtain ⟨alive, middle⟩ := Finset.mem_inter.mp input
      have bounds := (R.mem_atomsThinIoo lower upper a).mp middle
      have different : a ≠ n := by
        intro equal
        have boundary := (Finset.mem_inter.mp member).1
        rw [← equal] at boundary
        rcases Finset.mem_union.mp boundary with high | low
        · have layer := ((R.mem_atomsAtThin upper a).mp high).2
          exact ThinLayer.lt_irrefl _ (layer ▸ bounds.2.2)
        · have layer := ((R.mem_atomsAtThin lower a).mp low).2
          exact ThinLayer.lt_irrefl _ (layer ▸ bounds.2.1)
      exact ih (Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨alive, fun singleton => different (Finset.mem_singleton.mp singleton)⟩,
          middle⟩)

/-- Every intact segment meeting the middle survives the same entire
boundary sweep, with both directional guards derived at each recursive step. -/
theorem q1215_boundary_sweep_preserves_middle_segments
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {layers : LayerData M} (R : layers.Refinement)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer layers.bounds)
    (whole : R.atomsThinIcc lower upper = Finset.univ)
    {S T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun
      (R.atomsAtThin upper ∪ R.atomsAtThin lower) S cuts T) :
    M.NoCTopFixedEndIn S (S ∩ R.atomsAtThin upper) →
      M.NoCBottomFixedEndIn S (S ∩ R.atomsAtThin lower) →
      ∀ a ∈ R.atomsThinIoo lower upper, ∀ e : M.Edge,
        M.SegmentIntact S e → a ∈ M.segmentAtoms e → M.SegmentIntact T e := by
  induction trace with
  | nil S => exact fun _ _ _ _ _ intact _ => intact
  | @cons S T n rest member degree tail ih =>
      intro noTop noBottom a middle e intact onSegment
      obtain ⟨boundary, alive⟩ := Finset.mem_inter.mp member
      have nextTop := q1215_thin_upper_noTop_erase_two path acyclic regular top bottom
        R ordered lower upper whole alive degree noTop
      have nextBottom := q1215_thin_lower_noBottom_erase_two M R path acyclic regular
        top bottom ordered lower upper whole alive degree noBottom
      rw [Finset.erase_eq] at nextTop nextBottom
      exact ih nextTop nextBottom a middle e
        (q1215_boundary_two_preserves_middle_segment path acyclic regular top bottom
          R ordered lower upper alive boundary degree noTop noBottom middle intact onSegment)
        onSegment

/-- Thus every originally free selected middle subset keeps all its ports
free of fixed ends, including O-bottom ports, along the actual sweep. -/
theorem q1215_boundary_sweep_middle_noFixed
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {layers : LayerData M} (R : layers.Refinement)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer layers.bounds)
    (whole : R.atomsThinIcc lower upper = Finset.univ)
    {S T Y : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun
      (R.atomsAtThin upper ∪ R.atomsAtThin lower) S cuts T)
    (noTop : M.NoCTopFixedEndIn S (S ∩ R.atomsAtThin upper))
    (noBottom : M.NoCBottomFixedEndIn S (S ∩ R.atomsAtThin lower))
    (inside : Y ⊆ R.atomsThinIoo lower upper)
    (free : M.yfeNoFixedEndIn S (S ∩ Y)) :
    M.yfeNoFixedEndIn T (T ∩ Y) := by
  intro p member fixed
  obtain ⟨alive, inY⟩ := Finset.mem_inter.mp member
  have old := free p (Finset.mem_inter.mpr ⟨trace.remaining_subset alive, inY⟩)
  obtain ⟨intact, broken, _, _, _, _⟩ := M.exists_cut_atom_of_mem_newlyFixedPortsAt
    trace.remaining_subset ((M.mem_newlyFixedPortsAt S T (M.portAtom p) p).mpr ⟨rfl, old, fixed⟩)
  exact broken (q1215_boundary_sweep_preserves_middle_segments path acyclic regular top bottom
    R ordered lower upper whole trace noTop noBottom (M.portAtom p) (inside inY)
    (M.portEdge p) intact (M.portAtom_mem_segmentAtoms p))

end Boltzmann.HardSphere
