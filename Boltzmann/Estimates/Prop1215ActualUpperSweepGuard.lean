module

public import Boltzmann.Estimates.Prop1215ActualEndpointCutGuards
public import Boltzmann.Molecule.Cutting.Prop1215ThinLowerSweepGuard

/-!
# Actual upper-boundary guard through arbitrary degree-two deletions

Inside the actual closed thin band, every ancestor of an upper-boundary
atom stays on that boundary. A deletion outside it therefore preserves the
C-top guard, and a degree-two deletion on it uses the existing local erase
law. This is the upper analogue of the established lower-boundary argument,
with no all-port segment-zone hypothesis and no assumption about Y.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Actual thin parent order and the whole-band identity close the upper
boundary under every genuine ancestor path, including O atoms. -/
theorem q1215_thin_upper_ancestor_closed
    {M : RawIncidence} {layers : LayerData M} (R : layers.Refinement)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer layers.bounds)
    (whole : R.atomsThinIcc lower upper = Finset.univ)
    {a b : M.Atom} (member : a ∈ R.atomsAtThin upper)
    (path : Relation.TransGen M.Parent b a) : b ∈ R.atomsAtThin upper := by
  have all : b ∈ R.atomsThinIcc lower upper := whole.symm ▸ Finset.mem_univ b
  have interval := (R.mem_atomsThinIcc lower upper b).mp all
  have aLayer := (R.mem_atomsAtThin upper a).mp member
  have ascending := q1215_thin_parent_path_order M R ordered path
  rw [aLayer.2] at ascending
  exact (R.mem_atomsAtThin upper b).mpr
    ⟨interval.1, ThinLayer.le_antisymm interval.2.2 ascending⟩

/-- Retaining the actual upper boundary preserves its C-top guard under
any cut outside that boundary, by the reflected ov-parent witness. -/
theorem q1215_thin_upper_noTop_of_retained
    {M : RawIncidence} (path : M.LinePathWellFormed)
    {layers : LayerData M} (R : layers.Refinement)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer layers.bounds)
    (whole : R.atomsThinIcc lower upper = Finset.univ)
    {S T : Finset M.Atom} (inside : T ⊆ S)
    (kept : ∀ a ∈ S ∩ R.atomsAtThin upper, a ∈ T)
    (before : M.NoCTopFixedEndIn S (S ∩ R.atomsAtThin upper)) :
    M.NoCTopFixedEndIn T (T ∩ R.atomsAtThin upper) := by
  intro p member kind side fixed
  obtain ⟨alive, boundary⟩ := Finset.mem_inter.mp member
  have old := before p (Finset.mem_inter.mpr ⟨inside alive, boundary⟩) kind side
  obtain ⟨b, oldMember, absent, parent, _, _, _⟩ :=
    M.exists_cut_ovParent_of_newlyFixed_top path inside kind side alive old fixed
  have ancestor := M.precedes_of_ovParent path (M.ovParent_of_ovParentIn parent)
  have inUpper := q1215_thin_upper_ancestor_closed R ordered lower upper whole boundary ancestor
  exact absent (kept b (Finset.mem_inter.mpr ⟨oldMember, inUpper⟩))

/-- Every degree-two deletion preserves the upper boundary guard: the
local erase theorem handles boundary atoms and actual order handles others. -/
theorem q1215_thin_upper_noTop_erase_two
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {layers : LayerData M} (R : layers.Refinement)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer layers.bounds)
    (whole : R.atomsThinIcc lower upper = Finset.univ)
    {S : Finset M.Atom} {n : M.Atom} (alive : n ∈ S) (degree : M.degreeIn S n = 2)
    (before : M.NoCTopFixedEndIn S (S ∩ R.atomsAtThin upper)) :
    M.NoCTopFixedEndIn (S.erase n) (S.erase n ∩ R.atomsAtThin upper) := by
  by_cases inUpper : n ∈ R.atomsAtThin upper
  · have kept := M.opt1NoCTopFixedEndIn_erase path acyclic regular top bottom
      Finset.inter_subset_left (Finset.mem_inter.mpr ⟨alive, inUpper⟩) degree before
    have equal : (S ∩ R.atomsAtThin upper).erase n = S.erase n ∩ R.atomsAtThin upper := by
      ext a
      simp only [Finset.mem_erase, Finset.mem_inter, and_assoc]
    rw [equal] at kept
    exact kept
  · apply q1215_thin_upper_noTop_of_retained path R ordered lower upper whole
      (Finset.erase_subset n S) ?_ before
    intro a member
    obtain ⟨aliveA, upperA⟩ := Finset.mem_inter.mp member
    exact Finset.mem_erase.mpr ⟨fun equal => inUpper (equal ▸ upperA), aliveA⟩

end Boltzmann.HardSphere
