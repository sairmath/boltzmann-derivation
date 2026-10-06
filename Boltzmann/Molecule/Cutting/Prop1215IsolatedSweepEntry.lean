module

public import Boltzmann.Molecule.Cutting.Prop1215ThinLowerSweepGuard
public import Boltzmann.Molecule.Cutting.Prop1218StageOneCleanup

/-!
# The actual inner sweep constructs the isolated DOWN entry guard

Propagate the lower-boundary guard along the existing finite degree-two
execution relation, then construct a terminal sweep from the state left
by the middle-outside cut. The resulting same state lies in the Option 1
band, has no degree-two atom and supplies the isolated DOWN side guard.
This module records the actual degree-two trace, not an elementary tally
or a cost certificate for that trace.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

/-- The lower guard survives every recorded degree-two cut of this
same execution, with no restriction on which eligible atom was chosen. -/
theorem q1215_thin_lower_noBottom_of_degreeTwoRun
    (M : RawIncidence) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {layers : LayerData M} (R : layers.Refinement)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer layers.bounds)
    (whole : R.atomsThinIcc lower upper = Finset.univ)
    {A S T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun A S cuts T) :
    M.NoCBottomFixedEndIn S (S ∩ R.atomsAtThin lower) →
      M.NoCBottomFixedEndIn T (T ∩ R.atomsAtThin lower) := by
  induction trace with
  | nil S => exact id
  | @cons S T n rest member degree tail ih =>
      intro before
      apply ih
      have next := q1215_thin_lower_noBottom_erase_two M R path acyclic regular top bottom
        ordered lower upper whole (Finset.mem_inter.mp member).2 degree before
      simpa only [Finset.erase_eq] using next

/-- The genuine whole closed band, after the middle-outside selection is
removed, lies in the exact three-part Option 1 band. -/
theorem q1215_after_middle_subset_option1_band
    (M : RawIncidence) (C : M.Opt1Setup)
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ) :
    Finset.univ \ C.outside ⊆ C.band := by
  intro a member
  have interval : a ∈ C.refinement.atomsThinIcc C.zetaD C.zetaU :=
    whole.symm ▸ Finset.mem_univ a
  obtain ⟨survives, low, high⟩ := (C.refinement.mem_atomsThinIcc C.zetaD C.zetaU a).mp interval
  apply opt1_mem_band C ((C.refinement.mem_survivors a).mpr survives) ?_ ?_
    (Finset.mem_sdiff.mp member).2
  · intro above
    have strict := (C.refinement.mem_atomsThinIoi C.zetaU a).mp above
    exact ThinLayer.lt_irrefl _ (ThinLayer.lt_of_lt_of_le strict.2 high)
  · intro below
    have strict := (C.refinement.mem_atomsThinIio C.zetaD a).mp below
    exact ThinLayer.lt_irrefl _ (ThinLayer.lt_of_le_of_lt low strict.2)

/-- Construct the terminal inner sweep from a full actual band and
derive the isolated DOWN source guard on that very terminal state. -/
theorem q1215_option1_inner_sweep_isolated_entry
    (M : RawIncidence) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (full : M.IsFull) (C : M.Opt1Setup)
    (ordered : ∀ a b : M.Atom, M.Parent a b →
      (C.refinement.thinLayer b).Le (C.refinement.thinLayer a))
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ) :
    let S := Finset.univ \ C.outside
    ∃ (cuts : List M.Atom) (T : Finset M.Atom),
      M.Section15MaintrDegreeTwoRun S S cuts T ∧
      cuts.Nodup ∧ cuts.length ≤ S.card ∧ T = S \ cuts.toFinset ∧
      T ⊆ C.band ∧ (∀ a ∈ T, M.degreeIn T a ≠ 2) ∧
      M.NoCBottomFixedEndIn T (T ∩ C.refinement.atomsAtThin C.zetaD) ∧
      M.NoCBottomFixedEndIn T (T ∩ C.isolated) := by
  intro S
  obtain ⟨cuts, T, trace, terminal⟩ := M.section15MaintrDegreeTwo_exists_terminal S S
  have initial := q1215_thin_lower_noBottom_after_middle M C.refinement path full ordered
    C.zetaD C.zetaU whole C.Ycomp
  have noBottom := q1215_thin_lower_noBottom_of_degreeTwoRun M path acyclic regular top bottom
    C.refinement ordered C.zetaD C.zetaU whole trace initial
  refine ⟨cuts, T, trace, trace.nodup, trace.length_le, trace.remaining_eq,
    trace.remaining_subset.trans (q1215_after_middle_subset_option1_band M C whole), ?_, noBottom, ?_⟩
  · intro a member
    exact terminal a (Finset.mem_inter.mpr ⟨trace.remaining_subset member, member⟩)
  · intro p member kind side fixed
    have lower : M.portAtom p ∈ C.refinement.atomsAtThin C.zetaD :=
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp member).2).1
    exact noBottom p (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp member).1, lower⟩) kind side fixed

end Boltzmann.Molecule.RawIncidence
