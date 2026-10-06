module

public import Boltzmann.Estimates.Prop1215ActualBoundarySweep
public import Boltzmann.Molecule.Cutting.Prop1215IsolatedCutGuards

/-!
# Actual entries for the two boundary sweeps

Fullness and thin parent order supply the first sweep's guards. After the
actual isolated lower selection is cut, the upper boundary is retained and
the original component closure supplies the lower guard. These are derived
for the same chronological states, with no all-port segment-zone hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The actual middle-outside cut supplies both guards for the first
boundary-only sweep, directly from the full source and thin order. -/
theorem q1215_actual_boundary_middle_entry
    {M : RawIncidence} (path : M.LinePathWellFormed) (full : M.IsFull)
    (C : M.Opt1Setup)
    (ordered : ∀ a b, M.Parent a b →
      (C.refinement.thinLayer b).Le (C.refinement.thinLayer a)) :
    let S := Finset.univ \ C.outside
    M.NoCTopFixedEndIn S (S ∩ C.refinement.atomsAtThin C.zetaU) ∧
      M.NoCBottomFixedEndIn S (S ∩ C.refinement.atomsAtThin C.zetaD) := by
  intro S
  have guards := q1215_actual_middle_cut_endpoint_guards path full C.refinement ordered
    C.zetaD C.zetaU C.outside Finset.sdiff_subset
  constructor
  · intro p member
    exact guards.1 p (Finset.mem_inter.mp member).2
  · intro p member
    exact guards.2 p (Finset.mem_inter.mp member).2

/-- Cutting the original isolated lower components keeps the actual upper
boundary and preserves both guards needed for the closing boundary sweep. -/
theorem q1215_actual_boundary_isolated_entry
    {M : RawIncidence} (path : M.LinePathWellFormed) (C : M.Opt1Setup)
    (ordered : ∀ a b, M.Parent a b →
      (C.refinement.thinLayer b).Le (C.refinement.thinLayer a))
    (zetaOrdered : C.zetaD.Lt C.zetaU)
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ)
    (S : Finset M.Atom)
    (noTop : M.NoCTopFixedEndIn S (S ∩ C.refinement.atomsAtThin C.zetaU))
    (noBottom : M.NoCBottomFixedEndIn S (S ∩ C.refinement.atomsAtThin C.zetaD)) :
    M.NoCTopFixedEndIn (S \ C.isolated)
      ((S \ C.isolated) ∩ C.refinement.atomsAtThin C.zetaU) ∧
      M.NoCBottomFixedEndIn (S \ C.isolated)
        ((S \ C.isolated) ∩ C.refinement.atomsAtThin C.zetaD) := by
  refine ⟨?_, q1215_option1_lower_noBottom_after_isolated M path C ordered whole S noBottom⟩
  apply q1215_thin_upper_noTop_of_retained path C.refinement ordered C.zetaD C.zetaU
    whole Finset.sdiff_subset ?_ noTop
  intro a member
  obtain ⟨alive, upper⟩ := Finset.mem_inter.mp member
  refine Finset.mem_sdiff.mpr ⟨alive, ?_⟩
  intro isolated
  have lower := (Finset.mem_sdiff.mp isolated).1
  have lowerLayer := ((C.refinement.mem_atomsAtThin C.zetaD a).mp lower).2
  have upperLayer := ((C.refinement.mem_atomsAtThin C.zetaU a).mp upper).2
  have equal : C.zetaD = C.zetaU := lowerLayer.symm.trans upperLayer
  exact ThinLayer.lt_irrefl _ (equal ▸ zetaOrdered)

end Boltzmann.HardSphere
