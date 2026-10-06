module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpper
public import Boltzmann.Molecule.Cutting.Prop1218StageOneRun

/-!
# A highest-lower singleton cut on the actual UD state

This is a basic lower executor for the original run interface. At each
step a highest remaining lower atom can be cut as an elementary singleton.
The proof retains the upper and lower fixed-end conditions on the whole
current state and allows O-atoms and degree-two atoms.

This order is not the DOWN or 3COMPDN choice rule of Section 13.5, Stage 2.
It supplies a real lower prefix and a qualitative completion while the
source algorithm's ov-component gain remains to be proved. In particular
no full-component bound for its Four outputs is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- A lower singleton cut leaves exactly the original upper carrier. -/
theorem p1218_upper_after_lower_singleton (U : M.proposition1217UD)
    {n : M.Atom} (hn : n ∈ U.lower) :
    (U.afterFreeCut {n}).upper = U.upper := by
  classical
  have notUpper : n ∉ U.upper :=
    fun member => Finset.disjoint_left.mp U.disjoint_parts member hn
  exact (p1218_inter_sdiff_singleton_eq_erase
    (proposition1217_upper_subset_state U) n).trans (Finset.erase_eq_of_notMem notUpper)

/-- The exact remaining lower carrier after its singleton is cut. -/
theorem p1218_lower_after_lower_singleton (U : M.proposition1217UD) (n : M.Atom) :
    (U.afterFreeCut {n}).lower = U.lower.erase n :=
  p1218_inter_sdiff_singleton_eq_erase (proposition1217_lower_subset_state U) n

/-- A highest lower atom has no surviving lower ov-parent. Therefore its
cut cannot create a C-bottom fixed end at any remaining lower atom. -/
theorem p1218_noBottom_erase_highest_lower
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    {n : M.Atom} (highest : M.IsHighestIn U.lower n) :
    M.NoCBottomFixedEndIn (U.state.erase n) (U.lower.erase n) := by
  classical
  intro p member kind side fixed
  have original := Finset.mem_of_mem_erase member
  have hpState : M.portAtom p ∈ U.state.erase n :=
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp member).1,
      proposition1217_lower_subset_state U original⟩
  obtain ⟨b, hbState, hbRemoved, parent, _, _, _⟩ :=
    M.exists_cut_ovChild_of_newlyFixed_bottom hpath (Finset.erase_subset n U.state)
      kind side hpState (noBottom p original kind side) fixed
  have equal : b = n := by
    by_contra different
    exact hbRemoved (Finset.mem_erase.mpr ⟨different, hbState⟩)
  subst b
  exact highest.2 (M.portAtom p) original
    (M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn parent))

/-- The invariant is proved after the actual highest-lower singleton cut.
No shape, degree, canonical-output or preservation certificate is an input. -/
theorem proposition1218StageOneInvariant.erase_highest_lower
    (hpath : M.LinePathWellFormed)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (inv : M.proposition1218StageOneInvariant hbond U)
    {n : M.Atom} (highest : M.IsHighestIn U.lower n) :
    M.proposition1218StageOneInvariant hbond (U.afterFreeCut {n}) := by
  classical
  have upper := p1218_upper_after_lower_singleton U highest.1
  have lower := p1218_lower_after_lower_singleton U n
  have state : (U.afterFreeCut {n}).state = U.state.erase n :=
    Finset.sdiff_singleton_eq_erase _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [upper]
    exact inv.upperForest
  · rw [lower]
    exact M.opt1_isForestIn_of_subset hbond (Finset.erase_subset n U.lower) inv.lowerForest
  · intro a ha b hb
    rw [lower] at ha
    rw [upper] at hb
    exact inv.noReverse a (Finset.mem_of_mem_erase ha) b hb
  · rw [upper]
    exact p1218_noTop_after_lower_cut hpath inv.noReverse inv.noTop
      (Finset.singleton_subset_iff.mpr highest.1)
  · rw [state, lower]
    exact p1218_noBottom_erase_highest_lower hpath inv.noBottom highest

end Boltzmann.Molecule.RawIncidence
