module

public import Boltzmann.Molecule.Cutting.Prop1218MainudLowerPotential

/-!
# The original lower potential and its actual degree-three singleton step

The integer quantity is exactly degree-three atoms minus actual ordinary
components in the whole surviving lower state. Source properness supplies
the degree-four boundary of the singleton selected in MAINUD (8), and the
proved geometric balances show that the potential is unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The actual integer quantity #deg3 - #comp in (13.14), with components
formed from surviving bonds in the displayed whole lower state. -/
noncomputable def proposition1218MainudLowerPotential (M : RawIncidence) (S : Finset M.Atom) : ℤ :=
  ((M.proposition1218StageTwoDegreeThree S S).card : ℤ) -
    ((M.proposition1218StageTwoLowerComponents S S).card : ℤ)

/-- A connected cut changes the original potential by one minus the
number of its original degree-three atoms. The actual degree-four boundary
is the geometric premise, not a numerical increment or output certificate. -/
theorem p1218_mainud_connected_cut_potential
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S B : Finset M.Atom}
    (forest : M.IsForestIn hbond S) (inside : B ⊆ S) (nonempty : B.Nonempty)
    (connected : ∀ x y : M.AtomIn B, M.proposition1218SameOvComponentWithin S B x y)
    (boundaryFour : ∀ q ∈ M.proposition1218StageTwoOvBoundary S S B, M.degreeIn S q = 4) :
    M.proposition1218MainudLowerPotential (S \ B) =
      M.proposition1218MainudLowerPotential S + 1 -
        ((M.proposition1218StageTwoDegreeThree S S ∩ B).card : ℤ) := by
  have balanced := p1218_mainud_connected_cut_mark_component_balance path acyclic regular noTwo
    hbond forest inside nonempty connected boundaryFour
  unfold proposition1218MainudLowerPotential
  omega

/-- The actual degree-three singleton in (8) preserves the original
potential. Source properness discharges every boundary degree internally. -/
theorem p1218_mainud_single_potential
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {S : Finset M.Atom}
    (proper : M.proposition1218StageThreeOvProper hbond S S)
    {n : M.Atom} (member : n ∈ S) (three : M.degreeIn S n = 3) :
    M.proposition1218MainudLowerPotential (S \ {n}) = M.proposition1218MainudLowerPotential S := by
  classical
  have connected : ∀ x y : M.AtomIn ({n} : Finset M.Atom),
      M.proposition1218SameOvComponentWithin S {n} x y := by
    intro x y
    have same : x = y := Subtype.ext ((Finset.mem_singleton.mp x.property).trans
      (Finset.mem_singleton.mp y.property).symm)
    subst y
    exact Relation.EqvGen.refl _
  have balance := p1218_mainud_connected_cut_potential path acyclic regular noTwo hbond proper.1
    (Finset.singleton_subset_iff.mpr member) (Finset.singleton_nonempty n) connected
    (p1218_lower_proper_single_boundary_four proper member three)
  have marked : n ∈ M.proposition1218StageTwoDegreeThree S S :=
    (p1218_mem_stageTwoDegreeThree S S n).mpr ⟨member, three⟩
  have marks : M.proposition1218StageTwoDegreeThree S S ∩ {n} = {n} :=
    Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr marked)
  simpa only [marks, Finset.card_singleton, Nat.cast_one, add_sub_cancel_right] using balance

end Boltzmann.Molecule.RawIncidence
