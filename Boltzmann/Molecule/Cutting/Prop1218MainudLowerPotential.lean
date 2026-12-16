module

public import Boltzmann.Molecule.Cutting.Prop1218MainudLowerMarks

/-!
# Exact ordinary-component and mark balances for a connected lower cut

All surviving components of the one affected old component are in bijection
with its actual ov-boundary atoms. Other components stay unchanged. The
boundary degree law then cancels this same boundary cardinality from the
degree-three and component balances. This supplies the local potential
identity used in the original final lower phase of MAINUD.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Cutting a nonempty ov-connected set from a forest replaces its one
old ordinary component by exactly one new component per ov-boundary atom.
Both component counts use the actual bonds in their displayed states. -/
theorem p1218_mainud_connected_cut_component_balance
    (path : M.LinePathWellFormed) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S B : Finset M.Atom}
    (forest : M.IsForestIn hbond S) (inside : B ⊆ S) (nonempty : B.Nonempty)
    (connected : ∀ x y : M.AtomIn B, M.proposition1218SameOvComponentWithin S B x y) :
    (M.proposition1218StageTwoLowerComponents S S).card +
        (M.proposition1218StageTwoOvBoundary S S B).card =
      (M.proposition1218StageTwoLowerComponents (S \ B) (S \ B)).card + 1 := by
  classical
  let U : M.proposition1217UD := ⟨S, ∅, S, Finset.empty_union S, Finset.disjoint_empty_left S⟩
  have noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b := by
    intro _ _ b empty
    exact False.elim (Finset.notMem_empty b empty)
  obtain ⟨n, member⟩ := nonempty
  have nonempty : B.Nonempty := ⟨n, member⟩
  let C := M.proposition1218StageTwoLowerComponent S S n
  let T := S \ B
  let Q := M.proposition1218StageTwoOvBoundary S S B
  have inComponent : B ⊆ C := by
    have transport {x y : M.AtomIn B} (same : M.proposition1218SameOvComponentWithin S B x y) :
        (x.val ∈ C ↔ y.val ∈ C) := by
      induction same with
      | rel x y adjacent =>
          exact ⟨fun hx => p1218_component_ovNeighbour path (U := U) noReverse
            (Finset.Subset.refl S) hx (inside y.property) adjacent,
            fun hy => p1218_component_ovNeighbour path (U := U) noReverse
              (Finset.Subset.refl S) hy (inside x.property) adjacent.symm⟩
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ first last => exact first.trans last
    intro b hb
    exact (transport (connected ⟨n, member⟩ ⟨b, hb⟩)).mp (p1218_lowerComponent_self (inside member))
  have cState : C ⊆ S := p1218_lowerComponent_subset S S n
  have boundaryEq : Q = M.proposition1218StageTwoOvBoundary S C B :=
    p1218_ovBoundary_eq_componentBoundary path (U := U) noReverse inComponent
  have imageEqual : (C ∩ T).image (M.proposition1218StageTwoLowerComponent T T) =
      Q.image (M.proposition1218StageTwoLowerComponent T T) := by
    apply Finset.Subset.antisymm
    · intro K hk
      obtain ⟨a, ha, equal⟩ := Finset.mem_image.mp hk
      obtain ⟨aC, aT⟩ := Finset.mem_inter.mp ha
      have aCB : a ∈ C \ B := Finset.mem_sdiff.mpr ⟨aC, (Finset.mem_sdiff.mp aT).2⟩
      obtain ⟨q, boundary, aq⟩ := p1218_boundaryComponent_has_boundary path
        (p1218_lowerComponent_preconnected (inside member)) inComponent nonempty aCB
      have qQ : q ∈ Q := boundaryEq.symm ▸ boundary
      have carrier : C \ B ⊆ T := Finset.sdiff_subset_sdiff cState (Finset.Subset.refl B)
      have current : a ∈ M.proposition1218StageTwoLowerComponent T T q :=
        p1218_lowerComponent_mono (Finset.Subset.refl T) carrier q aq
      have same := p1218_lowerComponent_eq_of_mem current
      exact Finset.mem_image.mpr ⟨q, qQ, same.symm.trans equal⟩
    · intro K hk
      obtain ⟨q, boundary, equal⟩ := Finset.mem_image.mp hk
      have qC := (Finset.mem_sdiff.mp
        (p1218_stageTwoOvBoundary_subset S C B (boundaryEq ▸ boundary))).1
      have qT := p1218_stageTwoOvBoundary_subset S S B boundary
      exact Finset.mem_image.mpr ⟨q, Finset.mem_inter.mpr ⟨qC, qT⟩, equal⟩
  have imageCard : (Q.image (M.proposition1218StageTwoLowerComponent T T)).card = Q.card := by
    apply Finset.card_image_iff.mpr
    intro q hq r hr equal
    exact p1218_boundaryComponent_eq_imp_eq path noTwo hbond (U := U) forest noReverse
      inside nonempty connected hq hr equal
  have keep : S \ C ⊆ T := Finset.sdiff_subset_sdiff (Finset.Subset.refl S) inComponent
  have balance := p1218_lowerComponents_cut_card path (U := U) noReverse
    (inside member) (show T ⊆ U.state from Finset.sdiff_subset) keep
  have carrierEq : U.lower ∩ T = T := Finset.inter_eq_right.mpr Finset.sdiff_subset
  rw [carrierEq] at balance
  change (M.proposition1218StageTwoLowerComponents S S).card +
    ((C ∩ T).image (M.proposition1218StageTwoLowerComponent T T)).card =
      (M.proposition1218StageTwoLowerComponents T T).card + 1 at balance
  rw [imageEqual, imageCard] at balance
  exact balance

/-- For a connected lower cut whose actual boundary has degree four,
the boundary terms cancel exactly. A removed single degree-three atom
preserves degree-three-minus-components; two removed marks lower it by one.
The statement is balanced over naturals, with no truncated subtraction. -/
theorem p1218_mainud_connected_cut_mark_component_balance
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S B : Finset M.Atom}
    (forest : M.IsForestIn hbond S) (inside : B ⊆ S) (nonempty : B.Nonempty)
    (connected : ∀ x y : M.AtomIn B, M.proposition1218SameOvComponentWithin S B x y)
    (boundaryFour : ∀ q ∈ M.proposition1218StageTwoOvBoundary S S B, M.degreeIn S q = 4) :
    (M.proposition1218StageTwoDegreeThree (S \ B) (S \ B)).card +
        (M.proposition1218StageTwoLowerComponents S S).card +
        (M.proposition1218StageTwoDegreeThree S S ∩ B).card =
      (M.proposition1218StageTwoDegreeThree S S).card +
        (M.proposition1218StageTwoLowerComponents (S \ B) (S \ B)).card + 1 := by
  classical
  let U : M.proposition1217UD := ⟨S, ∅, S, Finset.empty_union S, Finset.disjoint_empty_left S⟩
  have noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b := by
    intro _ _ b empty
    exact False.elim (Finset.notMem_empty b empty)
  have marks := p1218_boundary_degreeThree_card path acyclic regular noTwo (U := U) forest noReverse
    (Finset.Subset.refl S) inside nonempty connected
  have noOld : M.proposition1218StageTwoDegreeThree S S ∩
      M.proposition1218StageTwoOvBoundary S S B = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨old, boundary⟩ := Finset.mem_inter.mp hq
    have three := (p1218_mem_stageTwoDegreeThree S S q).mp old
    have four := boundaryFour q boundary
    omega
  have allFour : M.proposition1218StageTwoOvBoundary S S B ∩
      M.proposition1218StageTwoDegreeFour S S = M.proposition1218StageTwoOvBoundary S S B := by
    apply Finset.inter_eq_left.mpr
    intro q member
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp
      (p1218_stageTwoOvBoundary_subset S S B member)).1, boundaryFour q member⟩
  change (M.proposition1218StageTwoDegreeThree (S \ B) (S \ B)).card +
      (M.proposition1218StageTwoDegreeThree S S ∩ B).card +
      (M.proposition1218StageTwoDegreeThree S S ∩ M.proposition1218StageTwoOvBoundary S S B).card =
    (M.proposition1218StageTwoDegreeThree S S).card +
      (M.proposition1218StageTwoOvBoundary S S B ∩ M.proposition1218StageTwoDegreeFour S S).card at marks
  rw [noOld, Finset.card_empty, Nat.add_zero, allFour] at marks
  have components := p1218_mainud_connected_cut_component_balance path noTwo hbond forest inside nonempty connected
  omega

end Boltzmann.Molecule.RawIncidence
