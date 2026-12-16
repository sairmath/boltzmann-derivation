module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveCarrier
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLargeCarrierGain

/-!
# Potential drop at the actual whole-component hull complement

Removing a union of whole current components leaves every outside degree,
ordinary component and restricted marked ov-adjacency unchanged. Original
marked classes therefore split into those in the hull and those at the
actual complement. The same hull has its own identical internal ov graph.
This bounds the endpoint potential drop below; it does not bound outputs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Outside degree-three atoms are exactly the original outside marks. -/
theorem p1218_stageFive_hull_remaining_degreeThree
    (path : M.LinePathWellFormed) (S X : Finset M.Atom) :
    let H := M.proposition1218StageTwoComponentHull S S X
    M.proposition1218StageTwoDegreeThree (S \ H) (S \ H) =
      M.proposition1218StageTwoDegreeThree S S \ H := by
  classical
  let H := M.proposition1218StageTwoComponentHull S S X
  let U : M.proposition1217UD := ⟨S, ∅, S, Finset.empty_union S, Finset.disjoint_empty_left S⟩
  have noReverse : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y := by
    intro _ _ y empty
    exact False.elim (Finset.notMem_empty y empty)
  have degree {a : M.Atom} (outside : a ∈ S \ H) : M.degreeIn (S \ H) a = M.degreeIn S a :=
    p1218_hull_outside_degree path (U := U) (A := X) noReverse Finset.sdiff_subset
      (Finset.Subset.refl _) outside
  ext a
  constructor
  · intro member
    obtain ⟨outside, three⟩ := (p1218_mem_stageTwoDegreeThree (S \ H) (S \ H) a).mp member
    exact Finset.mem_sdiff.mpr
      ⟨(p1218_mem_stageTwoDegreeThree S S a).mpr
        ⟨(Finset.mem_sdiff.mp outside).1, (degree outside).symm.trans three⟩,
        (Finset.mem_sdiff.mp outside).2⟩
  · intro member
    obtain ⟨marked, notH⟩ := Finset.mem_sdiff.mp member
    obtain ⟨alive, three⟩ := (p1218_mem_stageTwoDegreeThree S S a).mp marked
    have outside := Finset.mem_sdiff.mpr ⟨alive, notH⟩
    exact (p1218_mem_stageTwoDegreeThree (S \ H) (S \ H) a).mpr
      ⟨outside, (degree outside).trans three⟩

/-- Every remaining whole component is an original outside component. -/
theorem p1218_stageFive_hull_component_count_le
    (path : M.LinePathWellFormed) (S X : Finset M.Atom) :
    let H := M.proposition1218StageTwoComponentHull S S X
    (M.proposition1218StageTwoLowerComponents (S \ H) (S \ H)).card ≤
      (M.proposition1218StageTwoLowerComponents S S).card := by
  classical
  let H := M.proposition1218StageTwoComponentHull S S X
  let U : M.proposition1217UD := ⟨S, ∅, S, Finset.empty_union S, Finset.disjoint_empty_left S⟩
  have noReverse : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y := by
    intro _ _ y empty
    exact False.elim (Finset.notMem_empty y empty)
  apply Finset.card_le_card
  intro C member
  obtain ⟨a, outside, equal⟩ := (p1218_mem_lowerComponents (S \ H) (S \ H) C).mp member
  have same := p1218_hull_outside_component path (U := U) (A := X) noReverse
    Finset.sdiff_subset (Finset.Subset.refl (S \ H)) outside
  change M.proposition1218StageTwoLowerComponent (S \ H) (S ∩ (S \ H)) a =
    M.proposition1218StageTwoLowerComponent S S a at same
  rw [Finset.inter_eq_right.mpr Finset.sdiff_subset] at same
  exact (p1218_mem_lowerComponents S S C).mpr
    ⟨a, (Finset.mem_sdiff.mp outside).1, same.symm.trans equal⟩

/-- The old marked quotient splits exactly across the removed whole hull. -/
theorem p1218_stageFive_hull_marked_balance
    (path : M.LinePathWellFormed) (S X : Finset M.Atom) :
    let H := M.proposition1218StageTwoComponentHull S S X
    let G := M.proposition1218StageTwoDegreeThree S S
    M.proposition1218OvComponentNumber S G =
      M.proposition1218OvComponentNumber S (G ∩ H) +
      M.proposition1218OvComponentNumber (S \ H)
        (M.proposition1218StageTwoDegreeThree (S \ H) (S \ H)) := by
  classical
  let H := M.proposition1218StageTwoComponentHull S S X
  let G := M.proposition1218StageTwoDegreeThree S S
  let U : M.proposition1217UD := ⟨S, ∅, S, Finset.empty_union S, Finset.disjoint_empty_left S⟩
  have noReverse : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y := by
    intro _ _ y empty
    exact False.elim (Finset.notMem_empty y empty)
  have inside : G ⊆ S := p1218_stageTwoDegreeThree_subset S S
  have closed : ∀ a ∈ G, ∀ b ∈ G, M.proposition1218OvAdjacentIn S a b → (a ∈ H ↔ b ∈ H) := by
    intro a ha b hb adjacent
    have forward {x y : M.Atom} (hx : x ∈ G) (hy : y ∈ G)
        (edge : M.proposition1218OvAdjacentIn S x y) (member : x ∈ H) : y ∈ H := by
      have same := p1218_component_ovNeighbour path (U := U) noReverse (Finset.Subset.refl S)
        (p1218_lowerComponent_self (inside hx)) (inside hy) edge
      exact p1218_lowerComponent_subset_componentHull member same
    exact ⟨forward ha hb adjacent, forward hb ha adjacent.symm⟩
  have partition := p1218_ovComponentNumber_partition S G H closed
  have adjacent : ∀ a ∈ G \ H, ∀ b ∈ G \ H,
      M.proposition1218OvAdjacentIn S a b ↔ M.proposition1218OvAdjacentIn (S \ H) a b := by
    intro a ha b hb
    have outsideA := Finset.mem_sdiff.mpr ⟨inside (Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp ha).2⟩
    have outsideB := Finset.mem_sdiff.mpr ⟨inside (Finset.mem_sdiff.mp hb).1, (Finset.mem_sdiff.mp hb).2⟩
    exact (p1218_hull_outside_ovAdjacent path (U := U) (A := X) noReverse
      Finset.sdiff_subset (Finset.Subset.refl (S \ H)) outsideA outsideB).symm
  have same := p1218_ovComponentNumber_state_congr S (S \ H) (G \ H) adjacent
  change M.proposition1218OvComponentNumber S G = M.proposition1218OvComponentNumber S (G ∩ H) +
    M.proposition1218OvComponentNumber (S \ H)
      (M.proposition1218StageTwoDegreeThree (S \ H) (S \ H))
  rw [p1218_stageFive_hull_remaining_degreeThree path S X, partition, same]

/-- Internal directed witnesses see exactly the same intact segments in a
whole-component hull as in the original whole state. -/
theorem p1218_whole_componentHull_ovAdjacent
    (path : M.LinePathWellFormed) (S X : Finset M.Atom) {a b : M.Atom}
    (ha : a ∈ M.proposition1218StageTwoComponentHull S S X)
    (hb : b ∈ M.proposition1218StageTwoComponentHull S S X) :
    M.proposition1218OvAdjacentIn (M.proposition1218StageTwoComponentHull S S X) a b ↔
      M.proposition1218OvAdjacentIn S a b := by
  let H := M.proposition1218StageTwoComponentHull S S X
  have restore {x y : M.Atom} (hx : x ∈ H) (parent : M.OvParentIn S x y) : M.OvParentIn H x y := by
    obtain ⟨p, owner, side, intact, ne, sees⟩ := parent
    exact ⟨p, owner, side, (p1218_whole_componentHull_segmentIntact path S X
      (owner.symm ▸ hx) (M.portAtom_mem_segmentAtoms p)).mpr intact, ne, sees⟩
  constructor
  · intro adjacent
    rcases adjacent with forward | backward
    · exact Or.inl (p1218_ovParentIn_mono (p1218_componentHull_subset S S X) forward)
    · exact Or.inr (p1218_ovParentIn_mono (p1218_componentHull_subset S S X) backward)
  · intro adjacent
    rcases adjacent with forward | backward
    · exact Or.inl (restore ha forward)
    · exact Or.inr (restore hb backward)

/-- The marked count inside H agrees in H and in the original whole state. -/
theorem p1218_stageFive_hull_marked_number
    (path : M.LinePathWellFormed) (S X : Finset M.Atom) :
    let H := M.proposition1218StageTwoComponentHull S S X
    M.proposition1218OvComponentNumber S (M.proposition1218StageTwoDegreeThree S S ∩ H) =
      M.proposition1218OvComponentNumber H (M.proposition1218StageTwoDegreeThree H H) := by
  classical
  let H := M.proposition1218StageTwoComponentHull S S X
  have marked : M.proposition1218StageTwoDegreeThree S S ∩ H =
      M.proposition1218StageTwoDegreeThree H H := by
    ext a
    constructor
    · intro member
      obtain ⟨old, inH⟩ := Finset.mem_inter.mp member
      exact (p1218_mem_stageTwoDegreeThree H H a).mpr
        ⟨inH, (p1218_whole_componentHull_degree path S X inH).trans
          ((p1218_mem_stageTwoDegreeThree S S a).mp old).2⟩
    · intro member
      obtain ⟨inH, degree⟩ := (p1218_mem_stageTwoDegreeThree H H a).mp member
      exact Finset.mem_inter.mpr ⟨(p1218_mem_stageTwoDegreeThree S S a).mpr
        ⟨p1218_componentHull_subset S S X inH,
          (p1218_whole_componentHull_degree path S X inH).symm.trans degree⟩, inH⟩
  change M.proposition1218OvComponentNumber S (M.proposition1218StageTwoDegreeThree S S ∩ H) = _
  rw [marked]
  apply p1218_ovComponentNumber_state_congr
  intro a ha b hb
  exact (p1218_whole_componentHull_ovAdjacent path S X
    ((p1218_mem_stageTwoDegreeThree H H a).mp ha).1
    ((p1218_mem_stageTwoDegreeThree H H b).mp hb).1).symm

/-- One tenth of H's original marked count is bounded by the exact endpoint
potential drop. This is not yet an upper bound of that drop by actual pairs. -/
theorem p1218_stageFive_hull_potential_drop
    (path : M.LinePathWellFormed) (S X : Finset M.Atom) :
    let H := M.proposition1218StageTwoComponentHull S S X
    (M.proposition1218OvComponentNumber H (M.proposition1218StageTwoDegreeThree H H) : ℝ) / 10 ≤
      M.proposition1218StageTwoPotential S S -
        M.proposition1218StageTwoPotential (S \ H) (S \ H) := by
  let H := M.proposition1218StageTwoComponentHull S S X
  have ordinary : ((M.proposition1218StageTwoLowerComponents (S \ H) (S \ H)).card : ℝ) ≤
      ((M.proposition1218StageTwoLowerComponents S S).card : ℝ) := by
    exact_mod_cast p1218_stageFive_hull_component_count_le path S X
  have balance := p1218_stageFive_hull_marked_balance path S X
  dsimp only at balance
  rw [p1218_stageFive_hull_marked_number path S X] at balance
  have marked : (M.proposition1218OvComponentNumber S (M.proposition1218StageTwoDegreeThree S S) : ℝ) =
      (M.proposition1218OvComponentNumber H (M.proposition1218StageTwoDegreeThree H H) : ℝ) +
      (M.proposition1218OvComponentNumber (S \ H)
        (M.proposition1218StageTwoDegreeThree (S \ H) (S \ H)) : ℝ) := by
    exact_mod_cast balance
  change (M.proposition1218OvComponentNumber H (M.proposition1218StageTwoDegreeThree H H) : ℝ) / 10 ≤
    M.proposition1218StageTwoPotential S S - M.proposition1218StageTwoPotential (S \ H) (S \ H)
  unfold proposition1218StageTwoPotential
  linarith

end Boltzmann.Molecule.RawIncidence
