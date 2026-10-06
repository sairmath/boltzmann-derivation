module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoHullIsolation
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoOvPartition
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoCyclePotential

/-!
# The actual large-carrier endpoint gain

The original large carrier is a union of whole ordinary lower components.
Removing it preserves all outside lower degrees, ordinary components and
restricted marked ov-adjacencies. Its original marked carrier is exactly
Z0. Thus the old marked quotient splits into the Z0 quotient and the actual
terminal marked quotient, while the ordinary component count cannot grow.

These endpoint facts give a lower bound for the actual potential drop.
They do not select a run, assert a positive rho threshold, remove the other
original lower components, or identify the restricted carrier convention
with Definition 8.4. No component-count or numerical certificate is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Deleting the complete original large carrier leaves precisely the old
degree-three atoms outside it. Degrees use the actual whole end state. -/
theorem p1218_largeCarrier_remaining_degreeThree
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b) :
    let H := M.proposition1218StageTwoLargeCarrier U.state U.lower
    M.proposition1218StageTwoDegreeThree (U.state \ H)
        (U.lower ∩ (U.state \ H)) =
      M.proposition1218StageTwoDegreeThree U.state U.lower \ H := by
  classical
  let H := M.proposition1218StageTwoLargeCarrier U.state U.lower
  change M.proposition1218StageTwoDegreeThree (U.state \ H)
      (U.lower ∩ (U.state \ H)) =
    M.proposition1218StageTwoDegreeThree U.state U.lower \ H
  ext a
  constructor
  · intro member
    obtain ⟨current, degree⟩ :=
      (p1218_mem_stageTwoDegreeThree (U.state \ H) (U.lower ∩ (U.state \ H)) a).mp
        member
    obtain ⟨lower, remaining⟩ := Finset.mem_inter.mp current
    have outside : a ∈ U.lower \ H :=
      Finset.mem_sdiff.mpr ⟨lower, (Finset.mem_sdiff.mp remaining).2⟩
    have same := p1218_hull_outside_degree
      (A := M.proposition1218StageTwoZ0 U.state U.lower)
      hpath hno Finset.sdiff_subset (Finset.Subset.refl _) outside
    exact Finset.mem_sdiff.mpr
      ⟨(p1218_mem_stageTwoDegreeThree U.state U.lower a).mpr
        ⟨lower, same.symm.trans degree⟩, (Finset.mem_sdiff.mp remaining).2⟩
  · intro member
    obtain ⟨old, notRemoved⟩ := Finset.mem_sdiff.mp member
    obtain ⟨lower, degree⟩ := (p1218_mem_stageTwoDegreeThree U.state U.lower a).mp old
    have outside : a ∈ U.lower \ H := Finset.mem_sdiff.mpr ⟨lower, notRemoved⟩
    have same := p1218_hull_outside_degree
      (A := M.proposition1218StageTwoZ0 U.state U.lower)
      hpath hno Finset.sdiff_subset (Finset.Subset.refl _) outside
    exact (p1218_mem_stageTwoDegreeThree (U.state \ H) (U.lower ∩ (U.state \ H)) a).mpr
      ⟨Finset.mem_inter.mpr ⟨lower, Finset.mem_sdiff.mpr
        ⟨proposition1217_lower_subset_state U lower, notRemoved⟩⟩,
        same.trans degree⟩

/-- Every terminal ordinary lower component is literally an original
component outside the removed hull, so their number cannot increase. -/
theorem p1218_largeCarrier_lowerComponents_card_le
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b) :
    let H := M.proposition1218StageTwoLargeCarrier U.state U.lower
    (M.proposition1218StageTwoLowerComponents (U.state \ H)
      (U.lower ∩ (U.state \ H))).card ≤
      (M.proposition1218StageTwoLowerComponents U.state U.lower).card := by
  classical
  let H := M.proposition1218StageTwoLargeCarrier U.state U.lower
  change (M.proposition1218StageTwoLowerComponents (U.state \ H)
      (U.lower ∩ (U.state \ H))).card ≤
    (M.proposition1218StageTwoLowerComponents U.state U.lower).card
  apply Finset.card_le_card
  intro C member
  obtain ⟨a, current, equal⟩ :=
    (p1218_mem_lowerComponents (U.state \ H) (U.lower ∩ (U.state \ H)) C).mp member
  obtain ⟨lower, remaining⟩ := Finset.mem_inter.mp current
  have outside : a ∈ U.lower \ H :=
    Finset.mem_sdiff.mpr ⟨lower, (Finset.mem_sdiff.mp remaining).2⟩
  have same := p1218_hull_outside_component
    (A := M.proposition1218StageTwoZ0 U.state U.lower)
    hpath hno Finset.sdiff_subset (Finset.Subset.refl _) outside
  exact (p1218_mem_lowerComponents U.state U.lower C).mpr
    ⟨a, lower, same.symm.trans equal⟩

/-- Old marked classes split exactly into the original Z0 classes and
the marked classes of the actual state after deleting the large carrier. -/
theorem p1218_largeCarrier_marked_balance
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b) :
    let H := M.proposition1218StageTwoLargeCarrier U.state U.lower
    M.proposition1218OvComponentNumber U.state
        (M.proposition1218StageTwoDegreeThree U.state U.lower) =
      M.proposition1218OvComponentNumber U.state
        (M.proposition1218StageTwoZ0 U.state U.lower) +
      M.proposition1218OvComponentNumber (U.state \ H)
        (M.proposition1218StageTwoDegreeThree (U.state \ H)
          (U.lower ∩ (U.state \ H))) := by
  classical
  let H := M.proposition1218StageTwoLargeCarrier U.state U.lower
  let G := M.proposition1218StageTwoDegreeThree U.state U.lower
  have inLower : G ⊆ U.lower := p1218_stageTwoDegreeThree_subset U.state U.lower
  have hullLower : H ⊆ U.lower := p1218_componentHull_subset U.state U.lower _
  have inHull {a b : M.Atom} (ha : a ∈ G) (hb : b ∈ G)
      (adjacent : M.proposition1218OvAdjacentIn U.state a b)
      (member : a ∈ H) : b ∈ H := by
    have component : b ∈ M.proposition1218StageTwoLowerComponent U.state U.lower a :=
      p1218_component_ovNeighbour hpath hno (Finset.Subset.refl U.state)
        (p1218_lowerComponent_self (inLower ha)) (inLower hb) adjacent
    exact p1218_lowerComponent_subset_componentHull member component
  have closed : ∀ a ∈ G, ∀ b ∈ G,
      M.proposition1218OvAdjacentIn U.state a b → (a ∈ H ↔ b ∈ H) := by
    intro a ha b hb adjacent
    exact ⟨inHull ha hb adjacent, inHull hb ha adjacent.symm⟩
  have partition := p1218_ovComponentNumber_partition U.state G H closed
  have markedHull : G ∩ H = M.proposition1218StageTwoZ0 U.state U.lower := by
    calc
      G ∩ H = M.proposition1218StageTwoDegreeThree U.state H := by
        ext a
        constructor
        · intro member
          obtain ⟨marked, inH⟩ := Finset.mem_inter.mp member
          exact (p1218_mem_stageTwoDegreeThree U.state H a).mpr
            ⟨inH, ((p1218_mem_stageTwoDegreeThree U.state U.lower a).mp marked).2⟩
        · intro member
          obtain ⟨inH, degree⟩ := (p1218_mem_stageTwoDegreeThree U.state H a).mp member
          exact Finset.mem_inter.mpr
            ⟨(p1218_mem_stageTwoDegreeThree U.state U.lower a).mpr
              ⟨hullLower inH, degree⟩, inH⟩
      _ = M.proposition1218StageTwoZ0 U.state U.lower :=
        p1218_largeCarrier_degreeThree U.state U.lower
  have adjacent : ∀ a ∈ G \ H, ∀ b ∈ G \ H,
      M.proposition1218OvAdjacentIn U.state a b ↔
        M.proposition1218OvAdjacentIn (U.state \ H) a b := by
    intro a ha b hb
    have outsideA : a ∈ U.lower \ H := Finset.mem_sdiff.mpr
      ⟨inLower (Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp ha).2⟩
    have outsideB : b ∈ U.lower \ H := Finset.mem_sdiff.mpr
      ⟨inLower (Finset.mem_sdiff.mp hb).1, (Finset.mem_sdiff.mp hb).2⟩
    exact (p1218_hull_outside_ovAdjacent
      (A := M.proposition1218StageTwoZ0 U.state U.lower)
      hpath hno Finset.sdiff_subset (Finset.Subset.refl _) outsideA outsideB).symm
  have unchanged := p1218_ovComponentNumber_state_congr U.state (U.state \ H)
    (G \ H) adjacent
  have marks : M.proposition1218StageTwoDegreeThree (U.state \ H)
      (U.lower ∩ (U.state \ H)) = G \ H :=
    p1218_largeCarrier_remaining_degreeThree hpath hno
  change M.proposition1218OvComponentNumber U.state G =
    M.proposition1218OvComponentNumber U.state
      (M.proposition1218StageTwoZ0 U.state U.lower) +
    M.proposition1218OvComponentNumber (U.state \ H)
      (M.proposition1218StageTwoDegreeThree (U.state \ H) (U.lower ∩ (U.state \ H)))
  rw [marks, partition, markedHull, unchanged]

/-- The actual large-carrier endpoint potential drop pays one tenth of
the original Z0 ov-component count, with no assumption of a positive seed
count or a replacement execution. -/
theorem p1218_largeCarrier_potential_gain
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b) :
    let H := M.proposition1218StageTwoLargeCarrier U.state U.lower
    (M.proposition1218OvComponentNumber U.state
      (M.proposition1218StageTwoZ0 U.state U.lower) : ℝ) / 10 ≤
      M.proposition1218StageTwoPotential U.state U.lower -
        M.proposition1218StageTwoPotential (U.state \ H) (U.lower ∩ (U.state \ H)) := by
  let H := M.proposition1218StageTwoLargeCarrier U.state U.lower
  have ordinary :
      ((M.proposition1218StageTwoLowerComponents (U.state \ H)
        (U.lower ∩ (U.state \ H))).card : ℝ) ≤
      ((M.proposition1218StageTwoLowerComponents U.state U.lower).card : ℝ) := by
    exact_mod_cast p1218_largeCarrier_lowerComponents_card_le hpath hno
  have marked :
      (M.proposition1218OvComponentNumber U.state
        (M.proposition1218StageTwoDegreeThree U.state U.lower) : ℝ) =
      (M.proposition1218OvComponentNumber U.state
        (M.proposition1218StageTwoZ0 U.state U.lower) : ℝ) +
      (M.proposition1218OvComponentNumber (U.state \ H)
        (M.proposition1218StageTwoDegreeThree (U.state \ H)
          (U.lower ∩ (U.state \ H))) : ℝ) := by
    exact_mod_cast p1218_largeCarrier_marked_balance hpath hno
  change (M.proposition1218OvComponentNumber U.state
      (M.proposition1218StageTwoZ0 U.state U.lower) : ℝ) / 10 ≤
    M.proposition1218StageTwoPotential U.state U.lower -
      M.proposition1218StageTwoPotential (U.state \ H) (U.lower ∩ (U.state \ H))
  unfold proposition1218StageTwoPotential
  linarith

end Boltzmann.Molecule.RawIncidence
