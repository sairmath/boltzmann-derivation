module

public import Boltzmann.Molecule.Cutting.Prop1218UpperLowerSegment

/-!
# MAINUD (3)(a) produces the actual lower repair geometry

If the chosen upper atom has no degree-three lower ov-neighbour, cutting
that upper atom turns each affected lower neighbour from four to three.
The actual incidence forest separates these neighbours after the cut.
The whole state changes while the lower carrier remains literally intact.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The legal upper singleton branch constructs the reference geometry
required by lower normalization. Its boundary-four property and component
single-loss separation are derived from the actual source conditions. -/
theorem p1218_upper_single_lower_nearProper
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (proper : M.proposition1218StageThreeOvProper hbond U.state U.lower)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (none : M.proposition1218SourceUpperTwoConnections U = ∅)
    {p : M.Atom} (hp : p ∈ U.upper)
    (noMarked : ∀ q ∈ U.lower, M.degreeIn U.state q = 3 →
      ¬ M.proposition1218OvAdjacentIn U.state p q) :
    M.proposition1218LowerLayerNearProper hbond U.state (U.state \ {p}) U.lower := by
  classical
  have different {q : M.Atom} (hq : q ∈ U.lower) : q ≠ p := by
    intro equal
    exact Finset.disjoint_left.mp U.disjoint_parts (equal.symm ▸ hp) hq
  have alive {q : M.Atom} (hq : q ∈ U.lower) : q ∈ U.lower \ {p} :=
    Finset.mem_sdiff.mpr ⟨hq, by simpa using different hq⟩
  have unchanged {q : M.Atom} (hq : q ∈ U.lower)
      (outside : ¬ M.proposition1218OvAdjacentIn U.state q p) :
      M.degreeIn (U.state \ {p}) q = M.degreeIn U.state q := by
    apply p1218_boundary_degree_eq_of_not_mem path regular
      (proposition1217_lower_subset_state U) (alive hq)
    intro boundary
    obtain ⟨_, x, singleton, near⟩ := (p1218_mem_stageTwoOvBoundary U.state U.lower {p} q).mp boundary
    exact outside ((Finset.mem_singleton.mp singleton) ▸ near)
  have changedNear {q : M.Atom} (hq : q ∈ U.lower)
      (changed : M.degreeIn (U.state \ {p}) q ≠ M.degreeIn U.state q) :
      M.proposition1218OvAdjacentIn U.state q p := by
    by_contra outside
    exact changed (unchanged hq outside)
  refine ⟨Finset.sdiff_subset, ?_, proper, ?_, ?_⟩
  · intro q hq
    exact Finset.mem_sdiff.mpr ⟨proposition1217_lower_subset_state U hq,
      (Finset.mem_sdiff.mp (alive hq)).2⟩
  · intro q hq
    by_cases near : M.proposition1218OvAdjacentIn U.state q p
    · have four : M.degreeIn U.state q = 4 :=
        (proper.2.1 q hq).resolve_left (fun three => noMarked q hq three near.symm)
      have law := M.degreeIn_erase_of_ovAdjacentIn path acyclic regular noTwo
        (proposition1217_lower_subset_state U hq) (different hq) near
      rw [← Finset.sdiff_singleton_eq_erase, four] at law
      exact Or.inr ⟨four, by omega⟩
    · exact Or.inl (unchanged hq near)
  · intro q r same qChanged rChanged
    exact p1218_upper_single_lower_neighbours_separated path acyclic noTwo
      proper.1 noReverse none hp (changedNear q.property qChanged)
        (changedNear r.property rChanged) same

end Boltzmann.Molecule.RawIncidence
