module

public import Boltzmann.Molecule.Cutting.Section15Select2ProperDegrees
public import Boltzmann.Molecule.Cutting.Section15Select2RankBound

/-!
# Proposition 15.8: the actual SELECT2 output is a proper forest

Locked source: arXiv:2408.07818v3, printed page 183.
The selected set is the union output by the constructed Definition-15.7
execution. The cut state is literally `A \ SELECT2`, and the forest is the
induced multigraph with the original bond identities. Initial degrees and
the seed `Z` are measured in `A`; final degrees are measured in the cut
state. The standard structural no-two-ov-segments assumption is explicit.
This file combines the independently proved original constant-10 bound
with properness and preservation of the forest left after removing `Y`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Forests restrict on the literal induced bond multigraph. In particular,
parallel bonds and loops are not lost by passage to a simple graph. -/
theorem section15_induced_forest_subset (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) {S T : Finset M.Atom}
    (subset : S ⊆ T) (forest : (M.inducedBondMultigraph orientation T).IsForest) :
    (M.inducedBondMultigraph orientation S).IsForest := by
  have zero := (M.inducedBondMultigraph orientation T).circuitRank_eq_zero_iff_isForest.mpr forest
  rw [M.inducedBondMultigraph_circuitRank_eq_recollisionNumber] at zero
  apply (M.inducedBondMultigraph orientation S).circuitRank_eq_zero_iff_isForest.mp
  rw [M.inducedBondMultigraph_circuitRank_eq_recollisionNumber]
  have mono := M.section15RecollisionNumber_mono orientation subset
  have nonnegative := M.recollisionNumber_nonneg orientation S
  omega

/-- The actual SELECT2 output removes at least `Y`, so the original
forest-after-`Y` hypothesis gives a forest on the exact resulting carrier. -/
theorem section15SELECT2_forest (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A Z Y : Finset M.Atom)
    (hZ : Z ⊆ A) (hY : Y ⊆ A)
    (forest : (M.inducedBondMultigraph orientation (A \ Y)).IsForest) :
    (M.inducedBondMultigraph orientation
      (A \ M.section15SELECT2 orientation A Z Y hZ hY)).IsForest := by
  apply M.section15_induced_forest_subset orientation ?_ forest
  intro atom member
  obtain ⟨inside, outside⟩ := Finset.mem_sdiff.mp member
  refine Finset.mem_sdiff.mpr ⟨inside, ?_⟩
  intro marked
  exact outside ((M.section15SELECT2_seed_subset orientation A Z Y hZ hY).1
    (Finset.mem_union_right _ marked))

/-- Properness is proved for the chosen execution, not supplied as an
invariant or assumed as a conclusion. The initial degree-three seed is
contained in `Z`; the paper's literal seed is used in the final theorem. -/
theorem section15SELECT2_proper (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (noParallel : M.NoTwoOvSegments)
    (A Z Y : Finset M.Atom) (hZ : Z ⊆ A) (hY : Y ⊆ A)
    (noBottom : M.NoCBottomFixedEndIn A A)
    (noTwo : ∀ atom ∈ A, M.degreeIn A atom ≠ 2)
    (seed : M.section15DegreeThreeAtoms A ⊆ Z) :
    M.ToyProper (A \ M.section15SELECT2 orientation A Z Y hZ hY)
      (A \ M.section15SELECT2 orientation A Z Y hZ hY) := by
  have spec := M.section15Select2Execution_spec orientation A Y Z hY hZ
  apply M.section15Select2Terminal_proper orientation path acyclic hC htop hbottom
    noParallel A (M.section15Select2Execution orientation A Y Z hY hZ).2
    spec.2.1 spec.2.2.2.1 noBottom noTwo
  intro atom marked
  exact spec.2.2.1 (Finset.mem_union_left _ (seed marked))

/-- Proposition 15.8 on the source cut carrier, with the literal original
degree-three seed and the original integer recollision number. The
selected output and its current degrees are constructed, and no forest or
properness property of that output is an input. -/
theorem section15SELECT2_properForest_and_card_le (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (noParallel : M.NoTwoOvSegments)
    (A Y : Finset M.Atom) (hY : Y ⊆ A)
    (noBottom : M.NoCBottomFixedEndIn A A)
    (noTwo : ∀ atom ∈ A, M.degreeIn A atom ≠ 2)
    (forestAfterY : (M.inducedBondMultigraph orientation (A \ Y)).IsForest) :
    let Z := M.section15DegreeThreeAtoms A
    let S := M.section15SELECT2 orientation A Z Y (Finset.filter_subset _ _) hY
    M.ToyProper (A \ S) (A \ S) ∧
      (M.inducedBondMultigraph orientation (A \ S)).IsForest ∧
      (S.card : ℤ) ≤ 10 * ((Y.card : ℤ) + (Z.card : ℤ) +
        M.recollisionNumber orientation A) := by
  dsimp only
  exact ⟨M.section15SELECT2_proper orientation path acyclic hC htop hbottom noParallel
      A (M.section15DegreeThreeAtoms A) Y (Finset.filter_subset _ _) hY noBottom noTwo
      Finset.Subset.rfl,
    M.section15SELECT2_forest orientation A (M.section15DegreeThreeAtoms A) Y
      (Finset.filter_subset _ _) hY forestAfterY,
    M.section15SELECT2_card_le orientation A (M.section15DegreeThreeAtoms A) Y
      (Finset.filter_subset _ _) hY⟩

end
end Boltzmann.Molecule.RawIncidence
