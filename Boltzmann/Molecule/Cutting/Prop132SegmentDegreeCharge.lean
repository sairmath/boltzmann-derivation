module

public import Boltzmann.Molecule.Cutting.Prop132BoundaryCounts
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Proposition 13.2: charge selected-segment degrees to original M2 edges

Double-count the actual atom--segment incidences. An internal edge has two
endpoints, a boundary edge has only one endpoint in the broken family, and
an outside edge has none. Restricting further to the selected subfamily
therefore gives the degree-sum bound needed for the second part of (13.2).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Number of original M2 edge identities incident to one original label. -/
noncomputable def proposition132SegmentDegree (M : RawIncidence)
    (U : M.proposition1217UD) (label : M.MaximalOvSegment) : ℕ := by
  classical
  exact ((M.proposition132LowerTwoConnections U).filter
    (fun a => label ∈ M.proposition1218StageThreeUpperCrossingSegments U {a})).card

private theorem degree_double_count (U : M.proposition1217UD)
    (selected : Finset M.MaximalOvSegment) :
    (∑ label ∈ selected, M.proposition132SegmentDegree U label) =
      ∑ a ∈ M.proposition132LowerTwoConnections U,
        (M.proposition1218StageThreeUpperCrossingSegments U {a} ∩ selected).card := by
  classical
  have count := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := selected) (t := M.proposition132LowerTwoConnections U)
    (fun label a => label ∈ M.proposition1218StageThreeUpperCrossingSegments U {a})
  simpa only [proposition132SegmentDegree, Finset.bipartiteAbove, Finset.bipartiteBelow,
    Finset.filter_mem_eq_inter, Finset.inter_comm] using count

/-- The original degree sum over selected labels charges twice to an
internal M2 edge, once to a boundary M2 edge and zero to an outside edge. -/
theorem p132_selected_segment_degree_sum_le
    (path : M.LinePathWellFormed) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (selected labels : Finset M.MaximalOvSegment) (inside : selected ⊆ labels) :
    (∑ label ∈ selected, M.proposition132SegmentDegree U label) ≤
      2 * (M.proposition132InternalTwoConnections U labels).card +
        (M.proposition132BoundaryTwoConnections U labels).card := by
  classical
  let seeds := M.proposition132LowerTwoConnections U
  let ends (a : M.Atom) := M.proposition1218StageThreeUpperCrossingSegments U {a}
  have pointwise (a : M.Atom) (member : a ∈ seeds) :
      (ends a ∩ selected).card ≤ (if ends a ⊆ labels then 2 else 0) +
        (if (ends a ∩ labels).Nonempty ∧ ¬ ends a ⊆ labels then 1 else 0) := by
    obtain ⟨i, j, different, endpoints⟩ := p132_lowerTwo_exact_two_labels path noTwo top noReverse
      ((p132_mem_lowerTwoConnections U a).mp member)
    have two : (ends a).card = 2 := by
      change (M.proposition1218StageThreeUpperCrossingSegments U {a}).card = 2
      rw [endpoints, Finset.card_pair different]
    have bound : (ends a ∩ selected).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq two
    by_cases internal : ends a ⊆ labels
    · simpa [internal] using bound
    · by_cases boundary : (ends a ∩ labels).Nonempty
      · have notTwo : (ends a ∩ selected).card ≠ 2 := by
          intro equal
          have full : ends a ∩ selected = ends a :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [two, equal])
          apply internal
          intro label atAtom
          exact inside (Finset.mem_inter.mp (full.symm ▸ atAtom)).2
        have one : (ends a ∩ selected).card ≤ 1 := by omega
        simpa [internal, boundary] using one
      · have empty : ends a ∩ selected = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro label atBoth
          obtain ⟨atAtom, atSelected⟩ := Finset.mem_inter.mp atBoth
          exact boundary ⟨label, Finset.mem_inter.mpr ⟨atAtom, inside atSelected⟩⟩
        simp [empty, internal, boundary]
  have bound := Finset.sum_le_sum pointwise
  rw [Finset.sum_add_distrib] at bound
  have internalSum : (∑ a ∈ seeds, if ends a ⊆ labels then 2 else 0) =
      2 * (M.proposition132InternalTwoConnections U labels).card := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    rfl
  have boundarySum : (∑ a ∈ seeds,
      if (ends a ∩ labels).Nonempty ∧ ¬ ends a ⊆ labels then 1 else 0) =
      (M.proposition132BoundaryTwoConnections U labels).card := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one]
    rfl
  rw [internalSum, boundarySum] at bound
  rw [degree_double_count]
  exact bound

/-- The source lower forest pays the internal contribution in the same
degree count, leaving precisely the boundary term and twice |L1|. -/
theorem p132_selected_segment_degree_sum_forest
    (path : M.LinePathWellFormed) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} (forest : M.IsForestIn hbond U.lower)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (selected labels : Finset M.MaximalOvSegment) (inside : selected ⊆ labels) :
    (∑ label ∈ selected, M.proposition132SegmentDegree U label) ≤
      2 * labels.card + (M.proposition132BoundaryTwoConnections U labels).card := by
  have bound := p132_selected_segment_degree_sum_le path noTwo top noReverse selected labels inside
  have internal := p132_internal_twoConnections_card_le path noTwo top hbond forest noReverse labels
  omega

end Boltzmann.Molecule.RawIncidence
