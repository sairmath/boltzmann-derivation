module

public import Boltzmann.Molecule.Cutting.Prop132SegmentDegreeCharge

/-!
# Proposition 13.2: equation (13.2) for the same actual crowded execution

The selecting threshold is read as the original auxiliary degree through
an exact equality of atom sets. Summing it over the actual distinct L0 and
using the original lower incidence forest yields both lower bounds for P1.
All sets come from the same trace; no degree sum or boundary budget is an
input. The original real threshold is retained without rounding.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The auxiliary degree of an intact upper-crossing label equals the
literal number of original M2 atoms on its maximal segment. -/
theorem p132_segment_degree_eq_seed_card
    (U : M.proposition1217UD) (e : M.Edge)
    (intact : M.SegmentIntact U.state e)
    (upper : ∃ u ∈ U.upper, u ∈ M.segmentAtoms e) :
    M.proposition132SegmentDegree U (M.maximalOvSegmentOf e) =
      (M.proposition132LowerTwoConnections U ∩ M.segmentAtoms e).card := by
  classical
  unfold proposition132SegmentDegree
  apply congrArg Finset.card
  ext a
  simp only [Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨seed, member⟩
    obtain ⟨f, hf, equal⟩ := Finset.mem_image.mp member
    obtain ⟨_, _, b, singleton, onF, _⟩ := Finset.mem_filter.mp hf
    obtain rfl := Finset.mem_singleton.mp singleton
    have same := (p1218_boundary_segmentOf_eq f e).mp equal
    exact ⟨seed, M.segmentAtoms_congr same ▸ onF⟩
  · rintro ⟨seed, onE⟩
    exact ⟨seed, Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, intact, a, Finset.mem_singleton_self _, onE, upper⟩, rfl⟩⟩

/-- Both boundary bounds in (13.2), together with the original P1/P2
coverage inequality, for the very same source-generated crowded trace. -/
theorem p132_crowded_trace_equation132
    (path : M.LinePathWellFormed) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} (forest : M.IsForestIn hbond U.lower)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {T : Finset M.Atom} {A : ℝ} (threshold : 2 ≤ A) {actions : List (M.Edge × M.Atom)}
    (trace : M.proposition132CrowdedTrace (M.proposition132LowerTwoConnections U) A U.state actions T) :
    let L0 := (actions.map (fun action => M.maximalOvSegmentOf action.1)).toFinset
    let L1 := M.proposition1218StageThreeUpperCrossingSegments U (actions.map Prod.snd).toFinset
    let P1 := M.proposition132BoundaryTwoConnections U L1
    let N := M.proposition132NeighborSegments U L1
    let P2 := M.proposition132LowerTwoConnections U \ (M.proposition132InternalTwoConnections U L1 ∪ P1)
    L0.card = actions.length ∧ L0 ⊆ L1 ∧ L1.card ≤ 2 * L0.card ∧
      P1.card ≤ N.card + L1.card ∧
      A * (L0.card : ℝ) - 2 * (L1.card : ℝ) ≤ (P1.card : ℝ) ∧
      (A / 2 - 2) * (L1.card : ℝ) ≤ (P1.card : ℝ) ∧
      (M.proposition132LowerTwoConnections U).card ≤ P1.card + P2.card + L1.card := by
  classical
  intro L0 L1 P1 N P2
  obtain ⟨count, included, two⟩ := p132_crowded_selected_broken_labels path noTwo top noReverse threshold trace
  have degreeLower (label : M.MaximalOvSegment) (member : label ∈ L0) :
      A ≤ (M.proposition132SegmentDegree U label : ℝ) := by
    obtain ⟨action, inActions, equal⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    obtain ⟨intact, crowded, _selected, _onSegment⟩ := trace.action_data action inActions
    have upper := p132_crowded_segment_crosses_upper path noTwo top noReverse intact (threshold.trans crowded)
    rw [← equal, p132_segment_degree_eq_seed_card U action.1 intact upper]
    exact crowded
  have lowerSum : A * (L0.card : ℝ) ≤ ∑ label ∈ L0, (M.proposition132SegmentDegree U label : ℝ) := by
    calc
      A * (L0.card : ℝ) = ∑ _label ∈ L0, A := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum degreeLower
  have degreeUpper := p132_selected_segment_degree_sum_forest path noTwo top hbond forest noReverse L0 L1 included
  have upperSum : (∑ label ∈ L0, (M.proposition132SegmentDegree U label : ℝ)) ≤
      2 * (L1.card : ℝ) + (P1.card : ℝ) := by exact_mod_cast degreeUpper
  have twoReal : (L1.card : ℝ) ≤ 2 * (L0.card : ℝ) := by exact_mod_cast two
  have scaled := mul_le_mul_of_nonneg_left twoReal (by linarith : 0 ≤ A / 2)
  have boundary := p132_boundary_twoConnections_card_le path noTwo top hbond forest noReverse L1
  refine ⟨count, included, two, ?_, ?_, ?_,
    p132_boundary_outside_cover path noTwo top hbond forest noReverse L1⟩
  · simpa only [Nat.add_comm] using boundary
  · linarith
  · nlinarith

end Boltzmann.Molecule.RawIncidence
