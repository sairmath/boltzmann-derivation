module

public import Boltzmann.Molecule.Cutting.Section15NativePriorTimeCover

/-!
# Nonprimitive pair repair from real prior-time coverage

Source: Lemma 12.6 and Proposition 15.1. The alternative chain supplies an
original atom absent from the current state. The prior-time invariant
locates it in a genuinely earlier output, even if that output came from
refining a previous A-pair. Actual three-shape supplies the fixed end;
original parent-time order supplies the same-point near-time inequality.
No unrefined output is retained as an imaginary comparison molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- Coverage supplies the real previous nonfixed port needed in (9.46). -/
theorem section15_native_goodThree_of_covered_time
    {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {prior : List (ToyCutReadOutput M d)} {S : Finset M.Atom}
    (cover : M.Section15NativePriorTimeCover d prior S)
    {output : ToyCutReadOutput M d}
    (wf : output.1.WellFormed) (allC : output.1.IsCMolecule)
    (three : output.1.incidence.PieceIsThree Finset.univ Finset.univ)
    {m q : M.Atom} (gone : q ∉ S)
    (currentTime : ∀ z ∈ support, ∀ a : output.1.incidence.Atom, (output.2 z).2 a = z.2 m)
    (close : ∀ z ∈ support, |z.2 m - z.2 q| ≤ initialLinkFarFactor d epsilon) :
    M.Section15NativeWeakGoodThree d epsilon support prior output := by
  obtain ⟨a, carrier, degree⟩ := three
  obtain ⟨fixedPort, fixedMember⟩ := output.1.incidence.toy_fixed_piece_port_of_degree_three
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts degree
  obtain ⟨fixedAt, fixedForm⟩ := (output.1.incidence.mem_fixedPiecePortsAt _ _ _ _).mp fixedMember
  rw [output.1.incidence.piecePortForm_of_inside
    (output.1.incidence.segmentIntact_univ _) (output.1.incidence.segmentIntact_univ _)] at fixedForm
  obtain ⟨previous, earlier, port, form, reads⟩ := cover q gone
  refine ⟨⟨a, carrier, degree⟩, a, carrier, allC a, ⟨fixedPort, fixedAt, fixedForm⟩,
    Or.inr ⟨previous, earlier, previous.1.incidence.portAtom port, port, rfl, form, ?_⟩⟩
  intro z member
  rw [currentTime z member a, reads z]
  exact close z member

/-- The real three/two macro is chosen from the A-shape. It needs only
the structural prior-time invariant, not a trace of unchanged earlier
outputs or a new output-goodness hypothesis. -/
theorem section15_nonprimitive_actual_near_good_of_cover
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    {d : ℕ} {epsilon : ℝ}
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (ordered : ∀ z ∈ support, ∀ a b, M.Parent a b → z.2 b ≤ z.2 a)
    {prior : List (ToyCutReadOutput M d)} {S : Finset M.Atom}
    (cover : M.Section15NativePriorTimeCover d prior S)
    {data : MoleculeData} (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hReader : ∀ (p : (M.toyRefinementPiece S S).Port)
      (z : Definition73AllEdgeRealAssociatedVariables d M),
      (reader z).1 (data.incidence.portEdge (stateMap.ports p)) =
        z.1 (M.portEdge (M.toyFreePortEquiv S p).val) ∧
      (reader z).2 (data.incidence.portAtom (stateMap.ports p)) =
        z.2 (M.portAtom (M.toyFreePortEquiv S p).val))
    {a b : M.Atom} (liveA : a ∈ S) (liveB : b ∈ S) (parent : M.Parent a b)
    (alternative : ∃ c, M.Parent a c ∧ Relation.TransGen M.Parent c b)
    (shape : M.PieceIsThirtyThreeA S {a, b})
    (close : ∀ z ∈ support, |z.2 a - z.2 b| ≤ initialLinkFarFactor d epsilon) :
    ∃ m n, m ≠ n ∧ ({a, b} : Finset M.Atom) = {m, n} ∧
      M.Section15NativeWeakGoodThree d epsilon support prior
        (M.section15NonprimitiveInnerReadOutput S stateMap wf {m, n} m d reader) ∧
      ∃ second : MoleculeData,
        (data.toyCutMacroExecution wf (M.toyCutStateSelection S stateMap {m, n})
          [M.toyCutStateSelection S stateMap {m}]).1 =
          [(M.section15NonprimitiveInnerReadOutput S stateMap wf {m, n} m d reader).1, second] ∧
        second.incidence.PieceIsTwo Finset.univ Finset.univ := by
  obtain ⟨q, gone, upper, lower⟩ := M.section15_thirtyThreeA_removed_intermediate
    path acyclic allC top bottom liveA liveB parent alternative shape
  obtain ⟨m, n, different, carrier, two⟩ := shape.2
  have live : ({m, n} : Finset M.Atom) ⊆ S := by
    rw [← carrier]
    intro atom member
    rcases Finset.mem_insert.mp member with rfl | equal
    · exact liveA
    · exact Finset.mem_singleton.mp equal ▸ liveB
  have inner : ({m} : Finset M.Atom) ⊆ {m, n} := by simp
  have member : m ∈ ({a, b} : Finset M.Atom) := by rw [carrier]; simp
  have degree : M.pieceDegree S {m} m = 3 := by
    rw [M.pieceDegree_eq_degreeIn path (M.isRegular_of_isCMolecule allC)
      (Finset.mem_singleton_self m)]
    rw [← M.pieceDegree_eq_degreeIn path (M.isRegular_of_isCMolecule allC) member]
    exact M.pieceDegree_eq_three_of_pieceIsThirtyThree shape.1 m member
  have actualThree := (M.section15_nonprimitive_actual_inner_three S stateMap path allC wf
    {m, n} {m} live inner).mpr ⟨m, rfl, degree⟩
  let free := data.toyCutOutput wf (M.toyCutStateSelection S stateMap {m, n}) true
  let freeWF := data.toyCutOutput_wellFormed wf (M.toyCutStateSelection S stateMap {m, n}) true
  let selected := data.toyCutFreeSelection wf (M.toyCutStateSelection S stateMap {m, n})
    (M.toyCutStateSelection S stateMap {m})
  have freeC := data.toyCutOutput_isCMolecule wf (M.toyCutStateSelection S stateMap {m, n}) true
    (stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule allC S S))
  refine ⟨m, n, different, carrier, ?_, ?_⟩
  · apply section15_native_goodThree_of_covered_time cover
      (free.toyCutOutput_wellFormed freeWF selected true)
      (free.toyCutOutput_isCMolecule freeWF selected true freeC) actualThree gone
    · intro z hz atom
      exact M.section15_nonprimitive_inner_reader_time S stateMap wf d reader hReader {m, n} m atom z
    · intro z hz
      have both := section15_time_gaps_le_of_between
        (M.section15_time_le_of_precedes z.2 (ordered z hz) lower)
        (M.section15_time_le_of_precedes z.2 (ordered z hz) upper) (close z hz)
      rcases Finset.mem_insert.mp member with rfl | equal
      · exact both.1
      · exact Finset.mem_singleton.mp equal ▸ both.2
  · have leftover : ({m, n} : Finset M.Atom) \ {m} = {n} := by
      ext atom
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨equal | equal, absent⟩
        · exact False.elim (absent equal)
        · exact equal
      · intro equal
        exact ⟨Or.inr equal, fun other => different (other.symm.trans equal)⟩
    have actualTwo := (M.section15_nonprimitive_actual_inner_two S stateMap path allC wf
      {m, n} {m} live inner).mpr (by
        simpa only [Finset.sdiff_singleton_eq_erase, leftover] using
          (show M.PieceIsTwo (S.erase m) {n} from ⟨n, rfl, two⟩))
    rw [data.toyCutMacroExecution_singleton]
    exact ⟨_, rfl, actualTwo⟩

end
end Boltzmann.Molecule.RawIncidence
