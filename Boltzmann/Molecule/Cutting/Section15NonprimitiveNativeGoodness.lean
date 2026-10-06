module

public import Boltzmann.Molecule.Cutting.Section15NonprimitiveActualReaders

/-!
# Actual same-source good-three output in nonprimitive refinement

Source: Definition 9.4(3a), Lemma 12.6, and Proposition 15.1. The current
inner free singleton and the genuinely earlier complete output both read
the SAME original point. The current fixed end comes from its proved
actual three-shape. The earlier free-end-or-bond witness comes from its
actual original-piece certificate, not a supplied goodness condition.
The near-time wrapper derives the earlier atom from the original chain
and chronological trace. Global support realization and trace assembly
remain separate source obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- A genuine current three and a genuine earlier positive-degree piece
satisfy the native time alternative with their two common-source readers. -/
theorem section15_native_goodThree_of_prior_time
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {prior : List (ToyCutReadOutput M d)} {output previous : ToyCutReadOutput M d}
    (wf : output.1.WellFormed) (outputC : output.1.IsCMolecule)
    (shape : output.1.incidence.PieceIsThree Finset.univ Finset.univ)
    (earlier : previous ∈ prior) {entry : Finset M.Atom × Finset M.Atom}
    (certificate : M.Section15WeakReadPiece d entry previous)
    {m q : M.Atom} (member : q ∈ entry.2)
    (positive : 0 < M.pieceDegree entry.1 entry.2 q)
    (currentTime : ∀ z ∈ support, ∀ a : output.1.incidence.Atom, (output.2 z).2 a = z.2 m)
    (close : ∀ z ∈ support, |z.2 m - z.2 q| ≤ initialLinkFarFactor d epsilon) :
    M.Section15NativeWeakGoodThree d epsilon support prior output := by
  obtain ⟨a, carrier, degree⟩ := shape
  obtain ⟨fixedPort, fixedMember⟩ := output.1.incidence.toy_fixed_piece_port_of_degree_three
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts degree
  obtain ⟨fixedAt, fixedForm⟩ := (output.1.incidence.mem_fixedPiecePortsAt _ _ _ _).mp fixedMember
  have nativeFixed : output.1.incidence.edgeForm (output.1.incidence.portEdge fixedPort) =
      .nonemptyEnd .fixed := by
    rw [output.1.incidence.piecePortForm_of_inside
      (output.1.incidence.segmentIntact_univ _) (output.1.incidence.segmentIntact_univ _)] at fixedForm
    exact fixedForm
  obtain ⟨p, atAtom, form⟩ := M.section15_piece_positive_degree_nonfixed_port path allC positive
  have retained : M.portAtom p ∈ entry.2 := atAtom.symm ▸ member
  let actualPort := certificate.liftPort p retained
  refine ⟨⟨a, carrier, degree⟩, a, carrier, outputC a,
    ⟨fixedPort, fixedAt, nativeFixed⟩,
    Or.inr ⟨previous, earlier, previous.1.incidence.portAtom actualPort, actualPort, rfl, ?_, ?_⟩⟩
  · have forms := certificate.liftPort_form path allC p retained
    exact form.elim (fun free => Or.inl (forms.trans free)) (fun bond => Or.inr (forms.trans bond))
  · intro z hz
    rw [currentTime z hz a]
    have previousTime := certificate.liftPort_time p retained z
    simpa only [actualPort, previousTime, atAtom] using close z hz

/-- The actual first inner free output, decorated by BOTH cut readers
composed with the existing current-state reader. -/
def section15NonprimitiveInnerReadOutput (M : RawIncidence) (S : Finset M.Atom)
    {data : MoleculeData}
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (wf : data.WellFormed) (A : Finset M.Atom) (m : M.Atom) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) : ToyCutReadOutput M d :=
  let free := data.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true
  let freeWF := data.toyCutOutput_wellFormed wf (M.toyCutStateSelection S stateMap A) true
  let selected := data.toyCutFreeSelection wf (M.toyCutStateSelection S stateMap A)
    (M.toyCutStateSelection S stateMap {m})
  ⟨free.toyCutOutput freeWF selected true,
    free.toyCutOutputReader freeWF selected true d ∘
      data.toyCutOutputReader wf (M.toyCutStateSelection S stateMap A) true d ∘ reader⟩

/-- The near-time branch has a real native weak-good first output and a
real second two-output. The removed intermediate and the previous output
are derived from the exact original trace and its constructed certificates. -/
theorem section15_nonprimitive_actual_near_good
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    {d : ℕ} {epsilon : ℝ}
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (ordered : ∀ z ∈ support, ∀ a b, M.Parent a b → z.2 b ≤ z.2 a)
    {priorRecords : List (Finset M.Atom × Finset M.Atom)} {S : Finset M.Atom}
    (trace : M.Section15OptionOneOriginalTrace Finset.univ priorRecords S)
    (positive : ∀ entry ∈ priorRecords, ∀ q ∈ entry.2, 0 < M.pieceDegree entry.1 entry.2 q)
    {priorOutputs : List (ToyCutReadOutput M d)}
    (prior : List.Forall₂ (fun out record => Nonempty (M.Section15WeakReadPiece d record out))
      priorOutputs priorRecords)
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
      M.Section15NativeWeakGoodThree d epsilon support priorOutputs
        (M.section15NonprimitiveInnerReadOutput S stateMap wf {m, n} m d reader) ∧
      ∃ second : MoleculeData,
        (data.toyCutMacroExecution wf (M.toyCutStateSelection S stateMap {m, n})
          [M.toyCutStateSelection S stateMap {m}]).1 =
          [(M.section15NonprimitiveInnerReadOutput S stateMap wf {m, n} m d reader).1, second] ∧
        second.incidence.PieceIsTwo Finset.univ Finset.univ := by
  obtain ⟨m, n, different, carrier, good, two⟩ := M.section15_nonprimitive_near_refinement
    path acyclic allC top bottom support ordered trace positive liveA liveB parent alternative shape close
  have live : ({m, n} : Finset M.Atom) ⊆ S := by
    rw [← carrier]
    intro atom member
    rcases Finset.mem_insert.mp member with rfl | equal
    · exact liveA
    · exact Finset.mem_singleton.mp equal ▸ liveB
  have inner : ({m} : Finset M.Atom) ⊆ {m, n} := by simp
  have actualThree := (M.section15_nonprimitive_actual_inner_three S stateMap path allC wf
    {m, n} {m} live inner).mpr good.1
  obtain ⟨q, gone, upper, lower⟩ := M.section15_thirtyThreeA_removed_intermediate
    path acyclic allC top bottom liveA liveB parent alternative shape
  obtain ⟨entry, recorded, contains⟩ := trace.mem_cut_of_not_mem_final (Finset.mem_univ q) gone
  obtain ⟨previous, previousMember, ⟨certificate⟩⟩ := section15_list_related prior.flip entry recorded
  let free := data.toyCutOutput wf (M.toyCutStateSelection S stateMap {m, n}) true
  let freeWF := data.toyCutOutput_wellFormed wf (M.toyCutStateSelection S stateMap {m, n}) true
  let selected := data.toyCutFreeSelection wf (M.toyCutStateSelection S stateMap {m, n})
    (M.toyCutStateSelection S stateMap {m})
  have freeC := data.toyCutOutput_isCMolecule wf (M.toyCutStateSelection S stateMap {m, n}) true
    (stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule allC S S))
  refine ⟨m, n, different, carrier, ?_, ?_⟩
  · apply M.section15_native_goodThree_of_prior_time path allC
      (free.toyCutOutput_wellFormed freeWF selected true)
      (free.toyCutOutput_isCMolecule freeWF selected true freeC)
      actualThree previousMember certificate contains (positive entry recorded q contains)
    · intro z hz atom
      exact M.section15_nonprimitive_inner_reader_time S stateMap wf d reader hReader {m, n} m atom z
    · intro z hz
      have both := section15_time_gaps_le_of_between
        (M.section15_time_le_of_precedes z.2 (ordered z hz) lower)
        (M.section15_time_le_of_precedes z.2 (ordered z hz) upper) (close z hz)
      have member : m ∈ ({a, b} : Finset M.Atom) := carrier.symm ▸ Finset.mem_insert_self m {n}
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
      {m, n} {m} live inner).mpr (by simpa only [Finset.sdiff_singleton_eq_erase, leftover] using two)
    rw [data.toyCutMacroExecution_singleton]
    exact ⟨_, rfl, actualTwo⟩

end
end Boltzmann.Molecule.RawIncidence
