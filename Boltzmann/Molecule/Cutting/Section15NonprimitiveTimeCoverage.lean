module

public import Boltzmann.Molecule.Cutting.Section15NativePriorTimeCover

/-!
# Real binary A-refinement preserves earlier original-time witnesses

Source: Lemma 12.6 and Proposition 15.1. The second output is the actual
inner FIXED singleton, not a new free cut or the saved outer remainder.
Both singleton outputs read the exact original atom times. Their proved
three/two degrees provide nonfixed ports, so subsequent (9.46) witnesses
remain available after a previous A-pair has been refined.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical

def section15NonprimitiveInnerFixedReadOutput (M : RawIncidence) (S : Finset M.Atom)
    {data : MoleculeData}
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (wf : data.WellFormed) (A : Finset M.Atom) (m : M.Atom) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) : ToyCutReadOutput M d :=
  let free := data.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true
  let freeWF := data.toyCutOutput_wellFormed wf (M.toyCutStateSelection S stateMap A) true
  let selected := data.toyCutFreeSelection wf (M.toyCutStateSelection S stateMap A)
    (M.toyCutStateSelection S stateMap {m})
  ⟨free.toyCutOutput freeWF selected false,
    free.toyCutOutputReader freeWF selected false d ∘
      data.toyCutOutputReader wf (M.toyCutStateSelection S stateMap A) true d ∘ reader⟩

variable (M : RawIncidence) (S : Finset M.Atom) {data : MoleculeData}
  (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
  (wf : data.WellFormed) (d : ℕ)
  (reader : Definition73AllEdgeRealAssociatedVariables d M →
    Definition73AllEdgeRealAssociatedVariables d data.incidence)
  (hReader : ∀ (p : (M.toyRefinementPiece S S).Port)
    (z : Definition73AllEdgeRealAssociatedVariables d M),
    (reader z).1 (data.incidence.portEdge (stateMap.ports p)) =
      z.1 (M.portEdge (M.toyFreePortEquiv S p).val) ∧
    (reader z).2 (data.incidence.portAtom (stateMap.ports p)) =
      z.2 (M.portAtom (M.toyFreePortEquiv S p).val))

include hReader in
/-- Every atom of the literal saved inner fixed singleton reads n, through
both actual cut decoders. No inverse image support is postulated. -/
theorem section15_nonprimitive_inner_fixed_reader_time (m n : M.Atom)
    (atom : (M.section15NonprimitiveInnerFixedReadOutput S stateMap wf {m, n} m d reader).1.incidence.Atom)
    (z : Definition73AllEdgeRealAssociatedVariables d M) :
    ((M.section15NonprimitiveInnerFixedReadOutput S stateMap wf {m, n} m d reader).2 z).2 atom = z.2 n := by
  let free := data.toyCutOutput wf (M.toyCutStateSelection S stateMap {m, n}) true
  let freeWF := data.toyCutOutput_wellFormed wf (M.toyCutStateSelection S stateMap {m, n}) true
  let selected := data.toyCutFreeSelection wf (M.toyCutStateSelection S stateMap {m, n})
    (M.toyCutStateSelection S stateMap {m})
  let middle := (free.toyCutOutputAtoms freeWF selected false atom).val
  let original := (data.toyCutOutputAtoms wf (M.toyCutStateSelection S stateMap {m, n}) true middle).val
  have outside : middle ∉ selected := by
    exact of_decide_eq_false (free.toyCutOutputAtoms freeWF selected false atom).property
  have live : original ∈ M.toyCutStateSelection S stateMap {m, n} :=
    of_decide_eq_true (data.toyCutOutputAtoms wf (M.toyCutStateSelection S stateMap {m, n}) true middle).property
  have pair := (M.mem_toyCutStateSelection S stateMap {m, n} original).mp live
  have notFirst : (M.toyFreeAtomEquiv S (stateMap.atoms.symm original)).val ≠ m := by
    intro equal
    apply outside
    apply (data.mem_toyCutFreeSelection wf _ _ middle).mpr
    exact (M.mem_toyCutStateSelection S stateMap {m} original).mpr (Finset.mem_singleton.mpr equal)
  have second : (M.toyFreeAtomEquiv S (stateMap.atoms.symm original)).val = n := by
    rcases Finset.mem_insert.mp pair with first | second
    · exact (notFirst first).elim
    · exact Finset.mem_singleton.mp second
  change (reader z).2 original = z.2 n
  rw [M.section15_current_reader_atom S stateMap wf d reader hReader original z, second]

/-- The exact complete reader list of the binary macro, in free-before-
fixed order. The saved outer remainder is deliberately not in this list. -/
theorem section15_nonprimitive_binary_readers (m n : M.Atom) :
    (data.toyCutMacroExecutionReaders wf (M.toyCutStateSelection S stateMap {m, n})
      [M.toyCutStateSelection S stateMap {m}] M d reader).1 =
    [M.section15NonprimitiveInnerReadOutput S stateMap wf {m, n} m d reader,
      M.section15NonprimitiveInnerFixedReadOutput S stateMap wf {m, n} m d reader] := by
  simp only [MoleculeData.toyCutMacroExecutionReaders, MoleculeData.toyCutExecutionReaders,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  rfl

include hReader in
/-- A real three/two binary macro covers both original removed atoms.
Thus it can replace the unsplit pair in every later weak-time witness. -/
theorem section15_nonprimitive_binary_time_coverage
    (allC : M.IsCMolecule) (m n : M.Atom)
    (three : (M.section15NonprimitiveInnerReadOutput S stateMap wf {m, n} m d reader).1.incidence.PieceIsThree
      Finset.univ Finset.univ)
    (two : (M.section15NonprimitiveInnerFixedReadOutput S stateMap wf {m, n} m d reader).1.incidence.PieceIsTwo
      Finset.univ Finset.univ) :
    ∀ q ∈ ({m, n} : Finset M.Atom),
      ∃ output ∈ (data.toyCutMacroExecutionReaders wf (M.toyCutStateSelection S stateMap {m, n})
          [M.toyCutStateSelection S stateMap {m}] M d reader).1,
        ∃ p : output.1.incidence.Port,
          (output.1.incidence.edgeForm (output.1.incidence.portEdge p) = .nonemptyEnd .free ∨
            output.1.incidence.edgeForm (output.1.incidence.portEdge p) = .bond) ∧
          ∀ z, (output.2 z).2 (output.1.incidence.portAtom p) = z.2 q := by
  let free := data.toyCutOutput wf (M.toyCutStateSelection S stateMap {m, n}) true
  let freeWF := data.toyCutOutput_wellFormed wf (M.toyCutStateSelection S stateMap {m, n}) true
  let selected := data.toyCutFreeSelection wf (M.toyCutStateSelection S stateMap {m, n})
    (M.toyCutStateSelection S stateMap {m})
  have freeC := data.toyCutOutput_isCMolecule wf (M.toyCutStateSelection S stateMap {m, n}) true
    (stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule allC S S))
  intro q member
  rw [M.section15_nonprimitive_binary_readers S stateMap wf d reader m n]
  rcases Finset.mem_insert.mp member with rfl | second
  · obtain ⟨a, _, degree⟩ := three
    obtain ⟨p, atAtom, form⟩ := section15_native_nonfixed_port_of_degree
      (free.toyCutOutput_wellFormed freeWF selected true)
      (free.toyCutOutput_isCMolecule freeWF selected true freeC) a (by
        change 0 < (M.section15NonprimitiveInnerReadOutput S stateMap wf {q, n} q d reader).1.incidence.pieceDegree
          Finset.univ Finset.univ a
        rw [degree]; decide)
    refine ⟨_, List.mem_cons_self, p, form, ?_⟩
    intro z
    exact M.section15_nonprimitive_inner_reader_time S stateMap wf d reader hReader {q, n} q _ z
  · have equal := Finset.mem_singleton.mp second
    subst q
    obtain ⟨a, _, degree⟩ := two
    obtain ⟨p, atAtom, form⟩ := section15_native_nonfixed_port_of_degree
      (free.toyCutOutput_wellFormed freeWF selected false)
      (free.toyCutOutput_isCMolecule freeWF selected false freeC) a (by
        change 0 < (M.section15NonprimitiveInnerFixedReadOutput S stateMap wf {m, n} m d reader).1.incidence.pieceDegree
          Finset.univ Finset.univ a
        rw [degree.1]; decide)
    refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), p, form, ?_⟩
    intro z
    exact M.section15_nonprimitive_inner_fixed_reader_time S stateMap wf d reader hReader m n _ z

end
end Boltzmann.Molecule.RawIncidence
