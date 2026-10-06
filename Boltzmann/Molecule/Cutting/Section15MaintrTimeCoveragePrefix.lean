module

public import Boltzmann.Molecule.Cutting.Section15MaintrTimeCoverageCore
public import Boltzmann.Molecule.Cutting.Section15MaintrOptionTwoNativeInventoryAccounting
public import Boltzmann.Molecule.Cutting.Section15MaintrUpCountsPreprocess
public import Boltzmann.Molecule.Cutting.Section15MaintrUpCountsComponentShapes
public import Boltzmann.Molecule.Cutting.Section15MaintrDnPreprocessCounts
public import Boltzmann.Molecule.Cutting.Section15MaintrDnComponentCountsActual

/-!
# Genuine earlier-time coverage at the MAINTRUP / MAINTRDN core entrance

Source: arXiv:2408.07818v3, Definition 15.9 Option 2(1)--(2) and the
earlier-output clause in Definition 9.4. The actual prefix tree sends
each removed original atom into an earlier leaf. Actual elementary
shapes supply nonfixed ports; true atomless residuals supply no atom.
The final fixed leaf cannot contain a removed original atom, by its
universal original reader identity. This uses arbitrary all-edge time
coordinates, not points in a possibly empty physical support.

Accounting permutations are used only to recover the shape of a given
literal leaf. The prior list is always the genuine interleaved native
prefix, never the grouped output/residual accounting order.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- A real native prefix with its actual surviving-state reader yields
earlier witnesses for every removed original atom. The leaf shape premise
is structural and is derived for the two concrete MAINTR prefixes below. -/
theorem section15Maintr_native_prefix_time_cover
    (source : MoleculeData) (sourceWF : source.WellFormed) (allC : source.IsCMolecule)
    (d : ℕ) {S : Finset source.incidence.Atom} {current : MoleculeData}
    (currentWF : current.WellFormed)
    (stateMap : (source.incidence.toyRefinementPiece S S).ToyCutIncidenceMap current.incidence)
    (reader : Definition73AllEdgeRealAssociatedVariables d source.incidence →
      Definition73AllEdgeRealAssociatedVariables d current.incidence)
    (hReader : ∀ (p : (source.incidence.toyRefinementPiece S S).Port)
      (z : Definition73AllEdgeRealAssociatedVariables d source.incidence),
      (reader z).1 (current.incidence.portEdge (stateMap.ports p)) =
        z.1 (source.incidence.portEdge (source.incidence.toyFreePortEquiv S p).val) ∧
      (reader z).2 (current.incidence.portAtom (stateMap.ports p)) =
        z.2 (source.incidence.portAtom (source.incidence.toyFreePortEquiv S p).val))
    (tree : Section15NativeCutTree source.incidence d ⟨source, id⟩)
    (prior : List (ToyCutReadOutput source.incidence d))
    (leaves : tree.leaves = prior ++ [⟨current, reader⟩])
    (shapes : ∀ output ∈ prior,
      output.1.incidence.PieceIsElementary Finset.univ Finset.univ ∨
        output.1.incidence.atomCount = 0) :
    source.incidence.Section15NativePriorTimeCover d prior S := by
  intro q absent
  obtain ⟨output, member, outputWF, outputC, atom, times⟩ :=
    tree.section15Maintr_atom_time_witness sourceWF allC q
  rw [leaves] at member
  rcases List.mem_append.mp member with earlier | final
  · rcases shapes output earlier with elementary | empty
    · have positive := section15_elementary_degree_positive elementary (Finset.mem_univ atom)
      obtain ⟨port, atAtom, form⟩ := section15_native_nonfixed_port_of_degree outputWF outputC atom positive
      exact ⟨output, earlier, port, form, fun z => by rw [atAtom]; exact times z⟩
    · have bound := atom.val.isLt
      exact False.elim (Nat.not_lt_zero _ (bound.trans_le (Nat.le_of_eq empty)))
  · have equal := List.mem_singleton.mp final
    subst output
    let original := source.incidence.toyFreeAtomEquiv S (stateMap.atoms.symm atom)
    have different : original.val ≠ q := by
      intro same
      exact absent (same ▸ original.property)
    let z : Definition73AllEdgeRealAssociatedVariables d source.incidence :=
      (fun _ => 0, fun a => if a = q then 0 else 1)
    have currentTime := source.incidence.section15_current_reader_atom S stateMap currentWF d
      reader hReader atom z
    have impossible : (1 : ℝ) = 0 := by
      have equality := currentTime.symm.trans (times z)
      simpa only [z, original, ite_eq_right different, ite_eq_left rfl, id_eq, ite_true] using equality
    norm_num at impossible

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)
  {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
  (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
  (marks : Finset data.incidence.Atom) (d : ℕ)

include full w

/-- Every genuine UP prefix leaf is an actual elementary output or an
actual atomless inner sweep remainder. This does not infer positive degree
from connectedness or from a component-count assertion. -/
theorem section15MaintrUpNativePrefix_elementary_or_atomless :
    ∀ output ∈ data.section15MaintrUpNativePrefix wf allC orientation A noTwo marks d,
      output.1.incidence.PieceIsElementary Finset.univ Finset.univ ∨
        output.1.incidence.atomCount = 0 := by
  have fields := data.section15MaintrUpPrefixReadLists_forget wf allC orientation A noTwo marks d
  have shapeFirst := data.section15MaintrPreprocess_actual_shapes_four_le wf allC orientation w full
  have shapeComponents := data.section15MaintrComponentStage_actual_shapes wf allC orientation noTwo marks full w
  intro output member
  have split := (data.section15MaintrUpNativePrefix_perm wf allC orientation A noTwo marks d).mem_iff.mp member
  rcases List.mem_append.mp split with emitted | residual
  · left
    have actual := List.mem_map_of_mem (f := Sigma.fst) emitted
    rw [fields.1] at actual
    change output.1 ∈ (data.section15MaintrPreprocessExecution wf allC orientation A).outputs ++
      (data.section15MaintrComponentStage wf allC orientation A noTwo marks).outputs at actual
    rcases List.mem_append.mp actual with first | component
    · exact (shapeFirst.1 output.1 first).1
    · exact (shapeComponents output.1 component).1
  · right
    have actual := List.mem_map_of_mem (f := Sigma.fst) residual
    rw [fields.2] at actual
    exact (data.section15MaintrComponentPrefix wf allC orientation A noTwo marks).sweepRemaindersAtomless _ actual

/-- The original-coordinate DN prefix has the same concrete elementary
or atomless dichotomy on its own actual interleaved UP residual leaves. -/
theorem section15MaintrDnNativePrefix_elementary_or_atomless :
    ∀ output ∈ data.section15MaintrDnNativePrefix wf allC orientation A noTwo marks d,
      output.1.incidence.PieceIsElementary Finset.univ Finset.univ ∨
        output.1.incidence.atomCount = 0 := by
  have fields := data.section15MaintrDnPrefixReadLists_forget wf allC orientation A noTwo marks d
  have shapeFirst := data.section15MaintrDnPreprocess_actual_shapes_four_le wf allC orientation w full
  have shapeComponents := data.section15MaintrDnComponentStage_actual_shapes wf allC orientation noTwo marks full w
  intro output member
  have split := (data.section15MaintrDnNativePrefix_perm wf allC orientation A noTwo marks d).mem_iff.mp member
  rcases List.mem_append.mp split with emitted | residual
  · left
    have actual := List.mem_map_of_mem (f := Sigma.fst) emitted
    rw [fields.1] at actual
    rcases List.mem_append.mp actual with first | component
    · exact (shapeFirst.1 output.1 first).1
    · exact (shapeComponents output.1 component).1
  · right
    have actual := List.mem_map_of_mem (f := Sigma.fst) residual
    rw [fields.2] at actual
    exact (data.section15MaintrDnComponentStage wf allC orientation A noTwo marks).sweepRemaindersAtomless _ actual

/-- The actual preprocessing/SELECT2/DOWN prefix constructs the complete
prior-time invariant at the same original UP core-input state. -/
theorem section15MaintrUpNativePrefix_prior_time_cover :
    data.incidence.Section15NativePriorTimeCover d
      (data.section15MaintrUpNativePrefix wf allC orientation A noTwo marks d)
      (data.section15MaintrComponentStage wf allC orientation A noTwo marks).finalState.remaining := by
  let state := (data.section15MaintrComponentStage wf allC orientation A noTwo marks).finalState
  let reader := data.section15MaintrWeakComponentReader wf allC orientation A noTwo marks d
  exact data.section15Maintr_native_prefix_time_cover wf allC d state.wellFormed state.stateMap
    reader.read reader.port (data.section15MaintrUpPrefixNativeTree wf allC orientation A noTwo marks d)
    (data.section15MaintrUpNativePrefix wf allC orientation A noTwo marks d)
    (data.section15MaintrUpPrefixNativeTree_leaves wf allC orientation A noTwo marks d)
    (data.section15MaintrUpNativePrefix_elementary_or_atomless wf allC orientation w full noTwo marks d)

/-- The actual original-coordinate preprocessing/SELECT2/UP prefix
constructs DN's earlier-time invariant without reversing trajectories. -/
theorem section15MaintrDnNativePrefix_prior_time_cover :
    data.incidence.Section15NativePriorTimeCover d
      (data.section15MaintrDnNativePrefix wf allC orientation A noTwo marks d)
      (data.section15MaintrDnComponentStage wf allC orientation A noTwo marks).finalState.remaining := by
  let state := (data.section15MaintrDnComponentStage wf allC orientation A noTwo marks).finalState
  let reader := data.section15MaintrDnComponentReader wf allC orientation A noTwo marks d
  exact data.section15Maintr_native_prefix_time_cover wf allC d state.wellFormed state.stateMap
    reader.read reader.port (data.section15MaintrDnPrefixNativeTree wf allC orientation A noTwo marks d)
    (data.section15MaintrDnNativePrefix wf allC orientation A noTwo marks d)
    (data.section15MaintrDnPrefixNativeTree_leaves wf allC orientation A noTwo marks d)
    (data.section15MaintrDnNativePrefix_elementary_or_atomless wf allC orientation w full noTwo marks d)

end
end Boltzmann.Molecule.MoleculeData
