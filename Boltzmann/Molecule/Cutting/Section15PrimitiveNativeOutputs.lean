module

public import Boltzmann.Molecule.Cutting.Section15NativeExecutionProvenance
public import Boltzmann.Molecule.Cutting.Section15PrimitiveSequence
public import Boltzmann.Molecule.Cutting.Section15TransFinalNoTwo
public import Boltzmann.Molecule.Section15NativeConnectivity

/-!
# Native outputs of the primitive first-cut branch

Source: Definition 9.4, Proposition 12.5 Choice 1 and Proposition 15.1.
The native connectedness assumption excludes original empty ends; it is
not replaced by atom-graph connectedness. That assumption also implies
the existing UP theorem's ov-connectedness by actual incidence paths.
The first free output and subsequent complete outputs have their literal
composed readers and original endpoint provenance. All retained residuals
remain on their actual carriers. Fullness and NoTwo remain explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical

def section15PrimitiveFirstNativeOutput (data : MoleculeData) (wf : data.WellFormed)
    (a b : data.incidence.Atom) (d : ℕ) : Section15NativeOutput data d :=
  ⟨⟨data.toyCutOutput wf {a, b} true, data.toyCutOutputReader wf {a, b} true d⟩,
    (Section15NativeReadOrigin.initial data d).cut wf {a, b} true⟩

def section15PrimitiveRemainderReaders (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (a b : data.incidence.Atom)
    (ops : List (RawIncidence.ToyMainAction data.incidence)) (d : ℕ) :=
  data.incidence.toyCutMainActionsReaders allC (Finset.univ \ {a, b})
    (data.toyCutOutput wf {a, b} false) (data.toyCutOutput_wellFormed wf {a, b} false)
    (data.section15PrimitiveRemainderMap wf allC a b) ops data.incidence d
    (data.toyCutOutputReader wf {a, b} false d)

theorem section15PrimitiveRemainderReaders_origins (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (a b : data.incidence.Atom)
    (ops : List (RawIncidence.ToyMainAction data.incidence)) (d : ℕ) :
    ∀ output ∈ (data.section15PrimitiveRemainderReaders wf allC a b ops d).1,
      Nonempty (Section15NativeReadOrigin data d output) :=
  (data.incidence.section15Native_main_origins allC (Finset.univ \ {a, b})
    (data.toyCutOutput wf {a, b} false) (data.toyCutOutput_wellFormed wf {a, b} false)
    (data.section15PrimitiveRemainderMap wf allC a b) ops data d
    (data.toyCutOutputReader wf {a, b} false d)
    ((Section15NativeReadOrigin.initial data d).cut wf {a, b} false)).1

/-- The first free pair followed by the SAME later actual output list.
No empty-edge deletion, surrogate molecule or output reordering occurs. -/
def section15PrimitiveNativeOutputs (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (a b : data.incidence.Atom)
    (ops : List (RawIncidence.ToyMainAction data.incidence)) (d : ℕ) :
    List (Section15NativeOutput data d) :=
  data.section15PrimitiveFirstNativeOutput wf a b d ::
    section15NativeDecorate (data.section15PrimitiveRemainderReaders wf allC a b ops d).1
      (data.section15PrimitiveRemainderReaders_origins wf allC a b ops d)

theorem section15PrimitiveNativeOutputs_forget (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (a b : data.incidence.Atom)
    (ops : List (RawIncidence.ToyMainAction data.incidence)) (d : ℕ) :
    (data.section15PrimitiveNativeOutputs wf allC a b ops d).map (fun output => output.1.1) =
      data.toyCutOutput wf {a, b} true ::
        (data.section15PrimitiveRemainderReplay wf allC a b ops).outputs := by
  have decorate := congrArg (List.map Sigma.fst)
    (section15NativeDecorate_forget (data.section15PrimitiveRemainderReaders wf allC a b ops d).1
      (data.section15PrimitiveRemainderReaders_origins wf allC a b ops d))
  have reader := congrArg (fun result : List MoleculeData × MoleculeData => result.1)
    (data.incidence.toyCutMainActionsReaders_forget allC (Finset.univ \ {a, b})
      (data.toyCutOutput wf {a, b} false) (data.toyCutOutput_wellFormed wf {a, b} false)
      (data.section15PrimitiveRemainderMap wf allC a b) ops data.incidence d
      (data.toyCutOutputReader wf {a, b} false d))
  rw [section15PrimitiveNativeOutputs, List.map_cons]
  apply congrArg (List.cons (data.toyCutOutput wf {a, b} true))
  calc
    _ = (data.section15PrimitiveRemainderReaders wf allC a b ops d).1.map Sigma.fst := by
      simpa only [List.map_map, Function.comp_def] using decorate
    _ = _ := reader

/-- The first actual good pair is a genuine unique native component once
the original source has true native connectedness. -/
theorem section15PrimitiveFirst_native (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (connected : Subsingleton data.incidence.MoleculeComponent)
    {a b : data.incidence.Atom} (parent : data.incidence.Parent a b) :
    Section15NativeCComponent (data.toyCutOutput wf {a, b} true) := by
  have noEmpty := data.incidence.section15_native_connected_no_empty
    wf.linePathWellFormed wf.atomsHaveTwoBottomPorts connected a
  have shape := data.section15Strong_actual_first_pair_fortyFour wf allC full (Or.inl parent)
  refine ⟨data.toyCutOutput_wellFormed wf {a, b} true,
    data.toyCutOutput_isCMolecule wf {a, b} true allC,
    data.toyCutOutput_noTwoOvSegments wf allC noTwo {a, b} true, ?_⟩
  exact (data.toyCutOutput wf {a, b} true).toy_wholeElementary_moleculeComponent_card
    (data.toyCutOutput_wellFormed wf {a, b} true)
    (data.toyCutOutput_isCMolecule wf {a, b} true allC)
    (data.toyCutOutput_emptyEndEdges wf {a, b} true noEmpty)
    (Or.inr (Or.inr (Or.inr (Or.inr shape))))

/-- Pointwise qualification of all actual decorated primitive outputs.
The first output's absence of empty ends is now DERIVED from native
connectedness; the later outputs use the frozen actual UP theorem. -/
theorem section15Primitive_exists_native_outputs (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (connected : Subsingleton data.incidence.MoleculeComponent)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    {a b : data.incidence.Atom}
    (primitive : data.incidence.Section15PrimitivePair data.layers a b)
    (strong : data.Section15StrongDegeneratePair wf d epsilon support a b) :
    ∃ ops : List (RawIncidence.ToyMainAction data.incidence),
      ops.foldl (fun S op => S \ op.atoms) (Finset.univ \ {a, b}) = ∅ ∧
      Section15NativeOutput.Good epsilon support []
        (data.section15PrimitiveFirstNativeOutput wf a b d) ∧
      (∀ output ∈ data.section15PrimitiveNativeOutputs wf allC a b ops d,
        Section15NativeCComponent output.1.1 ∧ ¬ Section15NativeOutput.Bad output) ∧
      (∀ output ∈ (data.section15PrimitiveNativeOutputs wf allC a b ops d).tail,
        output.1.1.incidence.PieceIsElementary Finset.univ Finset.univ ∧
        ¬ output.1.1.incidence.PieceIsFour Finset.univ Finset.univ ∧
        ¬ output.1.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
        ¬ output.1.1.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∧
      IsEmpty (data.section15PrimitiveRemainderReplay wf allC a b ops).remainder.incidence.MoleculeComponent := by
  have ovConnected := data.incidence.section15_native_connected_isOvConnected
    wf.linePathWellFormed wf.atomsHaveTwoBottomPorts connected
  obtain ⟨ops, exhausted, firstGood, later, noFour, residual⟩ :=
    data.section15Primitive_exists_actual_sequence wf allC full noTwo ovConnected d epsilon
      support primitive strong
  have firstNative := data.section15PrimitiveFirst_native wf allC full noTwo connected primitive.2.1
  have noEmpty := data.incidence.section15_native_connected_no_empty
    wf.linePathWellFormed wf.atomsHaveTwoBottomPorts connected a
  have kinds := data.incidence.toyCutMainActions_isCMolecule allC (Finset.univ \ {a, b})
    (data.toyCutOutput wf {a, b} false) (data.toyCutOutput_wellFormed wf {a, b} false)
    (data.section15PrimitiveRemainderMap wf allC a b) ops
  have pairs := data.incidence.section15CutMainActions_noTwo allC (Finset.univ \ {a, b})
    (data.toyCutOutput wf {a, b} false) (data.toyCutOutput_wellFormed wf {a, b} false)
    (data.section15PrimitiveRemainderMap wf allC a b) ops
    (data.toyCutOutput_noTwoOvSegments wf allC noTwo {a, b} false)
  have originalMember (output : Section15NativeOutput data d)
      (member : output ∈ data.section15PrimitiveNativeOutputs wf allC a b ops d) :
      output.1.1 ∈ data.toyCutOutput wf {a, b} true ::
        (data.section15PrimitiveRemainderReplay wf allC a b ops).outputs := by
    rw [← data.section15PrimitiveNativeOutputs_forget wf allC a b ops d]
    exact List.mem_map.mpr ⟨output, member, rfl⟩
  refine ⟨ops, exhausted, ⟨firstNative, Or.inr (Or.inr (Or.inr (Or.inl firstGood)))⟩,
    ?_, ?_, residual⟩
  · intro output member
    have recorded := originalMember output member
    have native : Section15NativeCComponent output.1.1 := by
      rcases List.mem_cons.mp recorded with first | member
      · exact first ▸ firstNative
      · exact ⟨(later output.1.1 member).1, kinds.1 output.1.1 member,
          pairs.1 output.1.1 member, (later output.1.1 member).2.2.2.2.2.2⟩
    have empty : output.1.1.incidence.emptyEndEdges = ∅ := by
      rcases List.mem_cons.mp recorded with first | member
      · exact first ▸ data.toyCutOutput_emptyEndEdges wf {a, b} true noEmpty
      · exact (later output.1.1 member).2.2.2.2.2.1
    refine ⟨native, ?_⟩
    rintro ⟨_, four | ⟨edge, _, form⟩⟩
    · exact noFour output.1.1 recorded four
    · have impossible := (output.1.1.incidence.mem_emptyEndEdges edge).mpr form
      rw [empty] at impossible
      exact Finset.notMem_empty edge impossible
  · intro output member
    have mapped : output.1.1 ∈ (data.section15PrimitiveRemainderReplay wf allC a b ops).outputs := by
      have forget := congrArg List.tail (data.section15PrimitiveNativeOutputs_forget wf allC a b ops d)
      simp only [List.tail_cons, ← List.map_tail] at forget
      rw [← forget]
      exact List.mem_map.mpr ⟨output, member, rfl⟩
    exact ⟨(later _ mapped).2.1, (later _ mapped).2.2.1,
      (later _ mapped).2.2.2.1, (later _ mapped).2.2.2.2.1⟩

end
end Boltzmann.Molecule.MoleculeData
