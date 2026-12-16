module

public import Boltzmann.Molecule.Cutting.ToyCutExecution
public import Boltzmann.Molecule.Cutting.ToyMain

/-!
# Actual macro-first cuts with internal free-branch refinement

Definition 11.4 first cuts out the macro, then refines its free output.
The fixed macro remainder is saved for the next outer action. The final
internal piece is the actual fixed remainder of the internal cuts, not
an additional free cut. Thus a singleton refinement performs no inner cut.

This constructs the operation and its well-formed outputs. The separate
Model I correctness bridge must still prove that each chosen output has
the shape and goodness specified by the legal original action.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Pull an original internal cut set into the actual free macro carrier. -/
def toyCutFreeSelection (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) :
    Finset (data.toyCutOutput hdata A true).incidence.Atom :=
  Finset.univ.filter fun a => (data.toyCutOutputAtoms hdata A true a).1 ∈ B

@[simp] theorem mem_toyCutFreeSelection (data : MoleculeData)
    (hdata : data.WellFormed) (A B : Finset data.incidence.Atom)
    (a : (data.toyCutOutput hdata A true).incidence.Atom) :
    a ∈ data.toyCutFreeSelection hdata A B ↔
      (data.toyCutOutputAtoms hdata A true a).1 ∈ B := by
  simp [toyCutFreeSelection]

/-- First free the macro, then cut only within its free branch. Internal
free outputs precede their final fixed remainder; the outer fixed output
is returned separately and is never used by the internal cuts. -/
def toyCutMacroExecution (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (internalCuts : List (Finset data.incidence.Atom)) :
    List MoleculeData × MoleculeData :=
  let macroFree := data.toyCutOutput hdata A true
  let inner := macroFree.toyCutExecution (data.toyCutOutput_wellFormed hdata A true)
    (internalCuts.map (data.toyCutFreeSelection hdata A))
  (inner.1 ++ [inner.2], data.toyCutOutput hdata A false)

theorem toyCutMacroExecution_wellFormed (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (internalCuts : List (Finset data.incidence.Atom)) :
    (∀ output ∈ (data.toyCutMacroExecution hdata A internalCuts).1, output.WellFormed) ∧
      (data.toyCutMacroExecution hdata A internalCuts).2.WellFormed := by
  have hi := (data.toyCutOutput hdata A true).toyCutExecution_wellFormed
    (data.toyCutOutput_wellFormed hdata A true)
    (internalCuts.map (data.toyCutFreeSelection hdata A))
  refine ⟨?_, data.toyCutOutput_wellFormed hdata A false⟩
  intro output hm
  simp only [toyCutMacroExecution, List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | rfl
  · exact hi.1 output hm
  · exact hi.2

/-- With no internal cut, the macro is already the emitted free molecule. -/
theorem toyCutMacroExecution_nil (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) :
    data.toyCutMacroExecution hdata A [] =
      ([data.toyCutOutput hdata A true], data.toyCutOutput hdata A false) := by
  simp only [toyCutMacroExecution, List.map_nil, toyCutExecution, List.nil_append]

/-- A binary refinement cuts the first selected piece in the actual free
macro. Its actual fixed remainder is the second piece, without a further cut. -/
theorem toyCutMacroExecution_singleton (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) :
    data.toyCutMacroExecution hdata A [B] =
      ([(data.toyCutOutput hdata A true).toyCutOutput
          (data.toyCutOutput_wellFormed hdata A true)
          (data.toyCutFreeSelection hdata A B) true,
        (data.toyCutOutput hdata A true).toyCutOutput
          (data.toyCutOutput_wellFormed hdata A true)
          (data.toyCutFreeSelection hdata A B) false],
        data.toyCutOutput hdata A false) := by
  simp only [toyCutMacroExecution, List.map_cons, List.map_nil, toyCutExecution,
    List.cons_append, List.nil_append]

/-- The number of branch outputs records the actual internal cuts and
last fixed remainder. It is not a shape-specific Model I count. -/
theorem toyCutMacroExecution_length (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (internalCuts : List (Finset data.incidence.Atom)) :
    (data.toyCutMacroExecution hdata A internalCuts).1.length = internalCuts.length + 1 := by
  simp only [toyCutMacroExecution, List.length_append, toyCutExecution_length,
    List.length_map, List.length_cons, List.length_nil, Nat.zero_add]

/-- Realize an action's actual macro-first operation order. Bookkeeping
performs no cut. For an atom action the last listed refinement piece is
left as the internal fixed remainder, as in Definition 11.4. -/
def toyMainActionCutExecution (data : MoleculeData) (hdata : data.WellFormed)
    (op : RawIncidence.ToyMainAction data.incidence) : List MoleculeData × MoleculeData :=
  match op with
  | .bookkeeping => ([], data)
  | _ => data.toyCutMacroExecution hdata op.atoms op.refinement.dropLast

theorem toyMainActionCutExecution_wellFormed (data : MoleculeData)
    (hdata : data.WellFormed) (op : RawIncidence.ToyMainAction data.incidence) :
    (∀ output ∈ (data.toyMainActionCutExecution hdata op).1, output.WellFormed) ∧
      (data.toyMainActionCutExecution hdata op).2.WellFormed := by
  cases op with
  | bookkeeping => exact ⟨by simp [toyMainActionCutExecution], hdata⟩
  | upperSingle n => exact data.toyCutMacroExecution_wellFormed hdata _ _
  | upperPair n m => exact data.toyCutMacroExecution_wellFormed hdata _ _
  | upperSplitPair n m => exact data.toyCutMacroExecution_wellFormed hdata _ _
  | lowerGreedy op => exact data.toyCutMacroExecution_wellFormed hdata _ _
  | lowerSingle n => exact data.toyCutMacroExecution_wellFormed hdata _ _

end
end Boltzmann.Molecule.MoleculeData
