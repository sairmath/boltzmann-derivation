module

public import Boltzmann.Molecule.Cutting.Section15PrimitiveNativeOutputs
public import Boltzmann.Molecule.Cutting.Section15NativeCutOrder

/-!
# Complete primitive cut inventory, including its final residual

The literal binary cut tree proves the Definition 8.16 free-before-fixed
order. Every leaf retains the same actual data, common-source reader and
original endpoint provenance. In particular the final residual is not
deleted or identified merely by its atom count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical

/-- The actual final saved remainder with its original decoder. -/
def section15PrimitiveNativeResidual (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (a b : data.incidence.Atom)
    (ops : List (RawIncidence.ToyMainAction data.incidence)) (d : ℕ) :
    Section15NativeOutput data d :=
  ⟨(data.section15PrimitiveRemainderReaders wf allC a b ops d).2,
    Classical.choice ((data.incidence.section15Native_main_origins allC
      (Finset.univ \ {a, b}) (data.toyCutOutput wf {a, b} false)
      (data.toyCutOutput_wellFormed wf {a, b} false)
      (data.section15PrimitiveRemainderMap wf allC a b) ops data d
      (data.toyCutOutputReader wf {a, b} false d)
      ((Section15NativeReadOrigin.initial data d).cut wf {a, b} false)).2)⟩

theorem section15PrimitiveNativeResidual_forget (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (a b : data.incidence.Atom)
    (ops : List (RawIncidence.ToyMainAction data.incidence)) (d : ℕ) :
    (data.section15PrimitiveNativeResidual wf allC a b ops d).1.1 =
      (data.section15PrimitiveRemainderReplay wf allC a b ops).remainder :=
  congrArg (fun result : List MoleculeData × MoleculeData => result.2)
    (data.incidence.toyCutMainActionsReaders_forget allC (Finset.univ \ {a, b})
      (data.toyCutOutput wf {a, b} false) (data.toyCutOutput_wellFormed wf {a, b} false)
      (data.section15PrimitiveRemainderMap wf allC a b) ops data.incidence d
      (data.toyCutOutputReader wf {a, b} false d))

/-- All leaves, retaining the actual final residual as the last leaf. -/
def section15PrimitiveNativeCompleteOutputs (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (a b : data.incidence.Atom)
    (ops : List (RawIncidence.ToyMainAction data.incidence)) (d : ℕ) :
    List (Section15NativeOutput data d) :=
  data.section15PrimitiveNativeOutputs wf allC a b ops d ++
    [data.section15PrimitiveNativeResidual wf allC a b ops d]

theorem section15PrimitiveNativeCompleteOutputs_forget (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (a b : data.incidence.Atom)
    (ops : List (RawIncidence.ToyMainAction data.incidence)) (d : ℕ) :
    (data.section15PrimitiveNativeCompleteOutputs wf allC a b ops d).map
        (fun output => output.1.1) =
      (data.toyCutOutput wf {a, b} true ::
        (data.section15PrimitiveRemainderReplay wf allC a b ops).outputs) ++
          [(data.section15PrimitiveRemainderReplay wf allC a b ops).remainder] := by
  rw [section15PrimitiveNativeCompleteOutputs, List.map_append,
    section15PrimitiveNativeOutputs_forget, List.map_singleton,
    section15PrimitiveNativeResidual_forget]

/-- Exact actual cut tree of the first primitive pair and subsequent UP
main actions. The first free pair is a leaf, not a surrogate graph. -/
def section15PrimitiveNativeTree (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (a b : data.incidence.Atom)
    (ops : List (RawIncidence.ToyMainAction data.incidence)) (d : ℕ) :
    Section15NativeCutTree data.incidence d ⟨data, id⟩ :=
  .cut wf {a, b} (.leaf _)
    (data.incidence.section15NativeMainTree allC (Finset.univ \ {a, b})
      (data.toyCutOutput wf {a, b} false) (data.toyCutOutput_wellFormed wf {a, b} false)
      (data.section15PrimitiveRemainderMap wf allC a b) ops data.incidence d
      (data.toyCutOutputReader wf {a, b} false d))

/-- All actual common-source readers, including the final residual, agree
with the leaves of the genuine free-before-fixed cut tree. Components of
one leaf are never arbitrarily linearized as earlier siblings. -/
theorem section15PrimitiveNativeTree_leaves (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (a b : data.incidence.Atom)
    (ops : List (RawIncidence.ToyMainAction data.incidence)) (d : ℕ) :
    (data.section15PrimitiveNativeTree wf allC a b ops d).leaves =
      (data.section15PrimitiveNativeCompleteOutputs wf allC a b ops d).map Sigma.fst := by
  rw [section15PrimitiveNativeTree, Section15NativeCutTree.leaves,
    Section15NativeCutTree.leaves]
  erw [RawIncidence.section15NativeMainTree_leaves]
  rw [section15PrimitiveNativeCompleteOutputs, List.map_append,
    section15PrimitiveNativeOutputs, List.map_cons, section15NativeDecorate_forget]
  rfl

end
end Boltzmann.Molecule.MoleculeData
