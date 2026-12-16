module

public import Boltzmann.Molecule.Cutting.ToyCutMacro
public import Boltzmann.Molecule.Cutting.ToyCutOperationReader

/-!
# Common-source reader decoration of the existing actual cut executors

Every emitted molecule and the final remainder carry a literal composed
reader from the same source variable domain. Primitive reader steps are
exactly `toyCutOutputReader`; residual recursion follows the existing fixed
output, while macro refinement starts at the existing free output and saves
the outer fixed output. Forgetting all readers gives the original complete
output list and remainder, not merely their cardinalities.

The common source variable retains joint information. No independent support,
measure, factorization, or additional cut operation is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- An existing actual output accompanied by its reader from one fixed
source variable domain. -/
abbrev ToyCutReadOutput (source : RawIncidence) (d : ℕ) :=
  Σ output : MoleculeData,
    Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d output.incidence

namespace MoleculeData

noncomputable section

/-- Decorate the existing residual-cut execution with literal composed
readers. An empty list returns the supplied current molecule and reader. -/
def toyCutExecutionReaders (data : MoleculeData) (hdata : data.WellFormed)
    (pieces : List (Finset data.incidence.Atom)) (source : RawIncidence) (d : ℕ)
    (currentReader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    List (ToyCutReadOutput source d) × ToyCutReadOutput source d :=
  match pieces with
  | [] => ([], ⟨data, currentReader⟩)
  | A :: rest =>
      let remaining := data.toyCutOutput hdata A false
      let later := remaining.toyCutExecutionReaders
        (data.toyCutOutput_wellFormed hdata A false)
        (rest.map (data.toyCutRemainingSelection hdata A)) source d
        (data.toyCutOutputReader hdata A false d ∘ currentReader)
      (⟨data.toyCutOutput hdata A true,
          data.toyCutOutputReader hdata A true d ∘ currentReader⟩ :: later.1,
        later.2)
termination_by pieces.length
decreasing_by simp

/-- Forgetting the decoration recovers the full original output list in
its given order and the exact existing final fixed remainder. -/
theorem toyCutExecutionReaders_forget (data : MoleculeData) (hdata : data.WellFormed)
    (pieces : List (Finset data.incidence.Atom)) (source : RawIncidence) (d : ℕ)
    (currentReader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    ((data.toyCutExecutionReaders hdata pieces source d currentReader).1.map Sigma.fst,
      (data.toyCutExecutionReaders hdata pieces source d currentReader).2.1) =
      data.toyCutExecution hdata pieces := by
  cases pieces with
  | nil =>
      simp only [toyCutExecutionReaders, toyCutExecution, List.map_nil]
  | cons A rest =>
      have ih := (data.toyCutOutput hdata A false).toyCutExecutionReaders_forget
        (data.toyCutOutput_wellFormed hdata A false)
        (rest.map (data.toyCutRemainingSelection hdata A)) source d
        (data.toyCutOutputReader hdata A false d ∘ currentReader)
      have hiOutputs := congrArg (fun result : List MoleculeData × MoleculeData => result.1) ih
      have hiFinal := congrArg (fun result : List MoleculeData × MoleculeData => result.2) ih
      rw [toyCutExecutionReaders, toyCutExecution]
      simp only [List.map_cons]
      exact Prod.ext
        (congrArg (List.cons (data.toyCutOutput hdata A true)) hiOutputs) hiFinal
termination_by pieces.length
decreasing_by simp

/-- Decorate the same macro-first execution. The last internal output is
its actual fixed remainder; the outer fixed reader is saved separately. -/
def toyCutMacroExecutionReaders (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (internalCuts : List (Finset data.incidence.Atom))
    (source : RawIncidence) (d : ℕ)
    (currentReader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    List (ToyCutReadOutput source d) × ToyCutReadOutput source d :=
  let macroFree := data.toyCutOutput hdata A true
  let inner := macroFree.toyCutExecutionReaders
    (data.toyCutOutput_wellFormed hdata A true)
    (internalCuts.map (data.toyCutFreeSelection hdata A)) source d
    (data.toyCutOutputReader hdata A true d ∘ currentReader)
  (inner.1 ++ [inner.2],
    ⟨data.toyCutOutput hdata A false,
      data.toyCutOutputReader hdata A false d ∘ currentReader⟩)

/-- Removing the common-source readers gives exactly the existing macro
outputs and saved outer fixed remainder, preserving the last internal piece. -/
theorem toyCutMacroExecutionReaders_forget (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (internalCuts : List (Finset data.incidence.Atom))
    (source : RawIncidence) (d : ℕ)
    (currentReader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    ((data.toyCutMacroExecutionReaders hdata A internalCuts source d currentReader).1.map
        Sigma.fst,
      (data.toyCutMacroExecutionReaders hdata A internalCuts source d currentReader).2.1) =
      data.toyCutMacroExecution hdata A internalCuts := by
  have hi := (data.toyCutOutput hdata A true).toyCutExecutionReaders_forget
    (data.toyCutOutput_wellFormed hdata A true)
    (internalCuts.map (data.toyCutFreeSelection hdata A)) source d
    (data.toyCutOutputReader hdata A true d ∘ currentReader)
  have hiOutputs := congrArg (fun result : List MoleculeData × MoleculeData => result.1) hi
  have hiFinal := congrArg (fun result : List MoleculeData × MoleculeData => result.2) hi
  rw [toyCutMacroExecutionReaders, toyCutMacroExecution]
  simp only [List.map_append, List.map_cons, List.map_nil]
  refine Prod.ext ?_ rfl
  exact congrArg₂ List.append hiOutputs
    (congrArg (fun output : MoleculeData => [output]) hiFinal)

end
end MoleculeData
end Boltzmann.Molecule
