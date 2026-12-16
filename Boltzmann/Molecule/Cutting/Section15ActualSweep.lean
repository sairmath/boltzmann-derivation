module

public import Boltzmann.Molecule.Cutting.ToyCutExecutionC
public import Boltzmann.Molecule.Cutting.ToyCutUpEncoding
public import Boltzmann.Molecule.Cutting.ToyCutDownEncoding

/-!
# Actual UP and DOWN sweeps used by Section 15

Locked source: arXiv:2408.07818v3, Definition 15.5(4) and
Definition 15.9, printed pages 182--184. The already proved Section 11--12
termination and actual-cut executor choose and execute a legal UP or DOWN
run. No new sweep algorithm or carrier enumeration is introduced.

This file establishes execution, well-formedness and literal final atom
carriers. It does not claim the no-fixed-end hypotheses, elementary shape,
goodness, or Section 15 numerical counts. In particular, an atomless
remainder is not silently discarded as if it had no empty edges or links.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Direction of the existing sweep, without changing the original atoms. -/
inductive Section15SweepDirection
  | up
  | down
  deriving DecidableEq

/-- An action list is the position-by-position encoding of a complete
legal existing sweep on this very molecule. -/
def Section15LegalSweep (M : RawIncidence) (direction : Section15SweepDirection)
    (ops : List (ToyMainAction M)) : Prop :=
  match direction with
  | .up => ∃ steps fin, M.ToyUpRun M.initialUpState steps fin ∧
      fin.remaining = ∅ ∧
      List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
        op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops
  | .down => ∃ steps fin, M.ToyDownRun M.toyReverse.initialUpState steps fin ∧
      fin.remaining = ∅ ∧
      List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
        op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops

/-- Construct a complete legal sweep and its exact surviving-carrier fold. -/
theorem section15_exists_legal_sweep (M : RawIncidence)
    (acyclic : M.ParentAcyclic) (direction : Section15SweepDirection) :
    ∃ ops, M.Section15LegalSweep direction ops ∧
      ops.foldl (fun S op => S \ op.atoms) Finset.univ = ∅ := by
  cases direction with
  | up =>
      obtain ⟨steps, fin, run, terminal⟩ := M.toyUp_exists_complete_run acyclic
      obtain ⟨ops, paired, _, folded⟩ := run.toyCut_exists_mainActions
      exact ⟨ops, ⟨steps, fin, run, terminal, paired⟩, folded.trans terminal⟩
  | down =>
      obtain ⟨steps, fin, run, terminal⟩ := M.toyDown_exists_complete_run acyclic
      obtain ⟨ops, paired, _, folded⟩ := ToyDownRun.toyCut_exists_mainActions M run
      exact ⟨ops, ⟨steps, fin, run, terminal, paired⟩, folded.trans terminal⟩

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- Choose only the existing legal sweep operations; the accompanying
specification proves both legality and exact exhaustion. -/
def section15SweepActions (data : MoleculeData) (wf : data.WellFormed)
    (direction : RawIncidence.Section15SweepDirection) :
    List (RawIncidence.ToyMainAction data.incidence) :=
  Classical.choose (data.incidence.section15_exists_legal_sweep wf.parentAcyclic direction)

theorem section15SweepActions_spec (data : MoleculeData) (wf : data.WellFormed)
    (direction : RawIncidence.Section15SweepDirection) :
    data.incidence.Section15LegalSweep direction (data.section15SweepActions wf direction) ∧
      (data.section15SweepActions wf direction).foldl
        (fun S op => S \ op.atoms) Finset.univ = ∅ :=
  Classical.choose_spec (data.incidence.section15_exists_legal_sweep wf.parentAcyclic direction)

/-- Execute the chosen sweep on the original complete input. The actual
final atom correspondence is to the empty original set. -/
def section15ActualSweep (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (direction : RawIncidence.Section15SweepDirection) :
    data.incidence.ToyCutMainResult ∅ :=
  (data.section15SweepActions_spec wf direction).2 ▸
    data.incidence.toyCutMainActions allC Finset.univ data wf
      data.incidence.toyCutInitialStateMap (data.section15SweepActions wf direction)

theorem section15ActualSweep_atomCount (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (direction : RawIncidence.Section15SweepDirection) :
    (data.section15ActualSweep wf allC direction).remainder.incidence.atomCount = 0 :=
  data.incidence.toyCutMainResult_atomCount_zero _

end
end Boltzmann.Molecule.MoleculeData
