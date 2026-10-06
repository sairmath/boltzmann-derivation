module

public import Boltzmann.Molecule.Cutting.Section15TransActual
public import Boltzmann.Molecule.Cutting.Section15TransInvariant
public import Boltzmann.Molecule.Cutting.Section15MacroSweeps

/-!
# Definition 15.5: actual TRANSDN execution through the terminal sweeps

Locked source: arXiv:2408.07818v3, printed page 182. The constructed
central run is replayed on the original complete molecule, then the actual
remaining upper part is cut as free and swept by UP, followed by DOWN on
the lower part. The original state correspondence is carried across all
these operations. No final-state or output well-formedness certificate is
an input. All atomless inner remainders remain explicitly recorded.

This proves execution and exhaustion, not Proposition 15.6's full output
shape and count statements. In particular no uniform goodness assumption
is added to close a missing physical argument.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- Replay one constructed complete central prefix, cut the nonempty upper
selection as free and apply UP, then apply DOWN directly to the saved
actual lower remainder, as in Definition 15.5(4). -/
def section15TransDnExecutionFromPrefix (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    {A Q : Finset data.incidence.Atom}
    (w : data.incidence.Section15TransversalWitness A)
    {fin : data.incidence.Section15TransState}
    {steps : List (data.incidence.Section15TransState × Finset data.incidence.Atom)}
    (run : data.incidence.Section15TransDnRun A Q
      data.incidence.section15InitialTransState steps fin)
    (centralEmpty : A ∩ fin.remaining = ∅) :
    data.incidence.Section15MacroSweepResult ∅ := by
  let first := data.section15TransDn_initial_actual_replay wf allC run
  let last := data.incidence.section15MacroSweeps allC fin.remaining
    first.remainder first.remainderWellFormed first.stateMap
    [(w.plus, .up)]
  let lower : data.incidence.Section15MacroSweepResult (fin.remaining ∩ w.minus) :=
    RawIncidence.section15TransDnFinalMacro_remaining w centralEmpty ▸ last
  let terminal := lower.finish allC .down
  exact
    { outputs := first.outputs ++ terminal.outputs
      sweepRemainders := terminal.sweepRemainders
      remainder := terminal.remainder
      outputsWellFormed := by
        intro output member
        rcases List.mem_append.mp member with member | member
        · exact first.outputsWellFormed output member
        · exact terminal.outputsWellFormed output member
      sweepRemaindersWellFormed := terminal.sweepRemaindersWellFormed
      sweepRemaindersAtomless := terminal.sweepRemaindersAtomless
      remainderWellFormed := terminal.remainderWellFormed
      stateMap := terminal.stateMap }

/-- Construct every central choice from the original full C-molecule and
run the actual final sweeps. The witnesses are the same central recorded
history and the same actual resulting complete molecules. This assertion
does not call the numerical Proposition 15.6 closed. -/
theorem section15TransDn_exists_complete_execution (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    {A : Finset data.incidence.Atom}
    (w : data.incidence.Section15TransversalWitness A)
    (full : data.incidence.IsFull) :
    ∃ steps fin,
      ∃ run : data.incidence.Section15TransDnPrefixRun orientation A
        data.incidence.section15InitialTransState steps fin,
      ∃ exhausted : A ∩ fin.remaining = ∅,
      steps.length ≤ 2 * data.incidence.atomCount + 1 ∧
      (data.section15TransDnExecutionFromPrefix wf allC w run exhausted).remainder.incidence.atomCount = 0 := by
  obtain ⟨steps, fin, run, exhausted, length, _, _⟩ :=
    RawIncidence.section15TransDn_exists_complete_prefix wf.linePathWellFormed
      wf.parentAcyclic allC wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
      orientation w full
  exact ⟨steps, fin, run, exhausted, length,
    (data.section15TransDnExecutionFromPrefix wf allC w run exhausted).remainder_atomCount⟩

end
end Boltzmann.Molecule.MoleculeData
