module

public import Boltzmann.Molecule.Section14OriginalNearPorts
public import Boltzmann.Estimates.Prop1217ActualTallyTerminalOrder

/-!
# Recorded original chronology supplies the actual external position witness

Use the SAME original tally to locate the earlier port and current atom in
strictly ordered actual terminals. Existing literal port lifting and
contact readback then supply the earlier position hypothesis of the C/O
Three gain. No independently supplied terminal order is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualCutTreeRegularContact Section14TerminalWitnessReadback
noncomputable section

/-- Earlier recorded original ports provide the ordered actual-terminal
near-position witness for the SAME tally's Three estimate. -/
theorem section14_tally_earlier_near_port
    (data : MoleculeData) (wf : data.WellFormed) (T : data.incidence.proposition1217Tally)
    (i j : ℕ) (sa sb : Finset data.incidence.Atom × Finset data.incidence.Atom)
    (first : T.steps[i]? = some sa) (second : T.steps[j]? = some sb) (before : i < j)
    (old current : data.incidence.Atom) (inA : old ∈ sa.2) (inB : current ∈ sb.2)
    (oldPort : data.incidence.Port) (oldOwner : data.incidence.portAtom oldPort = old) :
    let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
    let terminal := terminalOfOriginalAtom tree current
    ∀ port : (terminalData tree terminal).incidence.Port,
      ∃ earlier : TerminalComponent tree,
        terminalEquivFin tree earlier < terminalEquivFin tree terminal ∧
        ∃ earlierPort : (terminalData tree earlier).incidence.Port,
          originalPort tree earlier earlierPort = oldPort ∧
          ∀ (d : ℕ) (epsilon : ℝ)
            (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
            (support : Set (Definition94Variables d data.incidence)),
            (∀ state ∈ support, ∀ atom,
              state ∈ (presentations atom).definition73RegularContactStateSet epsilon) →
            (GoodnessContext.mk epsilon support data.links data.layers).PositionsNear
              (data.incidence.portEdge (originalPort tree terminal port))
              (data.incidence.portEdge oldPort) →
            ∀ state ∈ support,
              let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
              let prior := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                (definition73RestrictStarPhase d data.incidence state.1, state.2) earlier
              ‖(value.1 ((terminalData tree terminal).incidence.portEdge port)).1 -
                (prior.1 ((terminalData tree earlier).incidence.portEdge earlierPort)).1‖ ≤
                  epsilon ^ (1 - initialLinkUpsilon d) := by
  intro tree terminal port
  apply terminal_earlier_near_port tree terminal port oldPort
  rw [oldOwner]
  exact q1217_actual_tally_native_terminal_order data wf T i j sa sb first second before old current inA inB

end
end Boltzmann.HardSphere
