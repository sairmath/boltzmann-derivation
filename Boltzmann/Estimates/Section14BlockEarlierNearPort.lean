module

public import Boltzmann.Molecule.Section14ReferenceTallyIndices
public import Boltzmann.Molecule.Section14OriginalNearPorts
public import Boltzmann.Estimates.Prop1217ActualTallyTerminalOrder

/-!
# A recorded near reference pair gives the actual ordered terminal positions

The original pair belongs to one of the SAME tally's concatenated blocks.
One common prefix offset preserves its strict order. Original port lifting
and contact readback then construct both native position witnesses. No
terminal order or native phase-alignment premise is supplied by the caller.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualCutTreeRegularContact Section14TerminalWitnessReadback
noncomputable section

/-- Earlier/later references of an actual recorded block produce the
ordered native port witnesses on the SAME original contact support. -/
theorem section14_block_earlier_near_port
    (data : MoleculeData) (wf : data.WellFormed) {n : ℕ}
    (blocks : Fin n → data.incidence.proposition1217Run)
    (tally : data.incidence.proposition1217Tally)
    (record : tally.steps = (List.ofFn fun i => (blocks i).steps).flatten)
    (index : Fin n) (early late : Section14FreeReference data.incidence (blocks index).steps)
    (before : early.before.length < late.before.length) :
    let tree := q1217ActualNativeCutSpine data wf (tally.steps.map Prod.snd)
    let current := terminalOfOriginalAtom tree late.creator
    let atom := ((terminalAtomSigmaEquiv tree).symm late.creator).2
    ∃ currentPort : (terminalData tree current).incidence.Port,
      (terminalData tree current).incidence.portAtom currentPort = atom ∧
      originalPort tree current currentPort = late.port ∧
      ∃ earlier : TerminalComponent tree,
        terminalEquivFin tree earlier < terminalEquivFin tree current ∧
        ∃ earlierPort : (terminalData tree earlier).incidence.Port,
          originalPort tree earlier earlierPort = early.port ∧
          ∀ (d : ℕ) (epsilon : ℝ)
            (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
            (support : Set (Definition94Variables d data.incidence)),
            (∀ state ∈ support, ∀ atom,
              state ∈ (presentations atom).definition73RegularContactStateSet epsilon) →
            (GoodnessContext.mk epsilon support data.links data.layers).PositionsNear
              (data.incidence.portEdge late.port) (data.incidence.portEdge early.port) →
            ∀ state ∈ support,
              let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                (definition73RestrictStarPhase d data.incidence state.1, state.2) current
              let prior := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                (definition73RestrictStarPhase d data.incidence state.1, state.2) earlier
              ‖(value.1 ((terminalData tree current).incidence.portEdge currentPort)).1 -
                (prior.1 ((terminalData tree earlier).incidence.portEdge earlierPort)).1‖ ≤
                  epsilon ^ (1 - initialLinkUpsilon d) := by
  intro tree current atom
  obtain ⟨offset, atIndex⟩ := section14_reference_tally_indices blocks tally record index
  have ordered := q1217_actual_tally_native_terminal_order data wf tally
    (offset + early.before.length) (offset + late.before.length)
    (early.remaining, {early.creator}) (late.remaining, {late.creator})
    (atIndex early) (atIndex late) (Nat.add_lt_add_left before offset)
    early.creator late.creator (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
  have owner : data.incidence.portAtom late.port = terminalAtomSigmaEquiv tree ⟨current, atom⟩ :=
    late.owner.trans ((terminalAtomSigmaEquiv tree).apply_symm_apply late.creator).symm
  obtain ⟨port, portOwner, decoded⟩ := exists_terminal_port tree current atom late.port owner
  have prior : terminalEquivFin tree (terminalOfOriginalAtom tree (data.incidence.portAtom early.port)) <
      terminalEquivFin tree current := by
    rw [early.owner]
    exact ordered
  obtain ⟨earlier, earlierBefore, earlierPort, earlierDecoded, position⟩ :=
    terminal_earlier_near_port tree current port early.port prior
  refine ⟨port, portOwner, decoded, earlier, earlierBefore, earlierPort, earlierDecoded, ?_⟩
  intro d epsilon presentations support contacts near
  apply position d epsilon presentations support contacts
  simpa only [decoded] using near

end
end Boltzmann.HardSphere
