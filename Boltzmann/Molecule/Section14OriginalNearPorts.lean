module

public import Boltzmann.Molecule.Section14TerminalPortLift
public import Boltzmann.Molecule.Section14TerminalPortPhase
public import Boltzmann.Molecule.ActualThreeOriginalAtomReadback
public import Boltzmann.Molecule.Cutting.Definition94

/-!
# Original near-position witnesses on the actual terminal support

Lift the original incident ports before choosing any phase state. The
existing regular-contact readback transports their near-position bound to
the actual terminal states. Internal distinct/nonserial conditions and an
earlier witness's actual terminal ownership are retained. These are the
port hypotheses of Section14C/OThreePortPositionGain, with the paper's
exact position threshold.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalWitnessReadback
open Classical RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualCutTreeRegularContact ActualThreeOriginalAtomReadback
noncomputable section

private theorem phase_from_original {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition94Variables d data.incidence)
    (contact : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (terminal : TerminalComponent tree) (p : (terminalData tree terminal).incidence.Port) :
    (terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
      (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal).1
        ((terminalData tree terminal).incidence.portEdge p) =
          state.1 (data.incidence.portEdge (originalPort tree terminal p)) := by
  have glue : definition73GlueFixedPhase d data.incidence
      (definition73RestrictFixedPhase d data.incidence state.1)
      (definition73RestrictStarPhase d data.incidence state.1) = state.1 :=
    congrArg Subtype.val
      ((definition73StarPhaseFixedFiberMeasurableEquiv d data.incidence
        (definition73RestrictFixedPhase d data.incidence state.1)).apply_symm_apply
          ⟨state.1, fun _ => rfl⟩)
  have regular : ∀ atom,
      (definition73GlueFixedPhase d data.incidence
        (definition73RestrictFixedPhase d data.incidence state.1)
        (definition73RestrictStarPhase d data.incidence state.1), state.2) ∈
          (presentations atom).definition73RegularContactStateSet epsilon := by
    simpa only [glue] using contact
  have read := terminal_port_phase tree d presentations epsilon
    (definition73RestrictFixedPhase d data.incidence state.1)
    (definition73RestrictStarPhase d data.incidence state.1, state.2) regular terminal p
  simpa only [glue] using read

/-- Original internal near-position ports produce admissible actual
terminal ports and the exact paper near bound on the SAME source support. -/
theorem terminal_internal_near_ports {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree)
    (atom : (terminalData tree terminal).incidence.Atom)
    (p q : data.incidence.Port)
    (ownerP : data.incidence.portAtom p = terminalAtomSigmaEquiv tree ⟨terminal, atom⟩)
    (ownerQ : data.incidence.portAtom q = terminalAtomSigmaEquiv tree ⟨terminal, atom⟩)
    (different : p ≠ q)
    (nonserial : data.incidence.atomKind (data.incidence.portAtom p) = .O →
      ¬ data.incidence.SerialPortsAt p q) :
    ∃ u v : (terminalData tree terminal).incidence.Port,
      (terminalData tree terminal).incidence.portAtom u = atom ∧
      (terminalData tree terminal).incidence.portAtom v = atom ∧ u ≠ v ∧
      ((terminalData tree terminal).incidence.atomKind atom = .O →
        ¬ (terminalData tree terminal).incidence.SerialPortsAt u v) ∧
      originalPort tree terminal u = p ∧ originalPort tree terminal v = q ∧
      ∀ (d : ℕ) (epsilon : ℝ)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (support : Set (Definition94Variables d data.incidence)),
        (∀ state ∈ support, ∀ atom,
          state ∈ (presentations atom).definition73RegularContactStateSet epsilon) →
        (GoodnessContext.mk epsilon support data.links data.layers).PositionsNear
          (data.incidence.portEdge p) (data.incidence.portEdge q) →
        ∀ state ∈ support,
          let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
            (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
          ‖(value.1 ((terminalData tree terminal).incidence.portEdge u)).1 -
            (value.1 ((terminalData tree terminal).incidence.portEdge v)).1‖ ≤
              epsilon ^ (1 - initialLinkUpsilon d) := by
  obtain ⟨u, uOwner, uRead⟩ := exists_terminal_port tree terminal atom p ownerP
  obtain ⟨v, vOwner, vRead⟩ := exists_terminal_port tree terminal atom q ownerQ
  refine ⟨u, v, uOwner, vOwner, ?_, ?_, uRead, vRead, ?_⟩
  · intro equal
    exact different (uRead.symm.trans ((congrArg (originalPort tree terminal) equal).trans vRead))
  · intro kind serial
    have originalKind : data.incidence.atomKind (data.incidence.portAtom p) = .O := by
      rw [ownerP, terminalAtomSigmaEquiv_kind]
      exact kind
    have oldSerial := terminal_serial_reflect tree terminal u v serial
    rw [uRead, vRead] at oldSerial
    exact nonserial originalKind oldSerial
  · intro d epsilon presentations support contacts near state member
    dsimp only
    rw [phase_from_original tree d presentations epsilon state (contacts state member),
      phase_from_original tree d presentations epsilon state (contacts state member), uRead, vRead]
    simpa only [nearThreshold, Real.rpow_eq_pow, dist_eq_norm] using near state member

/-- Every original earlier port has its actual terminal witness, and its
near-position relation to the current port retains the original support. -/
theorem terminal_earlier_near_port {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree)
    (current : (terminalData tree terminal).incidence.Port) (earlierPort : data.incidence.Port)
    (before : terminalEquivFin tree (terminalOfOriginalAtom tree (data.incidence.portAtom earlierPort)) <
      terminalEquivFin tree terminal) :
    ∃ earlier : TerminalComponent tree,
      terminalEquivFin tree earlier < terminalEquivFin tree terminal ∧
      ∃ port : (terminalData tree earlier).incidence.Port,
        originalPort tree earlier port = earlierPort ∧
        ∀ (d : ℕ) (epsilon : ℝ)
          (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
          (support : Set (Definition94Variables d data.incidence)),
          (∀ state ∈ support, ∀ atom,
            state ∈ (presentations atom).definition73RegularContactStateSet epsilon) →
          (GoodnessContext.mk epsilon support data.links data.layers).PositionsNear
            (data.incidence.portEdge (originalPort tree terminal current))
            (data.incidence.portEdge earlierPort) →
          ∀ state ∈ support,
            let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
              (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
            let prior := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
              (definition73RestrictStarPhase d data.incidence state.1, state.2) earlier
            ‖(value.1 ((terminalData tree terminal).incidence.portEdge current)).1 -
              (prior.1 ((terminalData tree earlier).incidence.portEdge port)).1‖ ≤
                epsilon ^ (1 - initialLinkUpsilon d) := by
  let located := (terminalAtomSigmaEquiv tree).symm (data.incidence.portAtom earlierPort)
  have owner : data.incidence.portAtom earlierPort = terminalAtomSigmaEquiv tree located :=
    ((terminalAtomSigmaEquiv tree).apply_symm_apply _).symm
  obtain ⟨port, _atAtom, decoded⟩ := exists_terminal_port tree located.1 located.2 earlierPort owner
  refine ⟨located.1, before, port, decoded, ?_⟩
  intro d epsilon presentations support contacts near state member
  dsimp only
  rw [phase_from_original tree d presentations epsilon state (contacts state member),
    phase_from_original tree d presentations epsilon state (contacts state member), decoded]
  simpa only [nearThreshold, Real.rpow_eq_pow, dist_eq_norm] using near state member

end
end Boltzmann.Molecule.Section14TerminalWitnessReadback
