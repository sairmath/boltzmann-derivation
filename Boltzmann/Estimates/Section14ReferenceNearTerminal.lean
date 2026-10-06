module

public import Boltzmann.Estimates.Section14TallyExternalPort
public import Boltzmann.Estimates.Section14BlockEarlierNearPort
public import Boltzmann.Molecule.Section14ReferenceNearFar

/-!
# The recorded near reference pair selects its actual gain terminal

The reference order chooses the terminal before the support or observable.
The same original pair then constructs either internal nonserial positions
or an admissible port near a strictly earlier actual terminal. Native Three
shape and all port exclusions are consequences of the SAME complete tally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualCutTreeRegularContact Section14TerminalWitnessReadback
noncomputable section

private theorem reference_not_fixed
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    {steps : List (Finset data.incidence.Atom × Finset data.incidence.Atom)}
    (ref : Section14FreeReference data.incidence steps) :
    data.incidence.portForm ref.remaining ref.port ≠ .nonemptyEnd .fixed := by
  intro fixed
  have member : ref.port ∈ data.incidence.fixedPiecePortsAt ref.remaining {ref.creator} ref.creator := by
    rw [data.incidence.fixedPiecePortsAt_eq wf.linePathWellFormed regular (Finset.mem_singleton_self _)]
    exact (data.incidence.mem_fixedPortsIn _ _ _).mpr ⟨ref.owner, fixed⟩
  have pieceFixed : ((CutComponent.remainderOf data.incidence ref.remaining).piece {ref.creator}).portForm ref.port =
      .nonemptyEnd .fixed := by
    rw [CutComponent.piece_remainderOf_portForm data.incidence wf.linePathWellFormed wf.parentAcyclic regular
      _ _ (by rw [ref.owner]; exact Finset.mem_singleton_self _)]
    exact ((data.incidence.mem_fixedPiecePortsAt _ _ _ _).mp member).2
  have impossible := ref.free.2.symm.trans pieceFixed
  cases impossible

/-- A literal reference pair chooses its actual Three terminal before the
analytic input. Original contact and the near branch then supply every
native position/order/port condition needed for its epsilon gain. -/
theorem section14_reference_near_terminal
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    {n : ℕ} (blocks : Fin n → data.incidence.proposition1217Run)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (record : T.steps = (List.ofFn fun i => (blocks i).steps).flatten)
    (shapes : ∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    (index : Fin n) (first second : Section14FreeReference data.incidence (blocks index).steps)
    (notSame : ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge first.port)
      (data.incidence.portEdge second.port)) :
    let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
    ∃ ref : Section14FreeReference data.incidence (blocks index).steps,
      let current := terminalOfOriginalAtom tree ref.creator
      let atom := ((terminalAtomSigmaEquiv tree).symm ref.creator).2
      let N := (terminalData tree current).incidence
      N.PieceIsThree Finset.univ Finset.univ ∧ N.IsRegular ∧
      (∀ a : N.Atom, terminalAtomSigmaEquiv tree ⟨current, a⟩ = ref.creator) ∧
      ∀ (d : ℕ) (epsilon : ℝ) (original : data.incidence.Definition73AtomBranchPresentationFamily)
        (support : Set (Definition94Variables d data.incidence)),
        (∀ state ∈ support, ∀ a, state ∈ (original a).definition73RegularContactStateSet epsilon) →
        (GoodnessContext.mk epsilon support data.links data.layers).PositionsNear
          (data.incidence.portEdge first.port) (data.incidence.portEdge second.port) →
        (∃ p r : N.Port, N.portAtom p = atom ∧ N.portAtom r = atom ∧ p ≠ r ∧
          (N.atomKind atom = .O → ¬ N.SerialPortsAt p r) ∧
          ∀ state ∈ support,
            let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
              (definition73RestrictStarPhase d data.incidence state.1, state.2) current
            ‖(value.1 (N.portEdge p)).1 - (value.1 (N.portEdge r)).1‖ ≤ epsilon ^ (1 - initialLinkUpsilon d)) ∨
        (∃ p : N.Port, N.portAtom p = atom ∧ N.portForm Finset.univ p ≠ .nonemptyEnd .fixed ∧
          (∀ f : N.Port, N.portAtom f = N.portAtom p → N.portForm Finset.univ f = .nonemptyEnd .fixed →
            N.atomKind (N.portAtom p) = .O → ¬ N.SerialPortsAt p f) ∧
          ∃ earlier : TerminalComponent tree, terminalEquivFin tree earlier < terminalEquivFin tree current ∧
          ∃ earlierPort : (terminalData tree earlier).incidence.Port,
          ∀ state ∈ support,
            let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
              (definition73RestrictStarPhase d data.incidence state.1, state.2) current
            let prior := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
              (definition73RestrictStarPhase d data.incidence state.1, state.2) earlier
            ‖(value.1 (N.portEdge p)).1 -
              (prior.1 ((terminalData tree earlier).incidence.portEdge earlierPort)).1‖ ≤
                epsilon ^ (1 - initialLinkUpsilon d)) := by
  intro tree
  obtain ⟨offset, atIndex⟩ := section14_reference_tally_indices blocks T record index
  have member (ref : Section14FreeReference data.incidence (blocks index).steps) :
      (ref.remaining, {ref.creator}) ∈ T.steps := List.mem_of_getElem? (atIndex ref)
  have actual (ref : Section14FreeReference data.incidence (blocks index).steps) :=
    section14_tally_three_terminal data wf regular T start shapes ref.remaining ref.creator (member ref) ref.three
  have legal (ref : Section14FreeReference data.incidence (blocks index).steps) (later : ref.before ≠ [])
      (p : (terminalData tree (terminalOfOriginalAtom tree ref.creator)).incidence.Port)
      (decoded : originalPort tree (terminalOfOriginalAtom tree ref.creator) p = ref.port) :
      let N := (terminalData tree (terminalOfOriginalAtom tree ref.creator)).incidence
      N.portForm Finset.univ p ≠ .nonemptyEnd .fixed ∧
        ∀ f : N.Port, N.portAtom f = N.portAtom p → N.portForm Finset.univ f = .nonemptyEnd .fixed →
          N.atomKind (N.portAtom p) = .O → ¬ N.SerialPortsAt p f := by
    apply section14_tally_external_port data wf regular T start shapes ref.remaining ref.creator (member ref) ref.three p
    · change data.incidence.portForm ref.remaining (originalPort tree (terminalOfOriginalAtom tree ref.creator) p) ≠ _
      rw [decoded]
      exact reference_not_fixed data wf regular ref
    · change ∀ f : data.incidence.Port,
        data.incidence.portAtom f = data.incidence.portAtom (originalPort tree (terminalOfOriginalAtom tree ref.creator) p) →
        data.incidence.portForm ref.remaining f = .nonemptyEnd .fixed →
        data.incidence.atomKind (data.incidence.portAtom (originalPort tree (terminalOfOriginalAtom tree ref.creator) p)) = .O →
          ¬ data.incidence.SerialPortsAt (originalPort tree (terminalOfOriginalAtom tree ref.creator) p) f
      rw [decoded, ref.owner]
      exact ref.later_nonserial later
  rcases lt_trichotomy first.before.length second.before.length with order | equal | order
  · refine ⟨second, (actual second).1, (actual second).2.1, (actual second).2.2, ?_⟩
    intro d epsilon original support contacts near
    obtain ⟨p, owner, decoded, earlier, before, earlierPort, _, position⟩ :=
      section14_block_earlier_near_port data wf blocks T record index first second order
    have admissible := legal second (fun empty => by simp only [empty, List.length_nil] at order; omega) p decoded
    exact Or.inr ⟨p, owner, admissible.1, admissible.2, earlier, before, earlierPort,
      position d epsilon original support contacts near.symm⟩
  · have one := atIndex first
    have two := atIndex second
    rw [equal] at one
    have same := Prod.mk.inj (Option.some.inj (one.symm.trans two))
    have creator : first.creator = second.creator := Finset.singleton_inj.mp same.2
    let current := terminalOfOriginalAtom tree first.creator
    let atom := ((terminalAtomSigmaEquiv tree).symm first.creator).2
    have read : terminalAtomSigmaEquiv tree ⟨current, atom⟩ = first.creator :=
      (terminalAtomSigmaEquiv tree).apply_symm_apply first.creator
    have ownerFirst : data.incidence.portAtom first.port = terminalAtomSigmaEquiv tree ⟨current, atom⟩ :=
      first.owner.trans read.symm
    have ownerSecond : data.incidence.portAtom second.port = terminalAtomSigmaEquiv tree ⟨current, atom⟩ :=
      second.owner.trans (creator.symm.trans read.symm)
    have different : first.port ≠ second.port := fun same =>
      notSame (same ▸ data.incidence.sameMaximalOvSegment_refl _)
    have nonserial : data.incidence.atomKind (data.incidence.portAtom first.port) = .O →
        ¬ data.incidence.SerialPortsAt first.port second.port :=
      fun isO serial => notSame (data.incidence.sameMaximalOvSegment_of_serialPortsAt isO serial)
    obtain ⟨p, r, pOwner, rOwner, differentNative, nonserialNative, _, _, position⟩ :=
      terminal_internal_near_ports tree current atom first.port second.port ownerFirst ownerSecond different nonserial
    refine ⟨first, (actual first).1, (actual first).2.1, (actual first).2.2, ?_⟩
    intro d epsilon original support contacts near
    exact Or.inl ⟨p, r, pOwner, rOwner, differentNative, nonserialNative,
      position d epsilon original support contacts near⟩
  · refine ⟨first, (actual first).1, (actual first).2.1, (actual first).2.2, ?_⟩
    intro d epsilon original support contacts near
    obtain ⟨p, owner, decoded, earlier, before, earlierPort, _, position⟩ :=
      section14_block_earlier_near_port data wf blocks T record index second first order
    have admissible := legal first (fun empty => by simp only [empty, List.length_nil] at order; omega) p decoded
    exact Or.inr ⟨p, owner, admissible.1, admissible.2, earlier, before, earlierPort,
      position d epsilon original support contacts near⟩

end
end Boltzmann.HardSphere
