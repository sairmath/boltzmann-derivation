module

public import Boltzmann.Estimates.Section14ReferenceNearTerminal
public import Boltzmann.Molecule.Section14CausalNearEnvelope

/-!
# The actual near reference pair supplies the SAME word's selector

The actual reference chooses its Three terminal before the analytical
input. Its port and near location can then be consumed by the already
chosen normal/near source word, with that word's own singleton clock label
and unique fixed port. No second native source is selected or identified.
Consumer: actual near branches in the original Q word for14.28/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalTest
open Classical MeasureTheory HardSphere RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality ActualTerminalAtomPartition
open Section14TerminalWitnessReadback Section14CausalNearEnvelope
noncomputable section

private theorem on_support_one {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ) (terminal : TerminalComponent tree) (tau : PositiveLayerWidth)
    (centers : (terminalData tree terminal).incidence.Edge → Position d) (radius speed threshold : ℝ)
    (port : (terminalData tree terminal).incidence.Port) (location : NearLocation tree terminal)
    (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (lower : ∀ state, |q state| ≤ envelope tree d terminal tau centers radius speed threshold port location state)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) (nonzero : q state ≠ 0) :
    envelope tree d terminal tau centers radius speed threshold port location state = 1 := by
  have bound := lower state
  unfold envelope at bound ⊢
  split_ifs at bound ⊢
  · rfl
  · exact False.elim (nonzero (abs_eq_zero.mp (le_antisymm bound (abs_nonneg _))))

/-- The recorded near branch supplies the port conditions and majorant
for the SAME previously chosen terminal source word. -/
theorem exists_reference_near_word_selector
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
      let terminal := terminalOfOriginalAtom tree ref.creator
      let target := terminalData tree terminal
      let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
      target.incidence.PieceIsThree Finset.univ Finset.univ ∧ target.incidence.IsRegular ∧
      ∀ one : target.incidence.atomCount = 1,
        let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
        ∀ port : target.incidence.Port,
          target.incidence.portAtom port = atom →
          (∀ other : target.incidence.Port,
            target.incidence.edgeForm (target.incidence.portEdge other) = .nonemptyEnd .fixed ↔ other = port) →
        ∀ (d : ℕ) (epsilon : ℝ) (original : data.incidence.Definition73AtomBranchPresentationFamily)
          (tau : PositiveLayerWidth) (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
          (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
          (∀ state, |q state| ≤ 1) →
          (∀ state, q state ≠ 0 →
            let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
              (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
            value.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
              ∀ edge, ‖(value.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                ‖(value.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
          (∀ state, q state ≠ 0 → ∀ a,
            state ∈ (original a).definition73RegularContactStateSet epsilon) →
          (GoodnessContext.mk epsilon (Function.support q) data.links data.layers).PositionsNear
            (data.incidence.portEdge first.port) (data.incidence.portEdge second.port) →
        ∃ (selected : target.incidence.Port) (location : NearLocation tree terminal),
          target.incidence.portAtom selected = atom ∧
          (match location with
          | .inl other => target.incidence.portAtom other = atom ∧ selected ≠ other ∧
              (target.incidence.atomKind atom = .O → ¬ target.incidence.SerialPortsAt selected other)
          | .inr _ => selected ≠ port ∧
              (target.incidence.atomKind atom = .O → ¬ target.incidence.SerialPortsAt selected port)) ∧
          (∀ state, |q state| ≤ envelope tree d terminal tau centers (|Real.log epsilon| ^ Cx)
            (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d)) selected location state) ∧
          ∀ state, q state ≠ 0 → envelope tree d terminal tau centers (|Real.log epsilon| ^ Cx)
            (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d)) selected location state = 1 := by
  intro tree
  obtain ⟨ref, shape, nativeRegular, _labels, geometry⟩ :=
    section14_reference_near_terminal data wf regular blocks T start record shapes index first second notSame
  refine ⟨ref, shape, nativeRegular, ?_⟩
  intro one atom port owner uniqueFixed d epsilon original tau Cx Cv centers q bounded support contacts near
  have atomEq (a b : (terminalData tree (terminalOfOriginalAtom tree ref.creator)).incidence.Atom) : a = b := by
    obtain ⟨only, whole, _degree⟩ := shape
    exact (Finset.mem_singleton.mp (whole ▸ Finset.mem_univ a)).trans
      (Finset.mem_singleton.mp (whole ▸ Finset.mem_univ b)).symm
  have fixedPort : (terminalData tree (terminalOfOriginalAtom tree ref.creator)).incidence.portForm Finset.univ port =
      .nonemptyEnd .fixed :=
    ((terminalData tree (terminalOfOriginalAtom tree ref.creator)).incidence.portForm_univ port).trans
      ((uniqueFixed port).mpr rfl)
  rcases geometry d epsilon original (Function.support q) contacts near with
    ⟨p, r, pOwner, rOwner, different, nonserial, positions⟩ |
    ⟨p, pOwner, free, nonserial, earlier, before, earlierPort, positions⟩
  · refine ⟨p, Sum.inl r, pOwner.trans (atomEq _ atom),
      ⟨rOwner.trans (atomEq _ atom), different, ?_⟩, ?_⟩
    · intro isO
      exact nonserial ((congrArg (terminalData tree (terminalOfOriginalAtom tree ref.creator)).incidence.atomKind
        (atomEq _ atom)).trans isO)
    · have majorant : ∀ state, |q state| ≤ envelope tree d _ tau centers (|Real.log epsilon| ^ Cx)
          (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d)) p (Sum.inl r) state := by
        apply le_envelope tree d _ tau centers (|Real.log epsilon| ^ Cx)
          (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d)) p (Sum.inl r) q bounded
        · intro state nonzero
          simpa only [originalRead] using support state nonzero
        · intro state nonzero
          have member : state ∈ Function.support q := nonzero
          simpa only [originalRead, comparator] using positions state member
      exact ⟨majorant, on_support_one tree d _ tau centers _ _ _ p (Sum.inl r) q majorant⟩
  · have different : p ≠ port := fun same => free (same.symm ▸ fixedPort)
    let location : NearLocation tree (terminalOfOriginalAtom tree ref.creator) :=
      Sum.inr ⟨⟨earlier, before⟩, earlierPort⟩
    refine ⟨p, location, pOwner.trans (atomEq _ atom), ⟨different, ?_⟩, ?_⟩
    · intro isO
      exact nonserial port (owner.trans (pOwner.trans (atomEq _ atom)).symm) fixedPort
        ((congrArg (terminalData tree (terminalOfOriginalAtom tree ref.creator)).incidence.atomKind
          (pOwner.trans (atomEq _ atom))).trans isO)
    · have majorant : ∀ state, |q state| ≤ envelope tree d _ tau centers (|Real.log epsilon| ^ Cx)
          (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d)) p location state := by
        apply le_envelope tree d _ tau centers (|Real.log epsilon| ^ Cx)
          (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d)) p location q bounded
        · intro state nonzero
          simpa only [originalRead] using support state nonzero
        · intro state nonzero
          have member : state ∈ Function.support q := nonzero
          simpa only [originalRead, comparator, location] using positions state member
      exact ⟨majorant, on_support_one tree d _ tau centers _ _ _ p location q majorant⟩

end
end Boltzmann.Molecule.Section14TerminalTest
