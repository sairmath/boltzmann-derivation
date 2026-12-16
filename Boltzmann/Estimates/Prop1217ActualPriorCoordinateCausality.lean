module

public import Boltzmann.Estimates.Prop1217ActualTallyTerminalOrder
public import Boltzmann.Estimates.Prop1217ActualTallyComponents
public import Boltzmann.Molecule.ActualThreeOriginalAtomReadback

/-!
# Original prior witness coordinates are fixed by the SAME actual prefix

Actual tally chronology locates an original earlier atom in a strictly
prior terminal. Prefix agreement fixes its integrated input and its causal
fixed tuple. Genuine original regular contact then reads back its original
clock and every owned-port phase. This is the exact parameter constancy
needed for the time and external-position events, not independence of
terminal measures or a native fixed-continuation source identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality ActualCutTreeRegularContact
open ActualTerminalLocalLaws ActualThreeOriginalAtomReadback

noncomputable section

private theorem prior_coordinates_of_prefix
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : ActualProfileCutTree.CutTree data wf) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (left right : Definition73RealAssociatedVariables d data.incidence)
    (contactLeft : ∀ atom,
      (definition73GlueFixedPhase d data.incidence fixed left.1, left.2) ∈
        (presentations atom).definition73RegularContactStateSet epsilon)
    (contactRight : ∀ atom,
      (definition73GlueFixedPhase d data.incidence fixed right.1, right.2) ∈
        (presentations atom).definition73RegularContactStateSet epsilon)
    (current : TerminalComponent tree)
    (agreement : ∀ earlier,
      terminalEquivFin tree earlier < terminalEquivFin tree current →
      terminalMeasurableEquiv tree d left earlier = terminalMeasurableEquiv tree d right earlier)
    (old : data.incidence.Atom)
    (before : terminalEquivFin tree (terminalOfOriginalAtom tree old) < terminalEquivFin tree current) :
    left.2 old = right.2 old ∧
      ∀ p : data.incidence.Port, data.incidence.portAtom p = old →
        definition73GlueFixedPhase d data.incidence fixed left.1 (data.incidence.portEdge p) =
          definition73GlueFixedPhase d data.incidence fixed right.1 (data.incidence.portEdge p) := by
  let located := (terminalAtomSigmaEquiv tree).symm old
  let terminal := located.1
  let atom := located.2
  have atomRead : terminalAtomSigmaEquiv tree ⟨terminal, atom⟩ = old :=
    (terminalAtomSigmaEquiv tree).apply_symm_apply old
  have prior : terminalEquivFin tree terminal < terminalEquivFin tree current := before
  have sameState : terminalState tree d fixed left terminal =
      terminalState tree d fixed right terminal := by
    dsimp only [terminalState]
    rw [terminalFixedParameters_eq_of_prefix tree d fixed
      (terminalMeasurableEquiv tree d left) (terminalMeasurableEquiv tree d right) terminal
      (fun earlier earlierBefore => agreement earlier (lt_trans earlierBefore prior)),
      agreement terminal prior]
  have readLeft := terminal_atom_readback_of_regular tree d presentations epsilon fixed left
    contactLeft terminal atom
  have readRight := terminal_atom_readback_of_regular tree d presentations epsilon fixed right
    contactRight terminal atom
  dsimp only at readLeft readRight
  have times := readLeft.2.1.symm.trans
    ((congrArg (fun state => state.2 atom) sameState).trans readRight.2.1)
  have incoming := readLeft.2.2.1.symm.trans
    ((congrArg (fun state =>
      (terminalPresentations tree presentations terminal atom).incomingPhasePair state.1)
      sameState).trans readRight.2.2.1)
  have outgoing := readLeft.2.2.2.symm.trans
    ((congrArg (fun state =>
      (terminalPresentations tree presentations terminal atom).outgoingPhasePair state.1)
      sameState).trans readRight.2.2.2)
  rw [atomRead] at times incoming outgoing
  refine ⟨times, ?_⟩
  intro p owner
  cases side : data.incidence.portSide p with
  | bottom =>
      have member := (data.incidence.mem_bottomPortsAt old p).mpr ⟨owner, side⟩
      rcases (presentations old).bottom_exhaustive p member with first | second
      · rw [first]
        exact congrArg Prod.fst incoming
      · rw [second]
        exact congrArg Prod.snd incoming
  | top =>
      have member := (data.incidence.mem_topPortsAt old p).mpr ⟨owner, side⟩
      rcases (presentations old).top_exhaustive p member with first | second
      · rw [first]
        exact congrArg Prod.fst outgoing
      · rw [second]
        exact congrArg Prod.snd outgoing

/-- Every earlier original witness clock and owned-port phase is constant
when the strictly earlier coordinates of THIS actual tally tree are fixed.
Both compared source states satisfy their genuine original contact equations. -/
private theorem tally_prior_coordinates_fixed
    (data : MoleculeData) (wf : data.WellFormed) (T : data.incidence.proposition1217Tally)
    (i j : ℕ) (sa sb : Finset data.incidence.Atom × Finset data.incidence.Atom)
    (first : T.steps[i]? = some sa) (second : T.steps[j]? = some sb) (before : i < j)
    (old current : data.incidence.Atom) (oldMember : old ∈ sa.2) (currentMember : current ∈ sb.2)
    (d : ℕ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (left right : Definition73RealAssociatedVariables d data.incidence)
    (contactLeft : ∀ atom,
      (definition73GlueFixedPhase d data.incidence fixed left.1, left.2) ∈
        (presentations atom).definition73RegularContactStateSet epsilon)
    (contactRight : ∀ atom,
      (definition73GlueFixedPhase d data.incidence fixed right.1, right.2) ∈
        (presentations atom).definition73RegularContactStateSet epsilon) :
    let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
    (∀ earlier,
      terminalEquivFin tree earlier < terminalEquivFin tree (terminalOfOriginalAtom tree current) →
      terminalMeasurableEquiv tree d left earlier = terminalMeasurableEquiv tree d right earlier) →
    left.2 old = right.2 old ∧
      ∀ p : data.incidence.Port, data.incidence.portAtom p = old →
        definition73GlueFixedPhase d data.incidence fixed left.1 (data.incidence.portEdge p) =
          definition73GlueFixedPhase d data.incidence fixed right.1 (data.incidence.portEdge p) := by
  intro tree agreement
  exact prior_coordinates_of_prefix tree d presentations epsilon fixed left right contactLeft contactRight
    (terminalOfOriginalAtom tree current) agreement old
    (q1217_actual_tally_native_terminal_order data wf T i j sa sb first second before
      old current oldMember currentMember)

/-- The original prior-witness predicate itself produces the actual
prefix dependency. Its earlier index is recovered from THIS tally's
recorded history, not supplied as a separate terminal-order certificate. -/
theorem q1217_actual_tally_prior_coordinates_fixed
    (data : MoleculeData) (wf : data.WellFormed) {d : ℕ}
    (D : data.incidence.SplittingData d) (T : data.incidence.proposition1217Tally)
    (j : ℕ) (sa : Finset data.incidence.Atom × Finset data.incidence.Atom)
    (atIndex : T.steps[j]? = some sa)
    (old current : data.incidence.Atom) (currentMember : current ∈ sa.2)
    (prior : data.incidence.PriorAtom (q1217_actual_tally_splittingData D T) sa.2 old)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (left right : Definition73RealAssociatedVariables d data.incidence)
    (contactLeft : ∀ atom,
      (definition73GlueFixedPhase d data.incidence fixed left.1, left.2) ∈
        (presentations atom).definition73RegularContactStateSet D.eps)
    (contactRight : ∀ atom,
      (definition73GlueFixedPhase d data.incidence fixed right.1, right.2) ∈
        (presentations atom).definition73RegularContactStateSet D.eps) :
    let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
    (∀ earlier,
      terminalEquivFin tree earlier < terminalEquivFin tree (terminalOfOriginalAtom tree current) →
      terminalMeasurableEquiv tree d left earlier = terminalMeasurableEquiv tree d right earlier) →
    left.2 old = right.2 old ∧
      ∀ p : data.incidence.Port, data.incidence.portAtom p = old →
        definition73GlueFixedPhase d data.incidence fixed left.1 (data.incidence.portEdge p) =
          definition73GlueFixedPhase d data.incidence fixed right.1 (data.incidence.portEdge p) := by
  obtain ⟨sb, inTake, oldMember⟩ := q1217_actual_prior_atom_step D T atIndex prior
  have member : sb ∈ T.steps := List.mem_of_mem_take inTake
  have before : T.steps.idxOf sb < j := (List.mem_take_iff_idxOf_lt member).mp inTake
  exact tally_prior_coordinates_fixed data wf T (T.steps.idxOf sb) j sb sa
    (List.getElem?_idxOf member) atIndex before old current oldMember currentMember
    d presentations D.eps fixed left right contactLeft contactRight

end

end Boltzmann.HardSphere
