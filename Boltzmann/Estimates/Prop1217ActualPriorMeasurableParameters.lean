module

public import Boltzmann.Estimates.Prop1217ActualPriorCoordinateCausality
public import Boltzmann.Molecule.Definition818ActualTerminalBoundaryMeasurability

/-!
# Measurable original prior parameters from the actual terminal prefix

The earlier terminal state is reconstructed from its actual causal fixed
reader and strictly earlier integrated coordinates. Later coordinates are
filled with zero only in this coordinate evaluation; prefix causality proves
that they are never read. No zero measure or off-support contact is used.
Genuine contact reads the original ordered port phases from this state.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality ActualTerminalBoundaryMeasurability
open ActualCutTreeRegularContact ActualTerminalLocalLaws ActualThreeOriginalAtomReadback

noncomputable section

private def fillPrefix {data : MoleculeData} {wf : data.WellFormed}
    (tree : ActualProfileCutTree.CutTree data wf) (d : ℕ) (current : TerminalComponent tree)
    (input : (earlier : {t : TerminalComponent tree // terminalEquivFin tree t < terminalEquivFin tree current}) →
      Definition73RealAssociatedVariables d (terminalData tree earlier.val).incidence) :
    (t : TerminalComponent tree) → Definition73RealAssociatedVariables d (terminalData tree t).incidence :=
  fun t => if before : terminalEquivFin tree t < terminalEquivFin tree current then input ⟨t, before⟩ else 0

private theorem measurable_fillPrefix {data : MoleculeData} {wf : data.WellFormed}
    (tree : ActualProfileCutTree.CutTree data wf) (d : ℕ) (current : TerminalComponent tree) :
    Measurable (fillPrefix tree d current) := by
  apply Measurable.of_eval
  intro t
  by_cases before : terminalEquivFin tree t < terminalEquivFin tree current
  · simpa only [fillPrefix, dite_eq_left before] using
      (measurable_pi_apply (⟨t, before⟩ : {t : TerminalComponent tree //
        terminalEquivFin tree t < terminalEquivFin tree current}))
  · simpa only [fillPrefix, dite_eq_right before] using
      (measurable_const : Measurable (fun _ :
        (earlier : {t : TerminalComponent tree // terminalEquivFin tree t < terminalEquivFin tree current}) →
          Definition73RealAssociatedVariables d (terminalData tree earlier.val).incidence =>
        (0 : Definition73RealAssociatedVariables d (terminalData tree t).incidence)))

private theorem prior_measurable_readers
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : ActualProfileCutTree.CutTree data wf) (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (current : TerminalComponent tree) (old : data.incidence.Atom)
    (before : terminalEquivFin tree (terminalOfOriginalAtom tree old) < terminalEquivFin tree current) :
    let Prefix := (earlier : {t : TerminalComponent tree //
      terminalEquivFin tree t < terminalEquivFin tree current}) →
        Definition73RealAssociatedVariables d (terminalData tree earlier.val).incidence
    ∃ (timeReader : Definition73FixedPhaseConfiguration d data.incidence × Prefix → ℝ)
      (phaseReader : Definition73FixedPhaseConfiguration d data.incidence × Prefix →
        {p : data.incidence.Port // data.incidence.portAtom p = old} → PhasePoint d),
      Measurable timeReader ∧ Measurable phaseReader ∧
      ∀ (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (input : Definition73RealAssociatedVariables d data.incidence),
        (∀ atom, (definition73GlueFixedPhase d data.incidence fixed input.1, input.2) ∈
          (presentations atom).definition73RegularContactStateSet epsilon) →
        timeReader (fixed, fun earlier => terminalMeasurableEquiv tree d input earlier.val) = input.2 old ∧
        ∀ p : {p : data.incidence.Port // data.incidence.portAtom p = old},
          phaseReader (fixed, fun earlier => terminalMeasurableEquiv tree d input earlier.val) p =
            definition73GlueFixedPhase d data.incidence fixed input.1 (data.incidence.portEdge p.val) := by
  intro Prefix
  let located := (terminalAtomSigmaEquiv tree).symm old
  let terminal := located.1
  let atom := located.2
  let N := (terminalData tree terminal).incidence
  let Parameter := Definition73FixedPhaseConfiguration d data.incidence × Prefix
  have atomRead : terminalAtomSigmaEquiv tree ⟨terminal, atom⟩ = old :=
    (terminalAtomSigmaEquiv tree).apply_symm_apply old
  have prior : terminalEquivFin tree terminal < terminalEquivFin tree current := before
  let stateReader (z : Parameter) : Definition73AllEdgeRealAssociatedVariables d N :=
    (definition73GlueFixedPhase d N
      (terminalFixedParameters tree d z.1 (fillPrefix tree d current z.2) terminal)
      (fillPrefix tree d current z.2 terminal).1,
      (fillPrefix tree d current z.2 terminal).2)
  have inputMeasurable : Measurable (fun z : Parameter => fillPrefix tree d current z.2 terminal) :=
    (measurable_pi_apply terminal).comp ((measurable_fillPrefix tree d current).comp measurable_snd)
  have fixedMeasurable : Measurable (fun z : Parameter =>
      terminalFixedParameters tree d z.1 (fillPrefix tree d current z.2) terminal) :=
    (measurable_terminalFixedParameters_apply tree d terminal).comp
      (measurable_fst.prodMk ((measurable_fillPrefix tree d current).comp measurable_snd))
  have measurableState : Measurable stateReader :=
    ((definition73StarFixedPhaseMeasurableEquiv d N).measurable.comp
      (inputMeasurable.fst.prodMk fixedMeasurable)).prodMk inputMeasurable.snd
  have stateRead (fixed : Definition73FixedPhaseConfiguration d data.incidence)
      (input : Definition73RealAssociatedVariables d data.incidence) :
      stateReader (fixed, fun earlier => terminalMeasurableEquiv tree d input earlier.val) =
        terminalState tree d fixed input terminal := by
    have equalFixed := terminalFixedParameters_eq_of_prefix tree d fixed
      (fillPrefix tree d current (fun earlier => terminalMeasurableEquiv tree d input earlier.val))
      (terminalMeasurableEquiv tree d input) terminal
      (fun earlier earlierBefore => by simp only [fillPrefix, dite_eq_left (lt_trans earlierBefore prior)])
    dsimp only [stateReader, terminalState]
    rw [equalFixed]
    simp only [fillPrefix, dite_eq_left prior, N]
  let targetPresentation := terminalPresentations tree presentations terminal atom
  have portRead (p : {p : data.incidence.Port // data.incidence.portAtom p = old}) :
      ∃ q : N.Port, ∀ (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (input : Definition73RealAssociatedVariables d data.incidence),
        (∀ a, (definition73GlueFixedPhase d data.incidence fixed input.1, input.2) ∈
          (presentations a).definition73RegularContactStateSet epsilon) →
        (terminalState tree d fixed input terminal).1 (N.portEdge q) =
          definition73GlueFixedPhase d data.incidence fixed input.1 (data.incidence.portEdge p.val) := by
    have incoming (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (input : Definition73RealAssociatedVariables d data.incidence)
        (contact : ∀ a, (definition73GlueFixedPhase d data.incidence fixed input.1, input.2) ∈
          (presentations a).definition73RegularContactStateSet epsilon) :
        targetPresentation.incomingPhasePair (terminalState tree d fixed input terminal).1 =
          (presentations old).incomingPhasePair (definition73GlueFixedPhase d data.incidence fixed input.1) := by
      have read := (terminal_atom_readback_of_regular tree d presentations epsilon fixed input
        contact terminal atom).2.2.1
      rwa [atomRead] at read
    have outgoing (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (input : Definition73RealAssociatedVariables d data.incidence)
        (contact : ∀ a, (definition73GlueFixedPhase d data.incidence fixed input.1, input.2) ∈
          (presentations a).definition73RegularContactStateSet epsilon) :
        targetPresentation.outgoingPhasePair (terminalState tree d fixed input terminal).1 =
          (presentations old).outgoingPhasePair (definition73GlueFixedPhase d data.incidence fixed input.1) := by
      have read := (terminal_atom_readback_of_regular tree d presentations epsilon fixed input
        contact terminal atom).2.2.2
      rwa [atomRead] at read
    cases side : data.incidence.portSide p.val with
    | bottom =>
        have member := (data.incidence.mem_bottomPortsAt old p.val).mpr ⟨p.property, side⟩
        rcases (presentations old).bottom_exhaustive p.val member with first | second
        · refine ⟨targetPresentation.bottomFirst, ?_⟩
          intro epsilon fixed input contact
          rw [first]
          exact congrArg Prod.fst (incoming epsilon fixed input contact)
        · refine ⟨targetPresentation.bottomSecond, ?_⟩
          intro epsilon fixed input contact
          rw [second]
          exact congrArg Prod.snd (incoming epsilon fixed input contact)
    | top =>
        have member := (data.incidence.mem_topPortsAt old p.val).mpr ⟨p.property, side⟩
        rcases (presentations old).top_exhaustive p.val member with first | second
        · refine ⟨targetPresentation.topFirst, ?_⟩
          intro epsilon fixed input contact
          rw [first]
          exact congrArg Prod.fst (outgoing epsilon fixed input contact)
        · refine ⟨targetPresentation.topSecond, ?_⟩
          intro epsilon fixed input contact
          rw [second]
          exact congrArg Prod.snd (outgoing epsilon fixed input contact)
  let timeReader : Parameter → ℝ := fun z => (stateReader z).2 atom
  let phaseReader : Parameter → {p : data.incidence.Port // data.incidence.portAtom p = old} → PhasePoint d :=
    fun z p => (stateReader z).1 (N.portEdge (portRead p).choose)
  refine ⟨timeReader, phaseReader, (measurable_pi_apply atom).comp measurableState.snd, ?_, ?_⟩
  · apply Measurable.of_eval
    intro p
    exact (measurable_pi_apply (N.portEdge (portRead p).choose)).comp measurableState.fst
  · intro epsilon fixed input contact
    constructor
    · dsimp only [timeReader]
      rw [stateRead]
      have read := (terminal_atom_readback_of_regular tree d presentations epsilon fixed input
        contact terminal atom).2.1
      rwa [atomRead] at read
    · intro p
      dsimp only [phaseReader]
      rw [stateRead]
      exact (portRead p).choose_spec epsilon fixed input contact

/-- Produce jointly measurable actual prefix parameters for the original
prior witness, using its SAME generated tally history. The readers are
chosen before epsilon and before any supported source input. -/
theorem q1217_actual_tally_prior_measurable_parameters
    (data : MoleculeData) (wf : data.WellFormed) {d : ℕ}
    (D : data.incidence.SplittingData d) (T : data.incidence.proposition1217Tally)
    (j : ℕ) (sa : Finset data.incidence.Atom × Finset data.incidence.Atom)
    (atIndex : T.steps[j]? = some sa)
    (old current : data.incidence.Atom) (currentMember : current ∈ sa.2)
    (prior : data.incidence.PriorAtom (q1217_actual_tally_splittingData D T) sa.2 old)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
    let terminal := terminalOfOriginalAtom tree current
    let Prefix := (earlier : {t : TerminalComponent tree //
      terminalEquivFin tree t < terminalEquivFin tree terminal}) →
        Definition73RealAssociatedVariables d (terminalData tree earlier.val).incidence
    ∃ (timeReader : Definition73FixedPhaseConfiguration d data.incidence × Prefix → ℝ)
      (phaseReader : Definition73FixedPhaseConfiguration d data.incidence × Prefix →
        {p : data.incidence.Port // data.incidence.portAtom p = old} → PhasePoint d),
      Measurable timeReader ∧ Measurable phaseReader ∧
      ∀ (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (input : Definition73RealAssociatedVariables d data.incidence),
        (∀ atom, (definition73GlueFixedPhase d data.incidence fixed input.1, input.2) ∈
          (presentations atom).definition73RegularContactStateSet epsilon) →
        timeReader (fixed, fun earlier => terminalMeasurableEquiv tree d input earlier.val) = input.2 old ∧
        ∀ p : {p : data.incidence.Port // data.incidence.portAtom p = old},
          phaseReader (fixed, fun earlier => terminalMeasurableEquiv tree d input earlier.val) p =
            definition73GlueFixedPhase d data.incidence fixed input.1 (data.incidence.portEdge p.val) := by
  obtain ⟨sb, inTake, oldMember⟩ := q1217_actual_prior_atom_step D T atIndex prior
  have member : sb ∈ T.steps := List.mem_of_mem_take inTake
  have earlier : T.steps.idxOf sb < j := (List.mem_take_iff_idxOf_lt member).mp inTake
  exact prior_measurable_readers _ d presentations _ old
    (q1217_actual_tally_native_terminal_order data wf T (T.steps.idxOf sb) j sb sa
      (List.getElem?_idxOf member) atIndex earlier old current oldMember currentMember)

end

end Boltzmann.HardSphere
