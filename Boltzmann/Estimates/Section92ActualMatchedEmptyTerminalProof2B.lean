module

public import Boltzmann.Estimates.Section92ActualMatchedEmptyTerminalProofB
public import Boltzmann.Estimates.Section92ActualMatchedEmptyTerminalStatementB
public import Boltzmann.Estimates.Section92ActualEmptyEndFactorB

/-!
# The terminal integration of the matched empty ends at witness choices: proof

Locked arXiv:2408.07818v3: Proposition 9.2(3) (the initial-link gain of an
empty end with its partner held fixed, printed p. 77), the fold (9.74)–(9.80)
with the local bounds (9.78)–(9.79) (pp. 88–89), Definition 9.4(3f) (p. 84),
the initial-link factor (3.9) (p. 33) and the normalization (7.6) (p. 65).

## The route

The terminal remainder `R_N` is cut along the selection of no atom: its
normalized source is the piece source times the free source of the empty ends
(`lintegral_actualSource_unaffected`, the epsilon factor split by
`generalCutOutput_associatedEpsilonFactor_mul`). For a fixed piece state the
free coordinates of `R_N` are the empty ends of the leaf target; substituting
them is substituting the target empty ends inside the lift
(`actual_prefix_equivariant_of_witnessB`, at incoming-witness choices). The
lift is an integral against an s-finite kernel
(`Section92ActualMatchedEmptyTerminalProofB.actual_prefix_liftKernelB`), so
the free integral enters the lift (`LiftKernelB.lintegral_lift`). Inside, the
Gaussian test factorizes in the empty-end coordinates
(`coveredSpeedGaussian_eq_factorB`; the cell indicator is invariant by
`CellEmptyInvariantB`, the empty ends being original empty ends under
`SplicesNoEmptyEnd`), the ledger weight reads no empty end (its links are node
links), and the matched links are integrated leaves first along the
initial-link forest (`lintegral_pi_forest_le`): a matched end costs
`2 ε^υ` times its box (`empty_end_link_integral_le`), every other end its box.
The suprema of the per-end factors are bounded through the inventory
(`prod_iSup_mul_le`): no factor is divided out.

## What is proved

* `matchedEmptyTerminalWTarget`: **`MatchedEmptyTerminalWTargetB d hd` for every
  `d ≥ 2`.**
* `matchedEmptyTerminalAt_ledger`: `MatchedEmptyTerminalAtB` at incoming-witness
  choices with the ledger weight, for every selection.
* `terminal_free_lift_le`: for a fixed piece state, the normalized integral of
  the terminal lift over the empty-end coordinates of `R_N` is at most
  `emptyEndMass ^ #ee · (2 ε^υ) ^ #matched · C`.
* `free_integral_le` (with `free_integrand_le`, `lintegral_freeFactorB_le`,
  `prod_freeCostB`, `freeParentB_rank`): the free integral of the per-end
  factors against the matched links, leaves first along the initial-link forest.
* `recover_eq_substSetB`: the recovered state of the terminal empty cut is a
  substitution of the edges read by the leaf target's empty ends.
* `speedGaussian_mul_weight_substSetB` (with `cell_indicator_substSetB`,
  `ledgerWeight_substSetB`, `atomFree_of_splicesB`): `G · H` at a state with
  substituted empty ends is a factor not reading them times one factor per end.
* `emptyEndFactorB_mem_box`, `emptyEndFactorB_le_iSup_indicator`: the per-end
  factor lives on its logarithmic phase box.
* `prod_matchedLinks_eqB`, `card_matchedLinksB_eq`, `prod_targetEmpty_eqB`: the
  matched links and the empty ends indexed by the bottom ends of the free output.
* `lintegral_actualSource_pi_of_isEmpty_atom`: the source of a molecule without
  atoms is the product of the bottom volumes.

## Nonclaims

Nothing beyond `MatchedEmptyTerminalWTargetB` is claimed; in particular
`MatchedEmptyTerminalB` (for every weight `H ≤ 1`) is not proved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualMatchedEmptyTerminalProof2B

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open RawIncidence RawIncidence.CutComponent
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB IncomingWitnessB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2 Section92ActualEventFoldB Section92ActualEventTransfersB
open Section92ActualOriginalPrefixTransitionReadbackB Section92ActualCanonicalNodeStepsB
open Section92ActualPrefixBlockReaderB Section92ActualEventDispatchB
open Section92ActualTerminalTransferB Section92ActualTerminalEmptyEndMassB
open Section92ActualTerminalEventTransferB Section92ActualTerminalFourCertificateB
open Section92ActualWordComponentFactorB Section92ActualPerLeafRateB
open Section92ActualIsolatedEventTransfersB
open Section92ActualLinkMajorantB Section92ActualLinkWeightedFoldB
open Section92ActualLinkWeightedTerminalB Section92ActualLinkAssignmentB
open Section92ActualLinkDispatchB Section92ActualLinkTerminalLinksB
open Section92ActualLinkUniformInputsB Section92ActualLinkTerminalReadingB
open Section92ActualLinkTerminalFourB Section92ActualLinkReadOnceB Section92ActualLinkInputsB
open Section92ActualLinkEmptyLedgerB Section92ActualLinkEmptyMatchingB
open Section92ActualLinkActualLedgerB Section92ActualLinkDeficitInputB
open Section92ActualLinkLedgerTransfersB Section92ActualEmptyEndCutEquivarianceB
open Section92ActualEmptyEndLiftB Section92ActualEmptyEndFactorB
open Section92ActualMatchedEmptyTerminalProofB Section92ActualMatchedEmptyTerminalStatementB
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open scoped ENNReal BigOperators

noncomputable section

/-! ## Substitutions -/

section Substitution

variable {d : ℕ}

/-- Two substitutions on equivalent predicates agree, whatever their
decidability instances. -/
theorem substSetB_congr {M : RawIncidence} {p q : M.Edge → Prop} {hp : DecidablePred p}
    {hq : DecidablePred q} (same : ∀ e, p e ↔ q e)
    (s : Definition73AllEdgeRealAssociatedVariables d M) (ζ : M.Edge → PhasePoint d) :
    @substSetB d M p hp s ζ = @substSetB d M q hq s ζ := by
  refine Prod.ext (funext fun e => ?_) rfl
  by_cases h : p e
  · simp only [ite_eq_left h, ite_eq_left ((same e).mp h)]
  · simp only [ite_eq_right h, ite_eq_right (fun hq' => h ((same e).mpr hq'))]

/-- The substitution is jointly measurable in the state and the values. -/
theorem measurable_substSetB_prod (M : RawIncidence) (p : M.Edge → Prop) [DecidablePred p] :
    Measurable (fun q : Definition73AllEdgeRealAssociatedVariables d M × (M.Edge → PhasePoint d) =>
      substSetB M p q.1 q.2) := by
  refine Measurable.prodMk (Measurable.of_eval fun e => ?_) measurable_fst.snd
  by_cases pe : p e
  · have read : (fun q : Definition73AllEdgeRealAssociatedVariables d M ×
        (M.Edge → PhasePoint d) => if p e then q.2 e else q.1.1 e) = fun q => q.2 e :=
      funext fun _ => ite_eq_left pe
    change Measurable (fun q : Definition73AllEdgeRealAssociatedVariables d M ×
      (M.Edge → PhasePoint d) => if p e then q.2 e else q.1.1 e)
    rw [read]
    exact (measurable_pi_apply e).comp measurable_snd
  · have read : (fun q : Definition73AllEdgeRealAssociatedVariables d M ×
        (M.Edge → PhasePoint d) => if p e then q.2 e else q.1.1 e) = fun q => q.1.1 e :=
      funext fun _ => ite_eq_right pe
    change Measurable (fun q : Definition73AllEdgeRealAssociatedVariables d M ×
      (M.Edge → PhasePoint d) => if p e then q.2 e else q.1.1 e)
    rw [read]
    exact (measurable_pi_apply e).comp measurable_fst.fst

/-- The forest product is measurable. -/
theorem measurable_forest_prod {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (par : ι → Option ι) (y : ι → X) (h : ι → X → X → ℝ≥0∞)
    (hh : ∀ i, Measurable (Function.uncurry (h i))) :
    Measurable (fun x : ι → X => ∏ i, h i (x i) (parentValueB par y x i)) :=
  Finset.measurable_prod _ fun i _ =>
    (hh i).comp ((measurable_pi_apply i).prodMk (measurable_parentValueB par y i))

end Substitution

/-! ## The source of a molecule without atoms as a product measure -/

section NoAtom

-- copy of the private rawBottomBoundaryKernel_eq_dirac in Definition91ActualEmptyEndSource
private theorem rawBottomBoundaryKernel_eq_dirac {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (zero : M.atomCount = 0) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom =
      Measure.dirac (definition73BottomSeed bottom) := by
  have atoms : List.ofFn schedule.atomAt = [] := by
    calc
      _ = List.ofFn (fun index : Fin 0 =>
          schedule.atomAt (Fin.cast zero.symm index)) :=
        List.ofFn_congr zero schedule.atomAt
      _ = [] := by simp only [List.ofFn_zero]
  rw [schedule.definition73RawBottomBoundaryKernel_apply, atoms]
  simp only [List.map_nil, definition73ForwardKernelComposition_nil, Kernel.id_apply]

/-- **The source of a molecule without atoms is the product of the bottom
volumes**, pushed to the seed state. -/
theorem lintegral_actualSource_pi_of_isEmpty_atom (data : MoleculeData) (wf : data.WellFormed)
    [IsEmpty data.incidence.Atom] (d : ℕ) (epsilon : ℝ)
    {Φ : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ state, Φ state ∂actualSource data wf d epsilon =
      ∫⁻ x, Φ (definition73BottomSeed x)
        ∂(Measure.pi fun _ : data.incidence.BottomEnd => (volume : Measure (PhasePoint d))) := by
  have zero : data.incidence.atomCount = 0 := by
    simpa only [Identity.card] using (Fintype.card_eq_zero (α := data.incidence.Atom))
  unfold actualSource
  rw [(canonicalSchedule wf).lintegral_definition73ScheduledRegularJointMeasure (canonicalFamily wf)
    epsilon hΦ]
  have fiber : ∀ bottom : Definition73BottomEndPhaseConfiguration d data.incidence,
      (∫⁻ state, Φ state
        ∂(canonicalSchedule wf).definition73RawBottomBoundaryKernel (canonicalFamily wf) epsilon
          bottom) = Φ (definition73BottomSeed bottom) := by
    intro bottom
    rw [rawBottomBoundaryKernel_eq_dirac (canonicalSchedule wf) (canonicalFamily wf) zero epsilon
      bottom, lintegral_dirac' _ hΦ]
  rw [lintegral_congr fiber]
  have sameFintype : Fintype.ofFinite data.incidence.BottomEnd =
      Subtype.fintype data.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [sameFintype, MeasureTheory.volume_pi]

end NoAtom

/-! ## The readback of the recovered state of an unaffected cut -/

open RawIncidence.OvSegment.AffectedSegmentPorts GeneralCutRawStateRecovery
  RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
  RawIncidence.OvSegment.GeneralCutOriginalFactors GeneralCutOutputKernelComposition in
-- copy of the private isolated_output_readback in Section92ActualTerminalEmptyEndMassB
private theorem isolated_output_readback
    (M : MoleculeData) (path : M.WellFormed) (selection : Finset M.incidence.Atom)
    (unaffected : IsEmpty (AffectedOriginalClass path.linePathWellFormed selection))
    (dimension : ℕ)
    (pair : Definition73AllEdgeRealAssociatedVariables dimension
        (generalCutOutputData M path selection true).incidence ×
      Definition73AllEdgeRealAssociatedVariables dimension
        (generalCutOutputData M path selection false).incidence) :
    generalCutJointOutputState M path selection
      (generalCutOriginalState path.linePathWellFormed path.parentAcyclic selection
        (recoverOriginalCutPair M path selection dimension pair)) = pair := by
  let whole := MixedFixedRootComposition.wholeOf M path selection pair
  let original := MixedFixedRootComposition.unaffectedInverseState M path selection
    unaffected dimension whole
  have inverse := MixedFixedRootComposition.originalState_unaffectedInverseState M path
    selection unaffected dimension whole
  have outputs : generalCutJointOutputState M path selection
      (generalCutOriginalState path.linePathWellFormed path.parentAcyclic selection original) =
        pair := by
    rw [inverse]
    exact Prod.ext (MixedFixedRootComposition.outputState_wholeOf_true M path selection pair)
      (MixedFixedRootComposition.outputState_wholeOf_false M path selection pair)
  have recover := recoverOriginalCutPair_read M path selection dimension original
  rw [outputs] at recover
  rw [recover]
  exact outputs

/-- The piece reading of the recovered state of an unaffected cut is the piece
state. -/
theorem leafReader_recover_of_unaffected (M : MoleculeData) (path : M.WellFormed)
    (selection : Finset M.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      path.linePathWellFormed selection)) (dimension : ℕ)
    (free : Definition73AllEdgeRealAssociatedVariables dimension
      (generalCutOutputData M path selection true).incidence)
    (child : Definition73AllEdgeRealAssociatedVariables dimension
      (generalCutOutputData M path selection false).incidence) :
    ThirtyThreeB.leafReader M path selection dimension
      (GeneralCutRawStateRecovery.recoverOriginalCutPair M path selection dimension
        (free, child)) = child :=
  congrArg Prod.snd (isolated_output_readback M path selection unaffected dimension (free, child))


/-! ## The empty ends of a leaf target -/

section LeafEmpty

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **Under a trace splicing no empty end, every empty end of the leaf target is
an atom-free source empty end.** -/
theorem atomFree_of_splicesB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (splices : (output.word.trace leaf.1).SplicesNoEmptyEnd)
    (e : (output.word.target leaf.1).incidence.Edge)
    (empty : (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd) :
    AtomFreeSourceEmptyB output leaf e := by
  obtain ⟨e₀, image, sourceEmpty⟩ :=
    (output.word.trace leaf.1).exists_emptyEnd_preimage splices e empty
  have he : (output.word.target leaf.1).incidence.IsBottomEnd e :=
    (output.word.target leaf.1).incidence.isBottomEnd_of_emptyEnd empty
  refine ⟨he, empty, ?_⟩
  let b₀ : source.molecule.data.incidence.BottomEnd :=
    ⟨e₀, source.molecule.data.incidence.isBottomEnd_of_emptyEnd sourceEmpty⟩
  have read : (q1218_actual_prefix_bottomEndEquiv (output.word.trace leaf.1)).symm ⟨e, he⟩ = b₀ :=
    (Equiv.symm_apply_eq _).mpr
      (Subtype.ext ((q1218_actual_prefix_bottomEndEdge _ b₀).trans image).symm)
  rw [read]
  exact sourceEmpty

/-- **The leaf-cell indicator at the restored state does not see the empty
ends**: the restoration copies the empty ends of the leaf target into original
empty ends, and the cell is empty-end invariant. -/
theorem cell_indicator_substSetB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (splices : (output.word.trace leaf.1).SplicesNoEmptyEnd)
    (cellInvariant : CellEmptyInvariantB output leaf)
    (presentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (P : (output.word.target leaf.1).incidence.Edge → Prop)
    (hP : ∀ e, P e → (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd)
    (original : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (ζ : (output.word.target leaf.1).incidence.Edge → PhasePoint d) :
    (allEdgeCellCore output leaf).indicator (fun _ => (1 : ℝ≥0∞))
        (ActualODeletionContactReconstruction.prefixContactExpansion (output.word.trace leaf.1)
          presentations epsilon (substSetB _ P original ζ)) =
      (allEdgeCellCore output leaf).indicator (fun _ => (1 : ℝ≥0∞))
        (ActualODeletionContactReconstruction.prefixContactExpansion (output.word.trace leaf.1)
          presentations epsilon original) := by
  set x := ActualODeletionContactReconstruction.prefixContactExpansion (output.word.trace leaf.1)
    presentations epsilon original with xDef
  set x' := ActualODeletionContactReconstruction.prefixContactExpansion (output.word.trace leaf.1)
    presentations epsilon (substSetB _ P original ζ) with x'Def
  have preimage : ∀ e, P e → ∃ e₀, source.molecule.data.incidence.edgeForm e₀ = .emptyEnd ∧
      (output.word.trace leaf.1).edgeMap e₀ = e := by
    intro e pe
    obtain ⟨e₀, image, empty⟩ :=
      (output.word.trace leaf.1).exists_emptyEnd_preimage splices e (hP e pe)
    exact ⟨e₀, empty, image⟩
  have agree := prefixContactExpansion_agree (output.word.trace leaf.1) epsilon P preimage
    presentations (substSetB _ P original ζ) original rfl (fun e notP => ite_eq_right notP)
  have member : x' ∈ allEdgeCellCore output leaf ↔ x ∈ allEdgeCellCore output leaf := by
    convert cellInvariant x'.1 x using 2
    refine Prod.ext (funext fun f => ?_) agree.1
    by_cases empty : source.molecule.data.incidence.edgeForm f = .emptyEnd
    · exact (ite_eq_left empty).symm
    · refine Eq.trans ?_ (ite_eq_right empty).symm
      rw [x'Def, xDef, ActualODeletionContactReconstruction.prefixContactExpansion_phase,
        ActualODeletionContactReconstruction.prefixContactExpansion_phase]
      refine ite_eq_right fun pe => empty ?_
      exact (output.word.trace leaf.1).edgeForm_emptyEnd_of_edgeMap splices f (hP _ pe)
  by_cases inside : x ∈ allEdgeCellCore output leaf
  · rw [Set.indicator_of_mem inside, Set.indicator_of_mem (member.mpr inside)]
  · rw [Set.indicator_of_notMem inside,
      Set.indicator_of_notMem (fun other => inside (member.mp other))]

/-- **The ledger weight does not read the empty ends**: its links are node
links, whose two ends are read on port edges. -/
theorem ledgerWeight_substSetB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (n : ℕ) (P : (output.word.target leaf.1).incidence.Edge → Prop)
    (hP : ∀ e, P e → (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd)
    (original : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (ζ : (output.word.target leaf.1).incidence.Edge → PhasePoint d) :
    (ledgerAssignmentB output leaf select).weight n (substSetB _ P original ζ) =
      (ledgerAssignmentB output leaf select).weight n original := by
  unfold MultiLinkAssignmentB.weight assignedLinkWeightB
  refine Finset.prod_congr rfl fun l hl => ?_
  have member : l ∈ (canonicalLinkAssignmentB output leaf select).nodeLinks :=
    (Finset.mem_filter.mp hl).1
  have notEmpty := canonical_nodeLink_not_empty output leaf select member
  have ends := q1218_actual_prefix_linkEnds (output.word.trace leaf.1) l
  rw [linkEnds_eq_firstB_secondB source.molecule.data l, Sym2.map_mk] at ends
  have firstNE : (output.word.target leaf.1).incidence.edgeForm
      ((output.word.trace leaf.1).edgeMap (linkFirstB source.molecule.data l).1) ≠ .emptyEnd := by
    have read := notEmpty _ (by rw [ends]; exact Sym2.mem_mk_left _ _)
    rwa [q1218_actual_prefix_bottomEndEdge] at read
  have secondNE : (output.word.target leaf.1).incidence.edgeForm
      ((output.word.trace leaf.1).edgeMap (linkSecondB source.molecule.data l).1) ≠ .emptyEnd := by
    have read := notEmpty _ (by rw [ends]; exact Sym2.mem_mk_right _ _)
    rwa [q1218_actual_prefix_bottomEndEdge] at read
  unfold linkFactorB edgeLinkMajorantB
  rw [show (substSetB _ P original ζ).1
      ((output.word.trace leaf.1).edgeMap (linkFirstB source.molecule.data l).1) =
        original.1 ((output.word.trace leaf.1).edgeMap (linkFirstB source.molecule.data l).1) from
      ite_eq_right fun pe => firstNE (hP _ pe),
    show (substSetB _ P original ζ).1
      ((output.word.trace leaf.1).edgeMap (linkSecondB source.molecule.data l).1) =
        original.1 ((output.word.trace leaf.1).edgeMap (linkSecondB source.molecule.data l).1) from
      ite_eq_right fun pe => secondNE (hP _ pe)]

/-- The matched link of a bottom end depends only on the bottom end. -/
theorem matchedLinkB_congr (output : PerLeafCore constants input) (leaf : Leaf output.word)
    {b b' : (output.word.target leaf.1).incidence.BottomEnd} (same : b = b')
    (hb : b ≠ rootB output leaf b) (hb' : b' ≠ rootB output leaf b') :
    matchedLinkB output leaf b hb = matchedLinkB output leaf b' hb' := by
  subst same
  rfl

/-- **The factor of a matched link is the majorant of its empty end and its
partner.** -/
theorem linkFactorB_eq_matched (output : PerLeafCore constants input) (leaf : Leaf output.word)
    {l : source.molecule.data.incidence.Link}
    {b : (output.word.target leaf.1).incidence.BottomEnd} (hb : b ≠ rootB output leaf b)
    (matched : matchedLinkB output leaf b hb =
      q1218_actual_prefix_linkEquiv (output.word.trace leaf.1) l)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    linkFactorB output leaf l state =
      edgeLinkMajorantB d epsilon b.1 (matchedPartnerB output leaf b hb).1 state := by
  have ends := q1218_actual_prefix_linkEnds (output.word.trace leaf.1) l
  rw [← matched, matchedLinkB_ends, linkEnds_eq_firstB_secondB source.molecule.data l,
    Sym2.map_mk] at ends
  unfold linkFactorB edgeLinkMajorantB
  rw [← q1218_actual_prefix_bottomEndEdge, ← q1218_actual_prefix_bottomEndEdge]
  rcases Sym2.eq_iff.mp ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]
  · rw [← h1, ← h2, dist_comm]

end LeafEmpty


/-! ## The free output of the terminal empty cut, indexed by its bottom ends -/

section TerminalFree

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- The free output of the cut of `R_N` selecting no atom: the empty ends. -/
abbrev terminalFreeB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    MoleculeData :=
  generalCutOutputData (terminalRemainderB output leaf select noTwo).data
    (terminalRemainderB output leaf select noTwo).wf ∅ true

instance terminalFreeB_isEmpty_atom (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    IsEmpty (terminalFreeB output leaf select noTwo).incidence.Atom :=
  empty_selection_free_isEmpty_atom _ _

theorem terminalFreeB_isBottomEnd (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (f : (terminalFreeB output leaf select noTwo).incidence.Edge) :
    (terminalFreeB output leaf select noTwo).incidence.IsBottomEnd f :=
  isBottomEnd_of_isEmpty_atom _ (generalCutOutputData_wellFormed _ _ ∅ true) f

/-- The leaf-target empty end of a free bottom end. -/
abbrev freeTargetEdgeB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd) :
    (output.word.target leaf.1).incidence.Edge :=
  terminalEmptyOriginalEdgeB output leaf select noTwo i.1

theorem freeTargetEdgeB_emptyEnd (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd) :
    (output.word.target leaf.1).incidence.edgeForm (freeTargetEdgeB output leaf select noTwo i) =
      .emptyEnd :=
  terminalEmptyOriginalEdgeB_emptyEndB output leaf select noTwo i.1

/-- The free bottom end of an empty end of the leaf target. -/
def freeIndexB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (e : (output.word.target leaf.1).incidence.Edge)
    (empty : (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd) :
    (terminalFreeB output leaf select noTwo).incidence.BottomEnd :=
  ⟨terminalEmptyEdgeOfTargetB output leaf select noTwo e empty,
    terminalFreeB_isBottomEnd output leaf select noTwo _⟩

theorem freeTargetEdgeB_freeIndexB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (e : (output.word.target leaf.1).incidence.Edge)
    (empty : (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd) :
    freeTargetEdgeB output leaf select noTwo (freeIndexB output leaf select noTwo e empty) = e :=
  terminalEmptyOriginalEdgeB_ofTargetB output leaf select noTwo e empty

theorem freeIndexB_freeTargetEdgeB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd)
    (empty : (output.word.target leaf.1).incidence.edgeForm
      (freeTargetEdgeB output leaf select noTwo i) = .emptyEnd) :
    freeIndexB output leaf select noTwo (freeTargetEdgeB output leaf select noTwo i) empty = i :=
  Subtype.ext (terminalEmptyOriginalEdgeB_injectiveB output leaf select noTwo
    (terminalEmptyOriginalEdgeB_ofTargetB output leaf select noTwo _ empty))

theorem freeIndexB_congr (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    {e e' : (output.word.target leaf.1).incidence.Edge} (same : e = e')
    (empty : (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd)
    (empty' : (output.word.target leaf.1).incidence.edgeForm e' = .emptyEnd) :
    freeIndexB output leaf select noTwo e empty = freeIndexB output leaf select noTwo e' empty' := by
  subst same
  rfl

/-- The leaf-target bottom end of a free bottom end. -/
def freeTargetBottomB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd) :
    (output.word.target leaf.1).incidence.BottomEnd :=
  ⟨freeTargetEdgeB output leaf select noTwo i,
    (output.word.target leaf.1).incidence.isBottomEnd_of_emptyEnd
      (freeTargetEdgeB_emptyEnd output leaf select noTwo i)⟩

theorem freeTargetBottomB_freeIndexB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (b : (output.word.target leaf.1).incidence.BottomEnd)
    (empty : (output.word.target leaf.1).incidence.edgeForm b.1 = .emptyEnd) :
    freeTargetBottomB output leaf select noTwo (freeIndexB output leaf select noTwo b.1 empty) =
      b :=
  Subtype.ext (freeTargetEdgeB_freeIndexB output leaf select noTwo b.1 empty)

/-- **The empty ends of the leaf target are the free bottom ends**, as an index
of products. -/
theorem prod_targetEmpty_eqB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (φ : (output.word.target leaf.1).incidence.Edge → ℝ≥0∞) :
    ∏ e ∈ Finset.univ.filter (fun e => (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd),
        φ e =
      ∏ i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd,
        φ (freeTargetEdgeB output leaf select noTwo i) := by
  refine Finset.prod_bij'
    (fun e he => freeIndexB output leaf select noTwo e (Finset.mem_filter.mp he).2)
    (fun i _ => freeTargetEdgeB output leaf select noTwo i)
    (fun _ _ => Finset.mem_univ _)
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      freeTargetEdgeB_emptyEnd output leaf select noTwo i⟩)
    (fun e he => freeTargetEdgeB_freeIndexB output leaf select noTwo e _)
    (fun i _ => freeIndexB_freeTargetEdgeB output leaf select noTwo i _) ?_
  intro e he
  rw [freeTargetEdgeB_freeIndexB]

/-- The phase values of the leaf target read from a free state: the free state
at the empty ends, `0` elsewhere. -/
def freeValuesB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (free : Definition73AllEdgeRealAssociatedVariables d
      (terminalFreeB output leaf select noTwo).incidence) :
    (output.word.target leaf.1).incidence.Edge → PhasePoint d := fun t =>
  if h : (output.word.target leaf.1).incidence.edgeForm t = .emptyEnd then
    free.1 (terminalEmptyEdgeOfTargetB output leaf select noTwo t h)
  else 0

theorem measurable_freeValuesB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    Measurable (freeValuesB (d := d) output leaf select noTwo) := by
  refine Measurable.of_eval fun t => ?_
  by_cases h : (output.word.target leaf.1).incidence.edgeForm t = .emptyEnd
  · have read : (fun free : Definition73AllEdgeRealAssociatedVariables d
        (terminalFreeB output leaf select noTwo).incidence =>
          freeValuesB output leaf select noTwo free t) =
        fun free => free.1 (terminalEmptyEdgeOfTargetB output leaf select noTwo t h) :=
      funext fun _ => dite_eq_left h
    rw [read]
    exact (measurable_pi_apply _).comp measurable_fst
  · have read : (fun free : Definition73AllEdgeRealAssociatedVariables d
        (terminalFreeB output leaf select noTwo).incidence =>
          freeValuesB output leaf select noTwo free t) = fun _ => 0 :=
      funext fun _ => dite_eq_right h
    rw [read]
    exact measurable_const

theorem freeValuesB_freeTargetEdgeB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (free : Definition73AllEdgeRealAssociatedVariables d
      (terminalFreeB output leaf select noTwo).incidence)
    (i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd) :
    freeValuesB output leaf select noTwo free (freeTargetEdgeB output leaf select noTwo i) =
      free.1 i.1 := by
  unfold freeValuesB
  rw [dite_eq_left (freeTargetEdgeB_emptyEnd output leaf select noTwo i)]
  exact congrArg (fun j : (terminalFreeB output leaf select noTwo).incidence.BottomEnd =>
    free.1 j.1) (freeIndexB_freeTargetEdgeB output leaf select noTwo i _)

theorem freeValuesB_of_emptyEnd (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (free : Definition73AllEdgeRealAssociatedVariables d
      (terminalFreeB output leaf select noTwo).incidence)
    (t : (output.word.target leaf.1).incidence.Edge)
    (empty : (output.word.target leaf.1).incidence.edgeForm t = .emptyEnd) :
    freeValuesB output leaf select noTwo free t =
      free.1 (freeIndexB output leaf select noTwo t empty).1 := by
  unfold freeValuesB
  rw [dite_eq_left empty]
  rfl

/-- A total partner: the matched partner of a bottom end that is not a root,
the bottom end itself otherwise. -/
def partnerB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (b : (output.word.target leaf.1).incidence.BottomEnd) :
    (output.word.target leaf.1).incidence.BottomEnd :=
  if hb : b ≠ rootB output leaf b then matchedPartnerB output leaf b hb else b

/-- A free bottom end is matched: its target bottom end is not a root. -/
abbrev MatchedFreeB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd) : Prop :=
  freeTargetBottomB output leaf select noTwo i ≠
    rootB output leaf (freeTargetBottomB output leaf select noTwo i)

/-- The matched bottom end of a matched link. -/
def matchedEndB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    {l : source.molecule.data.incidence.Link} (h : IsMatchedLinkB output leaf l) :
    (output.word.target leaf.1).incidence.BottomEnd :=
  Classical.choose h

theorem matchedEndB_spec (output : PerLeafCore constants input) (leaf : Leaf output.word)
    {l : source.molecule.data.incidence.Link} (h : IsMatchedLinkB output leaf l) :
    ∃ hb : matchedEndB output leaf h ≠ rootB output leaf (matchedEndB output leaf h),
      (output.word.target leaf.1).incidence.edgeForm (matchedEndB output leaf h).1 = .emptyEnd ∧
        LinkedB output leaf (matchedEndB output leaf h) ∧
        matchedLinkB output leaf (matchedEndB output leaf h) hb =
          q1218_actual_prefix_linkEquiv (output.word.trace leaf.1) l :=
  Classical.choose_spec h

/-- The free bottom end of a matched link. -/
def matchedIndexB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (l : source.molecule.data.incidence.Link) (hl : l ∈ matchedLinksB output leaf) :
    (terminalFreeB output leaf select noTwo).incidence.BottomEnd :=
  freeIndexB output leaf select noTwo
    (matchedEndB output leaf ((mem_matchedLinksB output leaf l).mp hl)).1
    (matchedEndB_spec output leaf ((mem_matchedLinksB output leaf l).mp hl)).2.1

theorem freeTargetBottomB_matchedIndexB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (l : source.molecule.data.incidence.Link) (hl : l ∈ matchedLinksB output leaf) :
    freeTargetBottomB output leaf select noTwo (matchedIndexB output leaf select noTwo l hl) =
      matchedEndB output leaf ((mem_matchedLinksB output leaf l).mp hl) :=
  freeTargetBottomB_freeIndexB output leaf select noTwo _ _

/-- The source link of a matched free bottom end. -/
def matchedLinkOfB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd)
    (hi : i ∈ Finset.univ.filter (MatchedFreeB output leaf select noTwo)) :
    source.molecule.data.incidence.Link :=
  (q1218_actual_prefix_linkEquiv (output.word.trace leaf.1)).symm
    (matchedLinkB output leaf (freeTargetBottomB output leaf select noTwo i)
      (Finset.mem_filter.mp hi).2)

theorem matchedIndexB_mem (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (l : source.molecule.data.incidence.Link) (hl : l ∈ matchedLinksB output leaf) :
    matchedIndexB output leaf select noTwo l hl ∈
      Finset.univ.filter (MatchedFreeB output leaf select noTwo) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change freeTargetBottomB output leaf select noTwo (matchedIndexB output leaf select noTwo l hl) ≠
    rootB output leaf
      (freeTargetBottomB output leaf select noTwo (matchedIndexB output leaf select noTwo l hl))
  rw [freeTargetBottomB_matchedIndexB]
  exact (matchedEndB_spec output leaf ((mem_matchedLinksB output leaf l).mp hl)).1

theorem matchedLinkOfB_mem (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd)
    (hi : i ∈ Finset.univ.filter (MatchedFreeB output leaf select noTwo)) :
    matchedLinkOfB output leaf select noTwo i hi ∈ matchedLinksB output leaf := by
  have hm := (Finset.mem_filter.mp hi).2
  refine (mem_matchedLinksB output leaf _).mpr
    ⟨freeTargetBottomB output leaf select noTwo i, hm,
      freeTargetEdgeB_emptyEnd output leaf select noTwo i,
      ⟨_, mem_matchedLinkB output leaf _ hm⟩, ?_⟩
  unfold matchedLinkOfB
  rw [Equiv.apply_symm_apply]

theorem matchedLinkOfB_matchedIndexB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (l : source.molecule.data.incidence.Link) (hl : l ∈ matchedLinksB output leaf) :
    matchedLinkOfB output leaf select noTwo (matchedIndexB output leaf select noTwo l hl)
        (matchedIndexB_mem output leaf select noTwo l hl) = l := by
  obtain ⟨hb, -, -, matched⟩ := matchedEndB_spec output leaf ((mem_matchedLinksB output leaf l).mp hl)
  unfold matchedLinkOfB
  rw [Equiv.symm_apply_eq, ← matched]
  exact matchedLinkB_congr output leaf (freeTargetBottomB_matchedIndexB output leaf select noTwo l hl)
    _ _

theorem matchedIndexB_matchedLinkOfB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd)
    (hi : i ∈ Finset.univ.filter (MatchedFreeB output leaf select noTwo)) :
    matchedIndexB output leaf select noTwo (matchedLinkOfB output leaf select noTwo i hi)
        (matchedLinkOfB_mem output leaf select noTwo i hi) = i := by
  have hl := matchedLinkOfB_mem output leaf select noTwo i hi
  obtain ⟨hb, -, -, matched⟩ := matchedEndB_spec output leaf ((mem_matchedLinksB output leaf _).mp hl)
  have same : matchedEndB output leaf ((mem_matchedLinksB output leaf _).mp hl) =
      freeTargetBottomB output leaf select noTwo i := by
    refine matchedLinkB_injective output leaf hb (Finset.mem_filter.mp hi).2 ?_
    rw [matched]
    unfold matchedLinkOfB
    rw [Equiv.apply_symm_apply]
  unfold matchedIndexB
  rw [freeIndexB_congr output leaf select noTwo (congrArg Subtype.val same) _
    (freeTargetEdgeB_emptyEnd output leaf select noTwo i)]
  exact freeIndexB_freeTargetEdgeB output leaf select noTwo i _

/-- **The matched links are the matched free bottom ends.** -/
theorem card_matchedLinksB_eq (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    (matchedLinksB output leaf).card =
      (Finset.univ.filter (MatchedFreeB output leaf select noTwo)).card :=
  Finset.card_bij' (matchedIndexB output leaf select noTwo) (matchedLinkOfB output leaf select noTwo)
    (matchedIndexB_mem output leaf select noTwo) (matchedLinkOfB_mem output leaf select noTwo)
    (matchedLinkOfB_matchedIndexB output leaf select noTwo)
    (matchedIndexB_matchedLinkOfB output leaf select noTwo)

/-- **The factors of the matched links, indexed by the matched free bottom
ends**: each is the majorant of its empty end and its partner. -/
theorem prod_matchedLinks_eqB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    ∏ l ∈ matchedLinksB output leaf, linkFactorB output leaf l state =
      ∏ i ∈ Finset.univ.filter (MatchedFreeB output leaf select noTwo),
        edgeLinkMajorantB d epsilon (freeTargetEdgeB output leaf select noTwo i)
          (partnerB output leaf (freeTargetBottomB output leaf select noTwo i)).1 state := by
  refine Finset.prod_bij' (matchedIndexB output leaf select noTwo)
    (matchedLinkOfB output leaf select noTwo)
    (matchedIndexB_mem output leaf select noTwo) (matchedLinkOfB_mem output leaf select noTwo)
    (matchedLinkOfB_matchedIndexB output leaf select noTwo)
    (matchedIndexB_matchedLinkOfB output leaf select noTwo) ?_
  intro l hl
  obtain ⟨hb, -, -, matched⟩ := matchedEndB_spec output leaf ((mem_matchedLinksB output leaf l).mp hl)
  have bottom := freeTargetBottomB_matchedIndexB output leaf select noTwo l hl
  have edge : freeTargetEdgeB output leaf select noTwo (matchedIndexB output leaf select noTwo l hl) =
      (matchedEndB output leaf ((mem_matchedLinksB output leaf l).mp hl)).1 :=
    congrArg Subtype.val bottom
  rw [edge, bottom]
  unfold partnerB
  rw [dite_eq_left hb]
  exact linkFactorB_eq_matched output leaf hb matched state

end TerminalFree


/-! ## The per-end factors and the Gaussian test at substituted states -/

section Boxes

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- The empty ends of the leaf target. -/
abbrev targetEmptyB (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    Finset (output.word.target leaf.1).incidence.Edge :=
  Finset.univ.filter fun e => (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd

/-- The center of the phase box of a target bottom end: the lattice position of
its source bottom end. -/
def emptyEndCenterB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (b : (output.word.target leaf.1).incidence.BottomEnd) : Position d :=
  latticePosition (alpha ((q1218_actual_prefix_bottomEndEquiv (output.word.trace leaf.1)).symm b))

end Boxes

section Factors

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The per-end factor lives on the logarithmic phase box** of its lattice
cell: the velocity cap, and the position within the tube radius of the
lattice position (the free transport over the bottom start time). -/
theorem emptyEndFactorB_mem_box (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (beta : ℝ) (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (b : (output.word.target leaf.1).incidence.BottomEnd) (z : PhasePoint d)
    (nonzero : emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv b.1 z ≠ 0) :
    z ∈ edgeBox (emptyEndCenterB output leaf alpha b) (|Real.log p.epsilon| ^ Cx)
      (|Real.log p.epsilon| ^ Cv) := by
  unfold emptyEndFactorB at nonzero
  rw [dite_eq_left b.2] at nonzero
  set b₀ := (q1218_actual_prefix_bottomEndEquiv (output.word.trace leaf.1)).symm ⟨b.1, b.2⟩
    with b₀Def
  have condition : bottomEndConditionB p hd two f0 finite input alpha Cv b₀ z := by
    by_contra fails
    rw [ite_eq_right fails, zero_mul] at nonzero
    exact nonzero rfl
  obtain ⟨cap, cell, -, -⟩ := condition
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm]
    set t : ℝ := (definition73BottomEndStartTime input.lowest input.tau b₀ : ℝ) with tDef
    have cellRead : ‖z.1 + t • z.2 - latticePosition (alpha b₀)‖ ≤ Real.sqrt (d : ℝ) := cell
    have timeBound := ActualOriginalClockHorizon.original_bottom_start_abs_le_horizon
      source.molecule.data input.tau input.lowest b₀
    rw [← tDef] at timeBound
    have horizon : 0 ≤ ActualOriginalClockHorizon.originalClockHorizon source.molecule.data
        input.tau := by
      unfold ActualOriginalClockHorizon.originalClockHorizon
      positivity
    have capNonnegative : 0 ≤ |Real.log p.epsilon| ^ Cv := Real.rpow_nonneg (abs_nonneg _) _
    have radius := radiusBound (source.molecule.data.incidence.lineOfEdge b₀.1)
    unfold ActualOriginalClockHorizon.originalLineTubeRadius at radius
    have extra : 0 ≤ 2 * |Real.log p.epsilon| ^ Cv *
        ((ActualOriginalClockHorizon.originalLineAtomCount
          source.molecule.wellFormed.linePathWellFormed
          (source.molecule.data.incidence.lineOfEdge b₀.1) : ℝ) *
          ActualOriginalClockHorizon.originalClockHorizon source.molecule.data input.tau) := by
      positivity
    have center : emptyEndCenterB output leaf alpha b = latticePosition (alpha b₀) := rfl
    rw [center]
    calc ‖z.1 - latticePosition (alpha b₀)‖
        = ‖(z.1 + t • z.2 - latticePosition (alpha b₀)) - t • z.2‖ := by
          congr 1
          abel
      _ ≤ ‖z.1 + t • z.2 - latticePosition (alpha b₀)‖ + ‖t • z.2‖ := norm_sub_le _ _
      _ ≤ Real.sqrt (d : ℝ) + ActualOriginalClockHorizon.originalClockHorizon source.molecule.data
            input.tau * |Real.log p.epsilon| ^ Cv := by
          refine add_le_add cellRead ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul timeBound cap (norm_nonneg _) horizon
      _ ≤ |Real.log p.epsilon| ^ Cx := by linarith
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact cap

/-- **The per-end factor is at most its supremum on its box.** -/
theorem emptyEndFactorB_le_iSup_indicator (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (beta : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (b : (output.word.target leaf.1).incidence.BottomEnd) (z : PhasePoint d) :
    emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv b.1 z ≤
      (⨆ z', emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv b.1 z') *
        (edgeBox (emptyEndCenterB output leaf alpha b) (|Real.log p.epsilon| ^ Cx)
          (|Real.log p.epsilon| ^ Cv)).indicator 1 z := by
  by_cases inside : z ∈ edgeBox (emptyEndCenterB output leaf alpha b) (|Real.log p.epsilon| ^ Cx)
      (|Real.log p.epsilon| ^ Cv)
  · rw [Set.indicator_of_mem inside, Pi.one_apply, mul_one]
    exact le_iSup (fun z' => emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv b.1 z') z
  · have zero : emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv b.1 z = 0 := by
      by_contra nonzero
      exact inside (emptyEndFactorB_mem_box p hd two f0 finite output leaf beta alpha Cv Cx
        radiusBound b z nonzero)
    rw [zero]
    exact bot_le

/-- The restored Gaussian test is measurable. -/
theorem measurable_speedGaussianB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv) := by
  have eq := funext (coveredSpeedGaussian_eq_factorB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta Bq alpha Cv q ell before highest ∅
    (fun e member => absurd member (Finset.notMem_empty e)))
  rw [eq]
  exact (((measurable_const.indicator (measurableSet_allEdgeCellCore output leaf)).comp
    (ActualODeletionContactReconstruction.measurable_prefixContactExpansion _ _ _)).mul
      (measurable_emptyEndRestB p hd two f0 finite output leaf select noTwo choices orientations
        theta beta Bq alpha Cv ∅ q ell before highest)).mul
    (Finset.measurable_prod _ fun e _ => (measurable_emptyEndFactorB p hd two f0 finite output leaf
      beta alpha Cv q ell before highest e).comp ((measurable_pi_apply e).comp measurable_fst))

/-- **The Gaussian test times the ledger weight at a state whose empty ends are
substituted**: a factor that does not read the empty ends times one factor per
empty end, read at its substituted value. -/
theorem speedGaussian_mul_weight_substSetB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (splices : (output.word.trace leaf.1).SplicesNoEmptyEnd)
    (cellInvariant : CellEmptyInvariantB output leaf) (n : ℕ)
    (P : (output.word.target leaf.1).incidence.Edge → Prop)
    (hPiff : ∀ e, P e ↔ (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd)
    (original : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (ζ : (output.word.target leaf.1).incidence.Edge → PhasePoint d) :
    coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta Bq alpha Cv (substSetB _ P original ζ) *
        (ledgerAssignmentB output leaf select).weight n (substSetB _ P original ζ) =
      (allEdgeCellCore output leaf).indicator (fun _ => (1 : ℝ≥0∞))
          (ActualODeletionContactReconstruction.prefixContactExpansion (output.word.trace leaf.1)
            input.presentations p.epsilon original) *
          emptyEndRestB p hd two f0 finite output leaf select noTwo choices orientations theta beta
            Bq alpha Cv (targetEmptyB output leaf) original *
          (ledgerAssignmentB output leaf select).weight n original *
        ∏ e ∈ targetEmptyB output leaf,
          emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv e (ζ e) := by
  have atomFree : ∀ e ∈ targetEmptyB output leaf, AtomFreeSourceEmptyB output leaf e :=
    fun e member => atomFree_of_splicesB output leaf splices e (Finset.mem_filter.mp member).2
  have hP : ∀ e, P e → (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd :=
    fun e pe => (hPiff e).mp pe
  rw [coveredSpeedGaussian_eq_factorB p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta beta Bq alpha Cv q ell before highest (targetEmptyB output leaf)
      atomFree (substSetB _ P original ζ),
    cell_indicator_substSetB output leaf splices cellInvariant input.presentations P hP original ζ,
    ledgerWeight_substSetB output leaf select n P hP original ζ]
  have rest : emptyEndRestB p hd two f0 finite output leaf select noTwo choices orientations theta
      beta Bq alpha Cv (targetEmptyB output leaf) (substSetB _ P original ζ) =
      emptyEndRestB p hd two f0 finite output leaf select noTwo choices orientations theta
        beta Bq alpha Cv (targetEmptyB output leaf) original := by
    rw [← emptyEndRestB_substSetB p hd two f0 finite output leaf select noTwo choices orientations
      theta beta Bq alpha Cv atomFree original ζ]
    have iff : ∀ e, P e ↔ e ∈ targetEmptyB output leaf := fun e => (hPiff e).trans
      ⟨fun empty => Finset.mem_filter.mpr ⟨Finset.mem_univ _, empty⟩,
        fun member => (Finset.mem_filter.mp member).2⟩
    exact congrArg _ (substSetB_congr iff original ζ)
  have values : ∏ e ∈ targetEmptyB output leaf, emptyEndFactorB p hd two f0 finite output leaf
      beta alpha Cv e ((substSetB _ P original ζ).1 e) =
      ∏ e ∈ targetEmptyB output leaf, emptyEndFactorB p hd two f0 finite output leaf beta alpha
        Cv e (ζ e) :=
    Finset.prod_congr rfl fun e member => by
      rw [show (substSetB _ P original ζ).1 e = ζ e from
        ite_eq_left ((hPiff e).mpr (Finset.mem_filter.mp member).2)]
  rw [rest, values]
  ring

end Factors


/-! ## The initial-link forest of the empty ends -/

section Forest

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- The rank of a free bottom end: the distance of its target bottom end to the
root of its initial-link tree. -/
def freeRankB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd) : ℕ :=
  (targetLinkGraphB output leaf).simpleGraph.dist (freeTargetBottomB output leaf select noTwo i)
    (rootB output leaf (freeTargetBottomB output leaf select noTwo i))

/-- The parent coordinate of a matched free bottom end: its partner, when the
partner is an empty end. -/
def freeParentB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd) :
    Option (terminalFreeB output leaf select noTwo).incidence.BottomEnd :=
  if MatchedFreeB output leaf select noTwo i then
    if hp : (output.word.target leaf.1).incidence.edgeForm
        (partnerB output leaf (freeTargetBottomB output leaf select noTwo i)).1 = .emptyEnd then
      some (freeIndexB output leaf select noTwo _ hp)
    else none
  else none

/-- **The parent coordinate is closer to the root.** -/
theorem freeParentB_rank (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (i j : (terminalFreeB output leaf select noTwo).incidence.BottomEnd)
    (parent : freeParentB output leaf select noTwo i = some j) :
    freeRankB output leaf select noTwo j < freeRankB output leaf select noTwo i := by
  unfold freeParentB at parent
  by_cases hm : MatchedFreeB output leaf select noTwo i
  · rw [ite_eq_left hm] at parent
    by_cases hp : (output.word.target leaf.1).incidence.edgeForm
        (partnerB output leaf (freeTargetBottomB output leaf select noTwo i)).1 = .emptyEnd
    · rw [dite_eq_left hp] at parent
      have jEq : j = freeIndexB output leaf select noTwo _ hp :=
        (Option.some_injective _ parent).symm
      have bottom : freeTargetBottomB output leaf select noTwo j =
          partnerB output leaf (freeTargetBottomB output leaf select noTwo i) := by
        rw [jEq]
        exact freeTargetBottomB_freeIndexB output leaf select noTwo _ hp
      have partnerEq : partnerB output leaf (freeTargetBottomB output leaf select noTwo i) =
          matchedPartnerB output leaf (freeTargetBottomB output leaf select noTwo i) hm := by
        unfold partnerB
        rw [dite_eq_left hm]
      have sameRoot : rootB output leaf
            (matchedPartnerB output leaf (freeTargetBottomB output leaf select noTwo i) hm) =
          rootB output leaf (freeTargetBottomB output leaf select noTwo i) :=
        (prefRoot_eq_of_same (targetLinkGraphB output leaf) (AtomBearingB output leaf)
          (matchedPartnerB_same output leaf _ hm)).symm
      unfold freeRankB
      rw [bottom, partnerEq, sameRoot]
      exact matchedPartnerB_closer output leaf _ hm
    · rw [dite_eq_right hp] at parent
      cases parent
  · rw [ite_eq_right hm] at parent
    cases parent

end Forest

/-! ## The free integral of the empty ends -/

section ForestData

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- The phase box of a free bottom end. -/
def freeBoxB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (rX rV : ℝ)
    (i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd) : Set (PhasePoint d) :=
  edgeBox (emptyEndCenterB output leaf alpha (freeTargetBottomB output leaf select noTwo i)) rX rV

/-- The forest factor of a free bottom end: its box, and for a matched end the
link majorant to the value of its partner. -/
def freeFactorB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (rX rV : ℝ)
    (i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd) (z w : PhasePoint d) :
    ℝ≥0∞ :=
  (freeBoxB output leaf select noTwo alpha rX rV i).indicator 1 z *
    (if MatchedFreeB output leaf select noTwo i then
      ENNReal.ofReal (linkMajorant d epsilon (dist z.1 w.1)) else 1)

/-- The external value of a free bottom end: the phase of its partner in a
state of the leaf target. -/
def freeExternalB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (original : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd) : PhasePoint d :=
  original.1 (partnerB output leaf (freeTargetBottomB output leaf select noTwo i)).1

/-- The cost of a free bottom end: `2 ε^υ` times its box for a matched end, its
box otherwise. -/
def freeCostB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (rX rV : ℝ)
    (i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd) : ℝ≥0∞ :=
  (if MatchedFreeB output leaf select noTwo i then
      2 * ENNReal.ofReal (RawIncidence.farThreshold d epsilon) else 1) *
    ((volume : Measure (Position d)) (Metric.closedBall (0 : Position d) rX) *
      (volume : Measure (Velocity d)) (Metric.closedBall (0 : Velocity d) rV))

theorem measurable_freeFactorB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (rX rV : ℝ)
    (i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd) :
    Measurable (Function.uncurry
      (freeFactorB (epsilon := epsilon) output leaf select noTwo alpha rX rV i)) := by
  show Measurable (fun point : PhasePoint d × PhasePoint d =>
    (freeBoxB output leaf select noTwo alpha rX rV i).indicator 1 point.1 *
      (if MatchedFreeB output leaf select noTwo i then
        ENNReal.ofReal (linkMajorant d epsilon (dist point.1.1 point.2.1)) else 1))
  by_cases hm : MatchedFreeB output leaf select noTwo i
  · simp only [ite_eq_left hm]
    exact ((measurable_one.indicator (measurableSet_edgeBox _ _ _)).comp measurable_fst).mul
      (ENNReal.measurable_ofReal.comp ((measurable_linkMajorant d epsilon).comp
        ((measurable_fst.comp measurable_fst).dist (measurable_fst.comp measurable_snd))))
  · simp only [ite_eq_right hm, mul_one]
    exact (measurable_one.indicator (measurableSet_edgeBox _ _ _)).comp measurable_fst

/-- **One free bottom end integrates to its cost**, uniformly in its partner. -/
theorem lintegral_freeFactorB_le (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (hd : 1 ≤ d)
    (positive : 0 < epsilon) (small : epsilon ≤ 1) {rX : ℝ} (rXOne : 1 ≤ rX) (rV : ℝ)
    (i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd) (w : PhasePoint d) :
    ∫⁻ z, freeFactorB (epsilon := epsilon) output leaf select noTwo alpha rX rV i z w ≤
      freeCostB (epsilon := epsilon) output leaf select noTwo rX rV i := by
  unfold freeFactorB freeCostB freeBoxB
  by_cases hm : MatchedFreeB output leaf select noTwo i
  · simp only [ite_eq_left hm]
    exact empty_end_link_integral_le d hd positive small _ w.1 rXOne rV
  · simp only [ite_eq_right hm, mul_one, one_mul]
    rw [lintegral_indicator_one (measurableSet_edgeBox _ _ _), volume_edgeBox]

/-- The product of the costs. -/
theorem prod_freeCostB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (rX rV : ℝ) :
    ∏ i, freeCostB (epsilon := epsilon) output leaf select noTwo rX rV i =
      (2 * ENNReal.ofReal (RawIncidence.farThreshold d epsilon)) ^
          (matchedLinksB output leaf).card *
        ((volume : Measure (Position d)) (Metric.closedBall (0 : Position d) rX) *
          (volume : Measure (Velocity d)) (Metric.closedBall (0 : Velocity d) rV)) ^
          RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence := by
  have countEq : (terminalFreeB output leaf select noTwo).incidence.edgeCount =
      RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence := by
    rw [empty_selection_free_edgeCount, prefix_emptyEndCountB output leaf select noTwo _
      (terminalIndexB_guard output leaf select)]
  have cardEq : Fintype.card (terminalFreeB output leaf select noTwo).incidence.BottomEnd =
      RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence := by
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv
      (terminalFreeB_isBottomEnd output leaf select noTwo)), Identity.card, countEq]
  unfold freeCostB
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, cardEq, card_matchedLinksB_eq output leaf select noTwo]

end ForestData

section FreeIntegral

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The pointwise forest bound of the free integrand.** At a free state read
from a bottom tuple `x`, the per-end factors at the substituted values times the
factors of the matched links at the substituted state are at most the product
of the suprema of the per-end factors times the forest product. -/
theorem free_integrand_le (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (beta : ℝ) (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (P : (output.word.target leaf.1).incidence.Edge → Prop)
    (hPiff : ∀ e, P e ↔ (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd)
    (original : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (x : (terminalFreeB output leaf select noTwo).incidence.BottomEnd → PhasePoint d) :
    (∏ e ∈ targetEmptyB output leaf, emptyEndFactorB p hd two f0 finite output leaf beta alpha
        Cv e (freeValuesB output leaf select noTwo (definition73BottomSeed x) e)) *
      ∏ l ∈ matchedLinksB output leaf, linkFactorB output leaf l
        (substSetB _ P original (freeValuesB output leaf select noTwo (definition73BottomSeed x))) ≤
    (∏ i, ⨆ z, emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv
        (freeTargetEdgeB output leaf select noTwo i) z) *
      ∏ i, freeFactorB (epsilon := p.epsilon) output leaf select noTwo alpha
        (|Real.log p.epsilon| ^ Cx) (|Real.log p.epsilon| ^ Cv) i (x i)
        (parentValueB (freeParentB output leaf select noTwo)
          (freeExternalB output leaf select noTwo original) x i) := by
  rw [prod_targetEmpty_eqB output leaf select noTwo, prod_matchedLinks_eqB output leaf select noTwo,
    Finset.prod_filter, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun i _ => ?_
  have value : freeValuesB output leaf select noTwo (definition73BottomSeed x)
      (freeTargetEdgeB output leaf select noTwo i) = x i := by
    rw [freeValuesB_freeTargetEdgeB, definition73BottomSeed_bottom]
  have linkPart : (if MatchedFreeB output leaf select noTwo i then
        edgeLinkMajorantB d p.epsilon (freeTargetEdgeB output leaf select noTwo i)
          (partnerB output leaf (freeTargetBottomB output leaf select noTwo i)).1
          (substSetB _ P original (freeValuesB output leaf select noTwo (definition73BottomSeed x)))
        else 1) =
      (if MatchedFreeB output leaf select noTwo i then
        ENNReal.ofReal (linkMajorant d p.epsilon (dist (x i).1
          (parentValueB (freeParentB output leaf select noTwo)
            (freeExternalB output leaf select noTwo original) x i).1)) else 1) := by
    by_cases hm : MatchedFreeB output leaf select noTwo i
    · rw [ite_eq_left hm, ite_eq_left hm]
      unfold edgeLinkMajorantB
      have selfRead : (substSetB _ P original (freeValuesB output leaf select noTwo
          (definition73BottomSeed x))).1 (freeTargetEdgeB output leaf select noTwo i) = x i := by
        rw [show (substSetB _ P original (freeValuesB output leaf select noTwo
            (definition73BottomSeed x))).1 (freeTargetEdgeB output leaf select noTwo i) =
            freeValuesB output leaf select noTwo (definition73BottomSeed x)
              (freeTargetEdgeB output leaf select noTwo i) from
          ite_eq_left ((hPiff _).mpr (freeTargetEdgeB_emptyEnd output leaf select noTwo i)), value]
      have partnerRead : (substSetB _ P original (freeValuesB output leaf select noTwo
          (definition73BottomSeed x))).1
            (partnerB output leaf (freeTargetBottomB output leaf select noTwo i)).1 =
          parentValueB (freeParentB output leaf select noTwo)
            (freeExternalB output leaf select noTwo original) x i := by
        unfold parentValueB freeParentB
        rw [ite_eq_left hm]
        by_cases hp : (output.word.target leaf.1).incidence.edgeForm
            (partnerB output leaf (freeTargetBottomB output leaf select noTwo i)).1 = .emptyEnd
        · rw [dite_eq_left hp, Option.elim_some]
          rw [show (substSetB _ P original (freeValuesB output leaf select noTwo
              (definition73BottomSeed x))).1
                (partnerB output leaf (freeTargetBottomB output leaf select noTwo i)).1 =
              freeValuesB output leaf select noTwo (definition73BottomSeed x)
                (partnerB output leaf (freeTargetBottomB output leaf select noTwo i)).1 from
            ite_eq_left ((hPiff _).mpr hp), freeValuesB_of_emptyEnd output leaf select noTwo _ _ hp,
            definition73BottomSeed_bottom]
        · rw [dite_eq_right hp, Option.elim_none]
          exact ite_eq_right (fun pe => hp ((hPiff _).mp pe))
      rw [selfRead, partnerRead]
    · rw [ite_eq_right hm, ite_eq_right hm]
  rw [value, linkPart]
  calc emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv
        (freeTargetEdgeB output leaf select noTwo i) (x i) *
        (if MatchedFreeB output leaf select noTwo i then
          ENNReal.ofReal (linkMajorant d p.epsilon (dist (x i).1
            (parentValueB (freeParentB output leaf select noTwo)
              (freeExternalB output leaf select noTwo original) x i).1)) else 1)
      ≤ ((⨆ z, emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv
            (freeTargetEdgeB output leaf select noTwo i) z) *
          (freeBoxB output leaf select noTwo alpha (|Real.log p.epsilon| ^ Cx)
            (|Real.log p.epsilon| ^ Cv) i).indicator 1 (x i)) *
        (if MatchedFreeB output leaf select noTwo i then
          ENNReal.ofReal (linkMajorant d p.epsilon (dist (x i).1
            (parentValueB (freeParentB output leaf select noTwo)
              (freeExternalB output leaf select noTwo original) x i).1)) else 1) :=
        mul_le_mul' (emptyEndFactorB_le_iSup_indicator p hd two f0 finite output leaf beta alpha
          Cv Cx radiusBound (freeTargetBottomB output leaf select noTwo i) (x i)) le_rfl
    _ = _ := by
        unfold freeFactorB
        rw [mul_assoc]

/-- **The free integral of the empty ends against the matched links** (Proposition
9.2(3), the partners held fixed or integrated leaves first). For every state of
the leaf target, the normalized integral over the empty-end coordinates (the
free output of the terminal empty cut) of the per-end factors at the
substituted values times the factors of the matched links at the substituted
state is at most the product of the suprema of the per-end factors times
`emptyEndMass ^ #ee · (2 ε^υ) ^ #matched`. -/
theorem free_integral_le (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (beta : ℝ) (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv Cx : ℝ)
    (CxNonnegative : 0 ≤ Cx) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (small : p.epsilon ≤ Real.exp (-(emptyThreshold d)))
    (P : (output.word.target leaf.1).incidence.Edge → Prop)
    (hPiff : ∀ e, P e ↔ (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd)
    (original : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (terminalFreeB output leaf select noTwo).incidence p.epsilon) *
      ∫⁻ free, (∏ e ∈ targetEmptyB output leaf, emptyEndFactorB p hd two f0 finite output leaf
            beta alpha Cv e (freeValuesB output leaf select noTwo free e)) *
          ∏ l ∈ matchedLinksB output leaf, linkFactorB output leaf l
            (substSetB _ P original (freeValuesB output leaf select noTwo free))
        ∂actualSource (terminalFreeB output leaf select noTwo)
          (generalCutOutputData_wellFormed _ _ ∅ true) d p.epsilon ≤
      (∏ i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd,
          ⨆ z, emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv
            (freeTargetEdgeB output leaf select noTwo i) z) *
        ENNReal.ofReal (emptyEndMass d p.epsilon Cx Cv ^
            RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
          (2 * RawIncidence.farThreshold d p.epsilon) ^ (matchedLinksB output leaf).card) := by
  have hd1 : 1 ≤ d := by omega
  have positive : 0 < p.epsilon := p.epsilon_positive
  have thresholdOne : 1 ≤ emptyThreshold d := le_max_left _ _
  have logOne : 1 ≤ |Real.log p.epsilon| :=
    thresholdOne.trans (le_abs_log_of_le_exp positive small)
  have smallOne : p.epsilon ≤ 1 := small.trans (Real.exp_le_one_iff.mpr (by linarith))
  have rXOne : 1 ≤ |Real.log p.epsilon| ^ Cx := Real.one_le_rpow logOne CxNonnegative
  have measurableIntegrand : Measurable (fun free : Definition73AllEdgeRealAssociatedVariables d
      (terminalFreeB output leaf select noTwo).incidence =>
      (∏ e ∈ targetEmptyB output leaf, emptyEndFactorB p hd two f0 finite output leaf
          beta alpha Cv e (freeValuesB output leaf select noTwo free e)) *
        ∏ l ∈ matchedLinksB output leaf, linkFactorB output leaf l
          (substSetB _ P original (freeValuesB output leaf select noTwo free))) :=
    (Finset.measurable_prod _ fun e _ => (measurable_emptyEndFactorB p hd two f0 finite output leaf
      beta alpha Cv q ell before highest e).comp ((measurable_pi_apply e).comp
        (measurable_freeValuesB output leaf select noTwo))).mul
    (Finset.measurable_prod _ fun l _ => (measurable_linkFactorB output leaf l).comp
      ((measurable_substSetB_prod _ P).comp (measurable_const.prodMk
        (measurable_freeValuesB output leaf select noTwo))))
  have measurableForest := measurable_forest_prod (freeParentB output leaf select noTwo)
    (freeExternalB output leaf select noTwo original)
    (freeFactorB (epsilon := p.epsilon) output leaf select noTwo alpha
      (|Real.log p.epsilon| ^ Cx) (|Real.log p.epsilon| ^ Cv))
    (measurable_freeFactorB output leaf select noTwo alpha _ _)
  have forest := lintegral_pi_forest_le (volume : Measure (PhasePoint d))
    (freeRankB output leaf select noTwo) (freeParentB output leaf select noTwo)
    (freeParentB_rank output leaf select noTwo)
    (freeFactorB (epsilon := p.epsilon) output leaf select noTwo alpha
      (|Real.log p.epsilon| ^ Cx) (|Real.log p.epsilon| ^ Cv))
    (measurable_freeFactorB output leaf select noTwo alpha _ _)
    (freeExternalB output leaf select noTwo original)
    (freeCostB (epsilon := p.epsilon) output leaf select noTwo (|Real.log p.epsilon| ^ Cx)
      (|Real.log p.epsilon| ^ Cv))
    (lintegral_freeFactorB_le output leaf select noTwo alpha hd1 positive smallOne rXOne _)
  rw [prod_freeCostB] at forest
  rw [lintegral_actualSource_pi_of_isEmpty_atom (terminalFreeB output leaf select noTwo)
    (generalCutOutputData_wellFormed _ _ ∅ true) d p.epsilon measurableIntegrand]
  have integral := (lintegral_mono (μ := Measure.pi fun _ : (terminalFreeB output leaf select
    noTwo).incidence.BottomEnd => (volume : Measure (PhasePoint d)))
    (free_integrand_le p hd two f0 finite output leaf select noTwo
      beta alpha Cv Cx radiusBound P hPiff original)).trans_eq
      (lintegral_const_mul _ measurableForest)
  have countEq : (terminalFreeB output leaf select noTwo).incidence.edgeCount =
      RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence := by
    rw [empty_selection_free_edgeCount, prefix_emptyEndCountB output leaf select noTwo _
      (terminalIndexB_guard output leaf select)]
  have epsilonFactor : ENNReal.ofReal (definition73AssociatedEpsilonFactor d
      (terminalFreeB output leaf select noTwo).incidence p.epsilon) =
      ENNReal.ofReal (p.epsilon ^ (-((d : ℝ) - 1))) ^
        RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence := by
    rw [associatedEpsilonFactor_of_isEmpty_atom (terminalFreeB output leaf select noTwo)
      (generalCutOutputData_wellFormed _ _ ∅ true) d hd1 positive,
      ENNReal.ofReal_pow (Real.rpow_nonneg positive.le _), countEq]
  have boxLe := empty_end_box_le d (by omega) positive small Cx Cv
  have massNonnegative := emptyEndMass_nonneg d positive Cx Cv
  have farNonnegative : 0 ≤ RawIncidence.farThreshold d p.epsilon := (farThreshold_pos positive).le
  have costEq : ENNReal.ofReal (emptyEndMass d p.epsilon Cx Cv) ^
        RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
        (2 * ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon)) ^
          (matchedLinksB output leaf).card =
      ENNReal.ofReal (emptyEndMass d p.epsilon Cx Cv ^
          RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
        (2 * RawIncidence.farThreshold d p.epsilon) ^ (matchedLinksB output leaf).card) := by
    rw [ENNReal.ofReal_mul (pow_nonneg massNonnegative _), ENNReal.ofReal_pow massNonnegative,
      ENNReal.ofReal_pow (mul_nonneg zero_le_two farNonnegative),
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  rw [epsilonFactor, ← costEq]
  set S := ∏ i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd,
    ⨆ z, emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv
      (freeTargetEdgeB output leaf select noTwo i) z with SDef
  set E := ENNReal.ofReal (p.epsilon ^ (-((d : ℝ) - 1))) with EDef
  set V := (volume : Measure (Position d)) (Metric.closedBall (0 : Position d)
      (|Real.log p.epsilon| ^ Cx)) *
    (volume : Measure (Velocity d)) (Metric.closedBall (0 : Velocity d) (|Real.log p.epsilon| ^ Cv))
    with VDef
  set A := 2 * ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon) with ADef
  set n := RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence with nDef
  set k := (matchedLinksB output leaf).card with kDef
  calc E ^ n * ∫⁻ x, _ ∂(Measure.pi fun _ => (volume : Measure (PhasePoint d)))
      ≤ E ^ n * (S * (A ^ k * V ^ n)) := mul_le_mul' le_rfl (integral.trans
        (mul_le_mul' le_rfl forest))
    _ = S * ((E * V) ^ n * A ^ k) := by
        rw [mul_pow]
        ring
    _ ≤ S * (ENNReal.ofReal (emptyEndMass d p.epsilon Cx Cv) ^ n * A ^ k) :=
        mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left₀ bot_le boxLe _) le_rfl)

end FreeIntegral


/-! ## The terminal remainder with substituted empty ends -/

section Recover

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The recovered state of the terminal empty cut is a substitution of the
empty ends**: the free state enters the recovered state of `R_N` only at its
empty ends, i.e. at the edges read by the leaf target's empty ends. -/
theorem recover_eq_substSetB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (P : (output.word.target leaf.1).incidence.Edge → Prop)
    (hPiff : ∀ e, P e ↔ (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd)
    (free free₀ : Definition73AllEdgeRealAssociatedVariables d
      (terminalFreeB output leaf select noTwo).incidence)
    (child : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData (terminalRemainderB output leaf select noTwo).data
        (terminalRemainderB output leaf select noTwo).wf ∅ false).incidence) :
    GeneralCutRawStateRecovery.recoverOriginalCutPair (terminalRemainderB output leaf select noTwo).data
        (terminalRemainderB output leaf select noTwo).wf ∅ d (free, child) =
      substSetB (terminalRemainderB output leaf select noTwo).data.incidence
        (fun e => P (actualBuildPrefixOriginalEdgeB output leaf select noTwo
          (terminalIndexB output leaf select) e))
        (GeneralCutRawStateRecovery.recoverOriginalCutPair
          (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅ d (free₀, child))
        (fun e => freeValuesB output leaf select noTwo free
          (actualBuildPrefixOriginalEdgeB output leaf select noTwo
            (terminalIndexB output leaf select) e)) := by
  have reader := prefix_originalEdgeReaderB output leaf select noTwo
    (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)
  refine Prod.ext (funext fun e => ?_) ?_
  · by_cases pe : P (actualBuildPrefixOriginalEdgeB output leaf select noTwo
        (terminalIndexB output leaf select) e)
    · have targetEmpty := (hPiff _).mp pe
      have isolated : isolatedFreeEdgeB (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅
          (terminal_unaffectedB output leaf select noTwo)
          (terminalEmptyEdgeOfTargetB output leaf select noTwo _ targetEmpty) = e :=
        reader.1 (terminalEmptyOriginalEdgeB_ofTargetB output leaf select noTwo _ targetEmpty)
      have read : (GeneralCutRawStateRecovery.recoverOriginalCutPair
          (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅ d (free, child)).1 e =
          free.1 (terminalEmptyEdgeOfTargetB output leaf select noTwo _ targetEmpty) := by
        have phase := isolated_free_phaseB (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅
          (terminal_unaffectedB output leaf select noTwo)
          (GeneralCutRawStateRecovery.recoverOriginalCutPair
            (terminalRemainderB output leaf select noTwo).data
            (terminalRemainderB output leaf select noTwo).wf ∅ d (free, child))
          (terminalEmptyEdgeOfTargetB output leaf select noTwo _ targetEmpty)
        rw [ActualNativeKeptFreeReadback.freeReader_recover_of_full _ _ _ _
          (terminalRemainderB output leaf select noTwo).full, isolated] at phase
        exact phase.symm
      exact read.trans ((freeValuesB_of_emptyEnd output leaf select noTwo free _
        targetEmpty).symm.trans (ite_eq_left pe).symm)
    · have notEmpty : (terminalRemainderB output leaf select noTwo).data.incidence.edgeForm e ≠
          .emptyEnd := fun empty => pe ((hPiff _).mpr (reader.2 e empty))
      refine Eq.trans ?_ (ite_eq_right pe).symm
      exact recoverOriginalCutPair_fst_congr_of_ne _ _ ∅ free free₀ child
        (fun f nonempty => absurd (terminal_free_emptyEndB output leaf select noTwo f) nonempty)
        e notEmpty
  · show (GeneralCutRawStateRecovery.recoverOriginalCutPair
        (terminalRemainderB output leaf select noTwo).data
        (terminalRemainderB output leaf select noTwo).wf ∅ d (free, child)).2 =
      (GeneralCutRawStateRecovery.recoverOriginalCutPair
        (terminalRemainderB output leaf select noTwo).data
        (terminalRemainderB output leaf select noTwo).wf ∅ d (free₀, child)).2
    rw [recoverOriginalCutPair_snd, recoverOriginalCutPair_snd,
      Subsingleton.elim free.2 free₀.2]

end Recover


/-! ## The terminal free integral inside the lift -/

section Terminal

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The terminal integration of the empty ends for a fixed piece state.** At
incoming-witness choices, with the inventory of `G · H` at the terminal index
(`H` the ledger weight), the normalized free integral of the terminal lift of
`G · H · (matched links)` over the empty-end coordinates of `R_N`, the piece
state held fixed, is at most `emptyEndMass ^ #ee · (2 ε^υ) ^ #matched · C`. -/
theorem terminal_free_lift_le (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (witness : IncomingWitnessB (outputCoSpineBCore output leaf select noTwo).2 choices
      orientations)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (beta : ℝ) (betaNonnegative : 0 ≤ beta) (Bq gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv Cx : ℝ)
    (CxNonnegative : 0 ≤ Cx)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (small : p.epsilon ≤ Real.exp (-(emptyThreshold d)))
    (splices : (output.word.trace leaf.1).SplicesNoEmptyEnd)
    (cellInvariant : CellEmptyInvariantB output leaf) (C : ℝ≥0∞)
    (inventory : GaussianInventoryAtB (coveredWeightedActualPrefixB p hd two f0 finite output
        leaf select noTwo choices orientations schedule theta beta q ell before highest
        (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)).1 gamma
      (fun original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
        select noTwo choices orientations schedule theta beta Bq alpha Cv original *
          (ledgerAssignmentB output leaf select).weight (terminalIndexB output leaf select)
            original) C)
    (child : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData (terminalRemainderB output leaf select noTwo).data
        (terminalRemainderB output leaf select noTwo).wf ∅ false).incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (terminalFreeB output leaf select noTwo).incidence p.epsilon) *
      ∫⁻ free, (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta q ell before highest
          (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)).1.lift
          (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output
            leaf select noTwo choices orientations schedule theta beta Bq alpha Cv original *
              ((ledgerAssignmentB output leaf select).weight (terminalIndexB output leaf select)
                original * ∏ l ∈ matchedLinksB output leaf, linkFactorB output leaf l original))
          1 (GeneralCutRawStateRecovery.recoverOriginalCutPair
            (terminalRemainderB output leaf select noTwo).data
            (terminalRemainderB output leaf select noTwo).wf ∅ d (free, child))
        ∂actualSource (terminalFreeB output leaf select noTwo)
          (generalCutOutputData_wellFormed _ _ ∅ true) d p.epsilon ≤
      ENNReal.ofReal (emptyEndMass d p.epsilon Cx Cv ^
          RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
        (2 * RawIncidence.farThreshold d p.epsilon) ^ (matchedLinksB output leaf).card) * C := by
  obtain ⟨P, hPiff⟩ : ∃ P : (output.word.target leaf.1).incidence.Edge → Prop,
      ∀ e, P e ↔ (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd :=
    ⟨_, fun _ => Iff.rfl⟩
  have hP : ∀ e, P e → (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd :=
    fun e pe => (hPiff e).mp pe
  have good := (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta q ell before highest (terminalIndexB output leaf select)
    (terminalIndexB_guard output leaf select)).2
  have equivariant : LiftEquivariantB (coveredWeightedActualPrefixB p hd two f0 finite output leaf
      select noTwo choices orientations schedule theta beta q ell before highest
      (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)).1
      (actualBuildPrefixOriginalEdgeB output leaf select noTwo (terminalIndexB output leaf select)) :=
    actual_prefix_equivariant_of_witnessB p output leaf select noTwo choices orientations witness
      theta _ _ _ _
  have kernel : LiftKernelB (coveredWeightedActualPrefixB p hd two f0 finite output leaf
      select noTwo choices orientations schedule theta beta q ell before highest
      (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)).1 :=
    actual_prefix_liftKernelB p output leaf select noTwo choices theta _ _ _ _
  have measurableG := measurable_speedGaussianB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta Bq alpha Cv q ell before highest
  have measurableH := (ledgerAssignmentB output leaf select).measurable_weight
    (terminalIndexB output leaf select)
  have measurableL : Measurable (fun original : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence =>
        ∏ l ∈ matchedLinksB output leaf, linkFactorB output leaf l original) :=
    Finset.measurable_prod _ fun l _ => measurable_linkFactorB output leaf l
  -- the inventory bounds the lift of `G · H` by its constant
  have liftBound : ∀ state, (coveredWeightedActualPrefixB p hd two f0 finite output leaf select
      noTwo choices orientations schedule theta beta q ell before highest
      (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)).1.lift
        (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
          select noTwo choices orientations schedule theta beta Bq alpha Cv original *
            (ledgerAssignmentB output leaf select).weight (terminalIndexB output leaf select)
              original) 1 state ≤ C := by
    intro state
    have gaussian : ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ (terminalRemainderB output leaf select noTwo).data.incidence.bottomEndEdges,
          ‖(state.1 edge).2‖ ^ 2)) ≤ 1 := by
      apply ENNReal.ofReal_le_one.mpr
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr gammaNonnegative)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have inverse : (ENNReal.ofReal
        (nativeUnpaidSpeedB (actualBuildPrefixSpineB output leaf select noTwo
          (terminalIndexB output leaf select)).2 d state))⁻¹ ≤ 1 :=
      ENNReal.inv_le_one.mpr (by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
          (native_unpaid_speed_oneB (actualBuildPrefixSpineB output leaf select noTwo
            (terminalIndexB output leaf select)).2 d state))
    refine (inventory.2 1 state).trans ?_
    rw [div_eq_mul_inv]
    calc
      C * ENNReal.ofReal (Real.exp (-gamma *
          ∑ edge ∈ (terminalRemainderB output leaf select noTwo).data.incidence.bottomEndEdges,
            ‖(state.1 edge).2‖ ^ 2)) *
          (ENNReal.ofReal
            (nativeUnpaidSpeedB (actualBuildPrefixSpineB output leaf select noTwo
              (terminalIndexB output leaf select)).2 d state))⁻¹ ≤ C * 1 * 1 :=
        mul_le_mul' (mul_le_mul' le_rfl gaussian) inverse
      _ = C := by rw [mul_one, mul_one]
  -- substituting the free coordinates of `R_N` is substituting the empty ends inside the lift
  have rewriteLift : ∀ free : Definition73AllEdgeRealAssociatedVariables d
      (terminalFreeB output leaf select noTwo).incidence,
      (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta q ell before highest
          (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)).1.lift
          (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output
            leaf select noTwo choices orientations schedule theta beta Bq alpha Cv original *
              ((ledgerAssignmentB output leaf select).weight (terminalIndexB output leaf select)
                original * ∏ l ∈ matchedLinksB output leaf, linkFactorB output leaf l original))
          1 (GeneralCutRawStateRecovery.recoverOriginalCutPair
            (terminalRemainderB output leaf select noTwo).data
            (terminalRemainderB output leaf select noTwo).wf ∅ d (free, child)) =
      (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta q ell before highest
          (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)).1.lift
          (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output
            leaf select noTwo choices orientations schedule theta beta Bq alpha Cv
              (substSetB _ P original (freeValuesB output leaf select noTwo free)) *
              ((ledgerAssignmentB output leaf select).weight (terminalIndexB output leaf select)
                (substSetB _ P original (freeValuesB output leaf select noTwo free)) *
                ∏ l ∈ matchedLinksB output leaf, linkFactorB output leaf l
                  (substSetB _ P original (freeValuesB output leaf select noTwo free))))
          1 (GeneralCutRawStateRecovery.recoverOriginalCutPair
            (terminalRemainderB output leaf select noTwo).data
            (terminalRemainderB output leaf select noTwo).wf ∅ d (0, child)) := by
    intro free
    rw [recover_eq_substSetB output leaf select noTwo P hPiff free 0 child]
    exact equivariant P hP _
      ((measurableG.comp measurable_snd).mul
        ((measurableH.comp measurable_snd).mul (measurableL.comp measurable_snd)))
      (freeValuesB output leaf select noTwo free) 1 _
  rw [lintegral_congr rewriteLift]
  haveI : SFinite (actualSource (terminalFreeB output leaf select noTwo)
      (generalCutOutputData_wellFormed _ _ ∅ true) d p.epsilon) :=
    RawIncidence.Definition73AtomLinearization.sFinite_definition73ScheduledRegularJointMeasure
      _ _ _
  have substMeasurable : Measurable (fun point : Definition73AllEdgeRealAssociatedVariables d
      (terminalFreeB output leaf select noTwo).incidence × (ℝ≥0∞ ×
        Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) =>
      substSetB _ P point.2.2 (freeValuesB output leaf select noTwo point.1)) :=
    (measurable_substSetB_prod _ P).comp (measurable_snd.snd.prodMk
      ((measurable_freeValuesB output leaf select noTwo).comp measurable_fst))
  rw [kernel.lintegral_lift (actualSource (terminalFreeB output leaf select noTwo)
      (generalCutOutputData_wellFormed _ _ ∅ true) d p.epsilon)
    (fun free _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta beta Bq alpha Cv
        (substSetB _ P original (freeValuesB output leaf select noTwo free)) *
        ((ledgerAssignmentB output leaf select).weight (terminalIndexB output leaf select)
          (substSetB _ P original (freeValuesB output leaf select noTwo free)) *
          ∏ l ∈ matchedLinksB output leaf, linkFactorB output leaf l
            (substSetB _ P original (freeValuesB output leaf select noTwo free))))
    ((measurableG.comp substMeasurable).mul ((measurableH.comp substMeasurable).mul
      (measurableL.comp substMeasurable)))]
  -- the factor of the empty ends and the rest
  have measurableJ : ∀ original : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence,
      Measurable (fun free : Definition73AllEdgeRealAssociatedVariables d
        (terminalFreeB output leaf select noTwo).incidence =>
        (∏ e ∈ targetEmptyB output leaf, emptyEndFactorB p hd two f0 finite output leaf
            beta alpha Cv e (freeValuesB output leaf select noTwo free e)) *
          ∏ l ∈ matchedLinksB output leaf, linkFactorB output leaf l
            (substSetB _ P original (freeValuesB output leaf select noTwo free))) := fun original =>
    (Finset.measurable_prod _ fun e _ => (measurable_emptyEndFactorB p hd two f0 finite output leaf
      beta alpha Cv q ell before highest e).comp ((measurable_pi_apply e).comp
        (measurable_freeValuesB output leaf select noTwo))).mul
    (Finset.measurable_prod _ fun l _ => (measurable_linkFactorB output leaf l).comp
      ((measurable_substSetB_prod _ P).comp (measurable_const.prodMk
        (measurable_freeValuesB output leaf select noTwo))))
  have factor : ∀ original : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence,
      ∫⁻ free, coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output
        leaf select noTwo choices orientations schedule theta beta Bq alpha Cv
          (substSetB _ P original (freeValuesB output leaf select noTwo free)) *
          ((ledgerAssignmentB output leaf select).weight (terminalIndexB output leaf select)
            (substSetB _ P original (freeValuesB output leaf select noTwo free)) *
            ∏ l ∈ matchedLinksB output leaf, linkFactorB output leaf l
              (substSetB _ P original (freeValuesB output leaf select noTwo free)))
        ∂actualSource (terminalFreeB output leaf select noTwo)
          (generalCutOutputData_wellFormed _ _ ∅ true) d p.epsilon =
      ((allEdgeCellCore output leaf).indicator (fun _ => (1 : ℝ≥0∞))
          (ActualODeletionContactReconstruction.prefixContactExpansion (output.word.trace leaf.1)
            input.presentations p.epsilon original) *
          emptyEndRestB p hd two f0 finite output leaf select noTwo choices orientations theta beta
            Bq alpha Cv (targetEmptyB output leaf) original *
          (ledgerAssignmentB output leaf select).weight (terminalIndexB output leaf select)
            original) *
        ∫⁻ free, (∏ e ∈ targetEmptyB output leaf, emptyEndFactorB p hd two f0 finite output leaf
            beta alpha Cv e (freeValuesB output leaf select noTwo free e)) *
          ∏ l ∈ matchedLinksB output leaf, linkFactorB output leaf l
            (substSetB _ P original (freeValuesB output leaf select noTwo free))
        ∂actualSource (terminalFreeB output leaf select noTwo)
          (generalCutOutputData_wellFormed _ _ ∅ true) d p.epsilon := by
    intro original
    rw [← lintegral_const_mul _ (measurableJ original)]
    refine lintegral_congr fun free => ?_
    have split := speedGaussian_mul_weight_substSetB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv q ell before highest splices
      cellInvariant (terminalIndexB output leaf select) P hPiff original
      (freeValuesB output leaf select noTwo free)
    calc _ = (coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output
          leaf select noTwo choices orientations schedule theta beta Bq alpha Cv
            (substSetB _ P original (freeValuesB output leaf select noTwo free)) *
            (ledgerAssignmentB output leaf select).weight (terminalIndexB output leaf select)
              (substSetB _ P original (freeValuesB output leaf select noTwo free))) *
            ∏ l ∈ matchedLinksB output leaf, linkFactorB output leaf l
              (substSetB _ P original (freeValuesB output leaf select noTwo free)) :=
          (mul_assoc _ _ _).symm
      _ = _ := by
          rw [split]
          ring
  -- the per-end suprema are finite
  have supLeOne : ∀ i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd,
      (⨆ z, emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv
        (freeTargetEdgeB output leaf select noTwo i) z) ≤ 1 := fun i =>
    iSup_le fun z => emptyEndFactorB_le_one p hd two f0 finite output leaf beta betaNonnegative
      alpha Cv _ z
  have finiteCost : (∏ i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd,
      ⨆ z, emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv
        (freeTargetEdgeB output leaf select noTwo i) z) *
      ENNReal.ofReal (emptyEndMass d p.epsilon Cx Cv ^
          RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
        (2 * RawIncidence.farThreshold d p.epsilon) ^ (matchedLinksB output leaf).card) ≠ ⊤ :=
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top
      (Finset.prod_le_one fun i _ => supLeOne i)) ENNReal.ofReal_ne_top
  -- the suprema against the inventory: no factor is divided out
  have supBound : (∏ i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd,
      ⨆ z, emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv
        (freeTargetEdgeB output leaf select noTwo i) z) *
      (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta q ell before highest
          (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)).1.lift
        (fun _ original => (allEdgeCellCore output leaf).indicator (fun _ => (1 : ℝ≥0∞))
          (ActualODeletionContactReconstruction.prefixContactExpansion (output.word.trace leaf.1)
            input.presentations p.epsilon original) *
          emptyEndRestB p hd two f0 finite output leaf select noTwo choices orientations theta beta
            Bq alpha Cv (targetEmptyB output leaf) original *
          (ledgerAssignmentB output leaf select).weight (terminalIndexB output leaf select)
            original) 1
        (GeneralCutRawStateRecovery.recoverOriginalCutPair
          (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅ d (0, child)) ≤ C := by
    refine prod_iSup_mul_le Finset.univ (fun i z => emptyEndFactorB p hd two f0 finite output leaf
      beta alpha Cv (freeTargetEdgeB output leaf select noTwo i) z) C _ fun ξ => ?_
    let ζ : (output.word.target leaf.1).incidence.Edge → PhasePoint d := fun t =>
      if h : (output.word.target leaf.1).incidence.edgeForm t = .emptyEnd then
        ξ (freeIndexB output leaf select noTwo t h) else 0
    have bound := liftBound (substSetB _ (fun e => P (actualBuildPrefixOriginalEdgeB output leaf
      select noTwo (terminalIndexB output leaf select) e))
      (GeneralCutRawStateRecovery.recoverOriginalCutPair
        (terminalRemainderB output leaf select noTwo).data
        (terminalRemainderB output leaf select noTwo).wf ∅ d (0, child))
      (fun e => ζ (actualBuildPrefixOriginalEdgeB output leaf select noTwo
        (terminalIndexB output leaf select) e)))
    rw [equivariant P hP _ ((measurableG.comp measurable_snd).mul (measurableH.comp measurable_snd))
      ζ 1 _] at bound
    have values : ∏ i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd,
        emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv
          (freeTargetEdgeB output leaf select noTwo i)
          (ζ (freeTargetEdgeB output leaf select noTwo i)) =
        ∏ i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd,
          emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv
            (freeTargetEdgeB output leaf select noTwo i) (ξ i) :=
      Finset.prod_congr rfl fun i _ => by
        rw [show ζ (freeTargetEdgeB output leaf select noTwo i) = ξ i from
          (dite_eq_left (freeTargetEdgeB_emptyEnd output leaf select noTwo i)).trans
            (congrArg ξ (freeIndexB_freeTargetEdgeB output leaf select noTwo i _))]
    have integrand : (fun (_ : ℝ≥0∞) original =>
        coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
            orientations schedule theta beta Bq alpha Cv (substSetB _ P original ζ) *
          (ledgerAssignmentB output leaf select).weight (terminalIndexB output leaf select)
            (substSetB _ P original ζ)) =
        fun _ original => (∏ i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd,
          emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv
            (freeTargetEdgeB output leaf select noTwo i) (ξ i)) *
          ((allEdgeCellCore output leaf).indicator (fun _ => (1 : ℝ≥0∞))
            (ActualODeletionContactReconstruction.prefixContactExpansion (output.word.trace leaf.1)
              input.presentations p.epsilon original) *
            emptyEndRestB p hd two f0 finite output leaf select noTwo choices orientations theta
              beta Bq alpha Cv (targetEmptyB output leaf) original *
            (ledgerAssignmentB output leaf select).weight (terminalIndexB output leaf select)
              original) := by
      funext b original
      rw [speedGaussian_mul_weight_substSetB p hd two f0 finite output leaf select noTwo
        choices orientations schedule theta beta Bq alpha Cv q ell before highest splices
        cellInvariant (terminalIndexB output leaf select) P hPiff original ζ,
        prod_targetEmpty_eqB output leaf select noTwo, values, mul_comm]
    rw [integrand, good.finite_mul _ (ENNReal.prod_ne_top fun i _ =>
      emptyEndFactorB_ne_top p hd two f0 finite output leaf beta alpha Cv _ _)] at bound
    exact bound
  -- assembly
  calc ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (terminalFreeB output leaf select noTwo).incidence p.epsilon) *
        (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta q ell before highest
          (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)).1.lift
          (fun _ original => ∫⁻ free, coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite
            output leaf select noTwo choices orientations schedule theta beta Bq alpha Cv
              (substSetB _ P original (freeValuesB output leaf select noTwo free)) *
              ((ledgerAssignmentB output leaf select).weight (terminalIndexB output leaf select)
                (substSetB _ P original (freeValuesB output leaf select noTwo free)) *
                ∏ l ∈ matchedLinksB output leaf, linkFactorB output leaf l
                  (substSetB _ P original (freeValuesB output leaf select noTwo free)))
            ∂actualSource (terminalFreeB output leaf select noTwo)
              (generalCutOutputData_wellFormed _ _ ∅ true) d p.epsilon)
          1 (GeneralCutRawStateRecovery.recoverOriginalCutPair
            (terminalRemainderB output leaf select noTwo).data
            (terminalRemainderB output leaf select noTwo).wf ∅ d (0, child))
      = (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta q ell before highest
          (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)).1.lift
          (fun _ original => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (terminalFreeB output leaf select noTwo).incidence p.epsilon) *
            ∫⁻ free, coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite
              output leaf select noTwo choices orientations schedule theta beta Bq alpha Cv
                (substSetB _ P original (freeValuesB output leaf select noTwo free)) *
                ((ledgerAssignmentB output leaf select).weight (terminalIndexB output leaf select)
                  (substSetB _ P original (freeValuesB output leaf select noTwo free)) *
                  ∏ l ∈ matchedLinksB output leaf, linkFactorB output leaf l
                    (substSetB _ P original (freeValuesB output leaf select noTwo free)))
              ∂actualSource (terminalFreeB output leaf select noTwo)
                (generalCutOutputData_wellFormed _ _ ∅ true) d p.epsilon)
          1 (GeneralCutRawStateRecovery.recoverOriginalCutPair
            (terminalRemainderB output leaf select noTwo).data
            (terminalRemainderB output leaf select noTwo).wf ∅ d (0, child)) :=
        (good.finite_mul _ ENNReal.ofReal_ne_top _ _ _).symm
    _ ≤ (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta q ell before highest
          (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)).1.lift
          (fun _ original => ((∏ i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd,
              ⨆ z, emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv
                (freeTargetEdgeB output leaf select noTwo i) z) *
            ENNReal.ofReal (emptyEndMass d p.epsilon Cx Cv ^
                RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
              (2 * RawIncidence.farThreshold d p.epsilon) ^ (matchedLinksB output leaf).card)) *
            ((allEdgeCellCore output leaf).indicator (fun _ => (1 : ℝ≥0∞))
              (ActualODeletionContactReconstruction.prefixContactExpansion
                (output.word.trace leaf.1) input.presentations p.epsilon original) *
              emptyEndRestB p hd two f0 finite output leaf select noTwo choices orientations theta
                beta Bq alpha Cv (targetEmptyB output leaf) original *
              (ledgerAssignmentB output leaf select).weight (terminalIndexB output leaf select)
                original))
          1 (GeneralCutRawStateRecovery.recoverOriginalCutPair
            (terminalRemainderB output leaf select noTwo).data
            (terminalRemainderB output leaf select noTwo).wf ∅ d (0, child)) := by
        refine good.mono _ _ (fun _ original => ?_) _ _
        rw [factor original, mul_left_comm, mul_comm _ ((allEdgeCellCore output leaf).indicator _ _ *
          _ * _)]
        exact mul_le_mul' le_rfl (free_integral_le p hd two f0 finite output leaf select noTwo
          beta alpha Cv Cx CxNonnegative q ell before highest radiusBound small P hPiff original)
    _ = ((∏ i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd,
              ⨆ z, emptyEndFactorB p hd two f0 finite output leaf beta alpha Cv
                (freeTargetEdgeB output leaf select noTwo i) z) *
            ENNReal.ofReal (emptyEndMass d p.epsilon Cx Cv ^
                RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
              (2 * RawIncidence.farThreshold d p.epsilon) ^ (matchedLinksB output leaf).card)) *
          (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
            orientations schedule theta beta q ell before highest
            (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)).1.lift
            (fun _ original => (allEdgeCellCore output leaf).indicator (fun _ => (1 : ℝ≥0∞))
              (ActualODeletionContactReconstruction.prefixContactExpansion
                (output.word.trace leaf.1) input.presentations p.epsilon original) *
              emptyEndRestB p hd two f0 finite output leaf select noTwo choices orientations theta
                beta Bq alpha Cv (targetEmptyB output leaf) original *
              (ledgerAssignmentB output leaf select).weight (terminalIndexB output leaf select)
                original)
            1 (GeneralCutRawStateRecovery.recoverOriginalCutPair
              (terminalRemainderB output leaf select noTwo).data
              (terminalRemainderB output leaf select noTwo).wf ∅ d (0, child)) :=
        good.finite_mul _ finiteCost _ _ _
    _ ≤ ENNReal.ofReal (emptyEndMass d p.epsilon Cx Cv ^
          RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
        (2 * RawIncidence.farThreshold d p.epsilon) ^ (matchedLinksB output leaf).card) * C := by
        rw [mul_comm (∏ i : (terminalFreeB output leaf select noTwo).incidence.BottomEnd, _) _,
          mul_assoc]
        exact mul_le_mul' le_rfl supBound

end Terminal


/-! ## The terminal integration of the matched empty ends -/

section Matched

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **`MatchedEmptyTerminalAtB` at incoming-witness choices with the ledger
weight**: the source of `R_N` splits into the piece and the empty ends; for a
fixed piece state the empty ends are integrated inside the lift
(`terminal_free_lift_le`), and the piece weight carries its normalized mass. -/
theorem matchedEmptyTerminalAt_ledger (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (splices : (output.word.trace leaf.1).SplicesNoEmptyEnd)
    (cellInvariant : CellEmptyInvariantB output leaf)
    (beta : ℝ) (betaNonnegative : 0 ≤ beta) (Bq gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) (Cv Cx : ℝ)
    (CxNonnegative : 0 ≤ Cx)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (small : p.epsilon ≤ Real.exp (-(emptyThreshold d)))
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (witness : IncomingWitnessB (outputCoSpineBCore output leaf select noTwo).2 choices
      orientations)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) :
    MatchedEmptyTerminalAtB p hd two f0 finite output leaf select noTwo beta Bq gamma q ell
      before highest Cv Cx alpha choices orientations schedule theta
      ((ledgerAssignmentB output leaf select).weight
        ((refinePlanB select (outputMolecule output.word leaf)).length - 1)) := by
  intro ψ measurableψ m mNonnegative mass C inventory
  have positive : 0 < p.epsilon := p.epsilon_positive
  have unaffected := terminal_unaffectedB output leaf select noTwo
  have good := (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta q ell before highest (terminalIndexB output leaf select)
    (terminalIndexB_guard output leaf select)).2
  have measurableG := measurable_speedGaussianB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta Bq alpha Cv q ell before highest
  have measurableH := (ledgerAssignmentB output leaf select).measurable_weight
    (terminalIndexB output leaf select)
  have measurableL : Measurable (fun original : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence =>
        ∏ l ∈ matchedLinksB output leaf, linkFactorB output leaf l original) :=
    Finset.measurable_prod _ fun l _ => measurable_linkFactorB output leaf l
  have measurableLift : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
      (terminalRemainderB output leaf select noTwo).data.incidence =>
      (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta q ell before highest
          (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)).1.lift
          (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output
            leaf select noTwo choices orientations schedule theta beta Bq alpha Cv original *
              ((ledgerAssignmentB output leaf select).weight (terminalIndexB output leaf select)
                original * ∏ l ∈ matchedLinksB output leaf, linkFactorB output leaf l original))
          1 state) :=
    (good.joint_measurable _ ((measurableG.comp measurable_snd).mul
      ((measurableH.comp measurable_snd).mul (measurableL.comp measurable_snd)))).comp
        (measurable_const.prodMk measurable_id)
  have measurableIntegrand : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
      (terminalRemainderB output leaf select noTwo).data.incidence =>
      ψ (ThirtyThreeB.leafReader (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅ d state) *
      (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta q ell before highest
          (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)).1.lift
          (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output
            leaf select noTwo choices orientations schedule theta beta Bq alpha Cv original *
              ((ledgerAssignmentB output leaf select).weight (terminalIndexB output leaf select)
                original * ∏ l ∈ matchedLinksB output leaf, linkFactorB output leaf l original))
          1 state) :=
    (measurableψ.comp (ThirtyThreeB.measurable_leafReader
      (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ d)).mul measurableLift
  haveI : SFinite (actualSource (terminalFreeB output leaf select noTwo)
      (generalCutOutputData_wellFormed _ _ ∅ true) d p.epsilon) :=
    RawIncidence.Definition73AtomLinearization.sFinite_definition73ScheduledRegularJointMeasure
      _ _ _
  haveI : SFinite (actualSource (terminalPieceB output leaf select noTwo)
      (generalCutOutputData_wellFormed (terminalRemainderB output leaf select noTwo).data
        (terminalRemainderB output leaf select noTwo).wf ∅ false) d p.epsilon) :=
    RawIncidence.Definition73AtomLinearization.sFinite_definition73ScheduledRegularJointMeasure
      _ _ _
  -- the split of the source of `R_N`
  rw [MixedFixedRootComposition.lintegral_actualSource_unaffected
    (terminalRemainderB output leaf select noTwo).data
    (terminalRemainderB output leaf select noTwo).wf ∅ unaffected d p.epsilon measurableIntegrand,
    lintegral_lintegral_swap (Measurable.aemeasurable ?_)]
  swap
  · exact measurableIntegrand.comp (GeneralCutRawStateRecovery.measurable_recoverOriginalCutPair
      (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ d)
  have readPiece : ∀ free child, ψ (ThirtyThreeB.leafReader
      (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ d
      (GeneralCutRawStateRecovery.recoverOriginalCutPair
        (terminalRemainderB output leaf select noTwo).data
        (terminalRemainderB output leaf select noTwo).wf ∅ d (free, child))) = ψ child :=
    fun free child => by
      rw [leafReader_recover_of_unaffected _ _ ∅ unaffected d free child]
  have inner : ∀ child, ∫⁻ free, ψ (ThirtyThreeB.leafReader
      (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ d
      (GeneralCutRawStateRecovery.recoverOriginalCutPair
        (terminalRemainderB output leaf select noTwo).data
        (terminalRemainderB output leaf select noTwo).wf ∅ d (free, child))) *
      (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta q ell before highest
          (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)).1.lift
          (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output
            leaf select noTwo choices orientations schedule theta beta Bq alpha Cv original *
              ((ledgerAssignmentB output leaf select).weight (terminalIndexB output leaf select)
                original * ∏ l ∈ matchedLinksB output leaf, linkFactorB output leaf l original))
          1 (GeneralCutRawStateRecovery.recoverOriginalCutPair
            (terminalRemainderB output leaf select noTwo).data
            (terminalRemainderB output leaf select noTwo).wf ∅ d (free, child))
        ∂actualSource (terminalFreeB output leaf select noTwo)
          (generalCutOutputData_wellFormed _ _ ∅ true) d p.epsilon =
      ψ child * ∫⁻ free, (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
          choices orientations schedule theta beta q ell before highest
          (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)).1.lift
          (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output
            leaf select noTwo choices orientations schedule theta beta Bq alpha Cv original *
              ((ledgerAssignmentB output leaf select).weight (terminalIndexB output leaf select)
                original * ∏ l ∈ matchedLinksB output leaf, linkFactorB output leaf l original))
          1 (GeneralCutRawStateRecovery.recoverOriginalCutPair
            (terminalRemainderB output leaf select noTwo).data
            (terminalRemainderB output leaf select noTwo).wf ∅ d (free, child))
        ∂actualSource (terminalFreeB output leaf select noTwo)
          (generalCutOutputData_wellFormed _ _ ∅ true) d p.epsilon := by
    intro child
    simp_rw [readPiece]
    exact lintegral_const_mul _ (measurableLift.comp
      ((GeneralCutRawStateRecovery.measurable_recoverOriginalCutPair _ _ ∅ d).comp
        (measurable_id.prodMk measurable_const)))
  rw [lintegral_congr inner]
  have freeBound := terminal_free_lift_le p hd two f0 finite output leaf select noTwo choices
    orientations witness schedule theta beta betaNonnegative Bq gamma gammaNonnegative q ell
    before highest alpha Cv Cx CxNonnegative radiusBound small splices cellInvariant C inventory
  have split := MoleculeData.GeneralCutOutputNormalization.generalCutOutput_associatedEpsilonFactor_mul
    (terminalRemainderB output leaf select noTwo).data
    (terminalRemainderB output leaf select noTwo).wf ∅ d positive.ne'
  have freeNonnegative : 0 ≤ definition73AssociatedEpsilonFactor d
      (terminalFreeB output leaf select noTwo).incidence p.epsilon := zpow_nonneg positive.le _
  have massNonnegative := emptyEndMass_nonneg d positive Cx Cv
  have farNonnegative : 0 ≤ RawIncidence.farThreshold d p.epsilon :=
    (farThreshold_pos positive).le
  have costNonnegative : 0 ≤ emptyEndMass d p.epsilon Cx Cv ^
      RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
    (2 * RawIncidence.farThreshold d p.epsilon) ^ (matchedLinksB output leaf).card :=
    mul_nonneg (pow_nonneg massNonnegative _) (pow_nonneg (mul_nonneg zero_le_two farNonnegative) _)
  rw [← split, ENNReal.ofReal_mul freeNonnegative]
  calc ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (terminalFreeB output leaf select noTwo).incidence p.epsilon) *
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (terminalPieceB output leaf select noTwo).incidence p.epsilon) *
        ∫⁻ child, ψ child * ∫⁻ free, _ ∂_ ∂_
      = ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (terminalPieceB output leaf select noTwo).incidence p.epsilon) *
        ∫⁻ child, ψ child * (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (terminalFreeB output leaf select noTwo).incidence p.epsilon) *
          ∫⁻ free, (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
            choices orientations schedule theta beta q ell before highest
            (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)).1.lift
            (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output
              leaf select noTwo choices orientations schedule theta beta Bq alpha Cv original *
                ((ledgerAssignmentB output leaf select).weight (terminalIndexB output leaf select)
                  original * ∏ l ∈ matchedLinksB output leaf, linkFactorB output leaf l original))
            1 (GeneralCutRawStateRecovery.recoverOriginalCutPair
              (terminalRemainderB output leaf select noTwo).data
              (terminalRemainderB output leaf select noTwo).wf ∅ d (free, child))
          ∂actualSource (terminalFreeB output leaf select noTwo)
            (generalCutOutputData_wellFormed _ _ ∅ true) d p.epsilon)
        ∂actualSource (terminalPieceB output leaf select noTwo)
          (generalCutOutputData_wellFormed (terminalRemainderB output leaf select noTwo).data
            (terminalRemainderB output leaf select noTwo).wf ∅ false) d p.epsilon := by
        rw [mul_comm (ENNReal.ofReal _) (ENNReal.ofReal _), mul_assoc,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        refine lintegral_congr fun child => ?_
        ring
    _ ≤ ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (terminalPieceB output leaf select noTwo).incidence p.epsilon) *
        ∫⁻ child, ψ child * (ENNReal.ofReal (emptyEndMass d p.epsilon Cx Cv ^
            RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
          (2 * RawIncidence.farThreshold d p.epsilon) ^ (matchedLinksB output leaf).card) * C)
        ∂actualSource (terminalPieceB output leaf select noTwo)
          (generalCutOutputData_wellFormed (terminalRemainderB output leaf select noTwo).data
            (terminalRemainderB output leaf select noTwo).wf ∅ false) d p.epsilon :=
        mul_le_mul' le_rfl (lintegral_mono fun child => mul_le_mul' le_rfl (freeBound child))
    _ = (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (terminalPieceB output leaf select noTwo).incidence p.epsilon) *
        ∫⁻ child, ψ child ∂actualSource (terminalPieceB output leaf select noTwo)
          (generalCutOutputData_wellFormed (terminalRemainderB output leaf select noTwo).data
            (terminalRemainderB output leaf select noTwo).wf ∅ false) d p.epsilon) *
        (ENNReal.ofReal (emptyEndMass d p.epsilon Cx Cv ^
            RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
          (2 * RawIncidence.farThreshold d p.epsilon) ^ (matchedLinksB output leaf).card) * C) := by
        rw [lintegral_mul_const _ measurableψ, mul_assoc]
    _ ≤ ENNReal.ofReal m * (ENNReal.ofReal (emptyEndMass d p.epsilon Cx Cv ^
            RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
          (2 * RawIncidence.farThreshold d p.epsilon) ^ (matchedLinksB output leaf).card) * C) :=
        mul_le_mul' mass le_rfl
    _ = ENNReal.ofReal (m * emptyEndMass d p.epsilon Cx Cv ^
            RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
          (2 * RawIncidence.farThreshold d p.epsilon) ^ (matchedLinksB output leaf).card) * C := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul mNonnegative, mul_assoc m]

end Matched

/-! ## The theorem -/

/-- **The terminal integration of the matched empty ends at witness choices**
(`MatchedEmptyTerminalWTargetB`), for every `d ≥ 2`. -/
theorem matchedEmptyTerminalWTarget (d : ℕ) (hd : 2 ≤ d) : MatchedEmptyTerminalWTargetB d hd := by
  intro p _scale _tauOne _logGamma two f0 finite source constants input _tauSame _fA output leaf
    noTwo splices cellInvariant beta betaPositive Bq _BqNonnegative q ell before highest _T _horizon
    _solution gamma gammaNonnegative Cv _CvOne Cx CxNonnegative radiusBound threshold alpha choices
    orientations witness schedule theta
  have small : p.epsilon ≤ Real.exp (-(emptyThreshold d)) :=
    threshold.trans (Real.exp_le_exp.mpr (neg_le_neg
      ((le_max_right _ _).trans (le_max_right _ _))))
  exact matchedEmptyTerminalAt_ledger p hd two f0 finite output leaf (normalThreeSelectCore output leaf)
    noTwo splices cellInvariant beta betaPositive.le Bq gamma gammaNonnegative q ell before highest
    Cv Cx CxNonnegative radiusBound small alpha choices orientations witness schedule theta

end

end Boltzmann.Estimates.Section92ActualMatchedEmptyTerminalProof2B
