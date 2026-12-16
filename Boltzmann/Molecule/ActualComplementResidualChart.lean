module

public import Boltzmann.Molecule.ActualTerminalPartnerSourceChart
public import Boltzmann.Molecule.ActualTerminalOriginalResidualRow
public import Boltzmann.Molecule.ActualThreeComplementStrand
public import Boltzmann.Molecule.ActualThreeOriginalAtomReadback
public import Boltzmann.Molecule.Definition814DiracCopyChain

/-!
# The actual complementary O row has either no coordinate or one unit-volume residual

Use the actual whole-{3} complementary-strand classification, not an assumed
source factorization. Two split bonds read one owned original root. In the
other three cases the outgoing and incoming root tags are distinct. Splitting
the outgoing coordinate and subtracting the retained incoming spectator has
scalar one and does not change any other original root, fixed parameter or
clock. The literal original Bool row is read through C2027, not inferred from
an equality of products or compressed-edge adjacency.

The original mask is decided before a profile factor is removed: an O row is
consumed exactly when it vanishes at EVERY independent root/fixed input.
This finite-coordinate converse is proved below, not inferred from support.
No regular-contact source change, common-profile limit, or kernel-composition
law is asserted. The actual profile-integral consumer uses this source chart.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComplementResidualChart

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalPartnerSourceChart ActualTerminalClassStarSource
open ActualTerminalRootGrouping ActualTerminalStarOrigin ActualTerminalStarBlocks
open ActualNonownerNativeCopyFactor ActualThreeComplementStrand
open ActualTerminalOriginalForms ActualTerminalAllEdgeOrigin ActualTerminalLocalLaws
open ActualTerminalAtomPartition ActualTerminalOriginalResidualRow
open ActualThreeOriginalAtomReadback
open ActualTreeConsumedMasks ActualTerminalConsumedMask ActualNestedConsumedMask
open RawIncidence.OvSegment AffectedSegmentPorts OriginalChainBranchResidual

noncomputable section

attribute [local instance] Classical.propDecidable

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)

private theorem serial_ne {M : RawIncidence} (hp : M.LinePathWellFormed)
    (ha : M.ParentAcyclic) {atom : M.Atom} {first second : M.Edge}
    (serial : M.SerialAt atom first second) : first ≠ second := by
  intro equal
  subst second
  cases form : M.edgeForm first with
  | bond => exact ha.parent_ne ⟨first, form, serial.1, serial.2.1⟩ rfl
  | nonemptyEnd status =>
      obtain ⟨bottom, _, bottomSide, bottomEdge⟩ :=
        (M.edgeAtAtomOnSide_iff atom .bottom first).mp serial.1
      obtain ⟨top, _, topSide, topEdge⟩ :=
        (M.edgeAtAtomOnSide_iff atom .top first).mp serial.2.1
      have equalPorts := (Finset.card_eq_one_iff_existsUnique.mp
        (hp.nonemptyEndArity first status form)).unique
        ((M.mem_portsOfEdge first bottom).mpr bottomEdge)
        ((M.mem_portsOfEdge first top).mpr topEdge)
      rw [equalPorts] at bottomSide
      cases bottomSide.symm.trans topSide
  | emptyEnd => exact hp.not_edgeAtAtomOnSide_of_emptyEnd form atom .bottom serial.1

private theorem bond_class (c : data.incidence.MaximalOvSegment)
    (bond : OriginalBond (canonicalOriginalSegment wf.linePathWellFormed c)) :
    data.incidence.maximalOvSegmentOf bond.val.val = c := by
  have member : bond.val.val ∈ c.val := by
    rw [← canonicalOriginalSegment_edges wf.linePathWellFormed c]
    exact List.mem_toFinset.mpr
      ((mem_bondsInSegment _ bond.val).mp bond.property)
  exact (data.incidence.existsUnique_maximalOvSegment bond.val.val).unique
    (data.incidence.mem_maximalOvSegmentOf bond.val.val) member

/-- A non-split original coordinate can be separated from every distinct
edge by the ACTUAL independent root source, retaining fixed coordinates. -/
private theorem nonsplit_test_read (target : data.incidence.Edge)
    (notSplit : ¬ IsSplitBond tree target) (p q : PhasePoint 1)
    (edge : data.incidence.Edge) :
    allEdgeReader tree 1 (fun fixed => if fixed.val = target then p else q)
      (rootBlockReader tree 1
        (fun star => if star.val.val = target then p else q, fun _ => q)) edge =
      if edge = target then p else q := by
  by_cases isStar : edge ∈ data.incidence.starEdges
  · obtain ⟨block, named⟩ := (starBlockEquiv tree).surjective ⟨edge, isStar⟩
    have edgeEq := congrArg Subtype.val named
    rcases block with untouched | ⟨c, bond⟩
    · change untouched.val.val = edge at edgeEq
      rw [← edgeEq, allEdgeReader_untouched]
      rfl
    · change bond.val.val = edge at edgeEq
      have different : bond.val.val ≠ target := by
        intro equal
        apply notSplit
        rw [← equal]
        refine ⟨bond.val.property, ?_⟩
        rw [bond_class (wf := wf) c.val bond]
        exact c.property
      rw [← edgeEq, allEdgeReader_bond]
      simp only [rootBlockReader, ActualTerminalClassFamily.rootPhases, ite_eq_right different]
  · let fixed : Definition73FixedEdge data.incidence :=
      ⟨edge, (data.incidence.not_mem_starEdges_iff_mem_fixedEndEdges edge).mp isStar⟩
    exact allEdgeReader_fixed tree 1 _ _ fixed

private theorem consumed_iff_root_zero
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (coordinate : data.incidence.Atom × Bool)
    (kind : data.incidence.atomKind coordinate.1 = .O) :
    coordinate ∈ treeConsumedMask tree presentations ↔
      ∀ (fixed : Definition73FixedPhaseConfiguration 1 data.incidence)
        (roots : RootBlocks tree 1),
        branchPrintedResidual presentations 0
          (allEdgeReader tree 1 fixed (rootBlockReader tree 1 roots), fun _ => 0)
          coordinate = 0 := by
  constructor
  · intro member fixed roots
    exact rootBlockReader_consumedEquations tree 1 presentations roots fixed 0 (fun _ => 0)
      coordinate member
  · intro zero
    have different := serial_ne wf.linePathWellFormed wf.parentAcyclic
      (branch_serial presentations coordinate)
    have same (fixed : Definition73FixedPhaseConfiguration 1 data.incidence)
        (roots : RootBlocks tree 1) :
        allEdgeReader tree 1 fixed (rootBlockReader tree 1 roots)
            (branchTopEdge presentations coordinate) =
          allEdgeReader tree 1 fixed (rootBlockReader tree 1 roots)
            (branchBottomEdge presentations coordinate) := by
      have eq := zero fixed roots
      rw [branchPrintedResidual_of_overlap presentations 0 _ coordinate kind] at eq
      exact sub_eq_zero.mp eq
    have split (edge : data.incidence.Edge)
        (isEnd : edge = branchBottomEdge presentations coordinate ∨
          edge = branchTopEdge presentations coordinate) : IsSplitBond tree edge := by
      by_contra notSplit
      obtain ⟨p, q, distinct⟩ := exists_pair_ne (PhasePoint 1)
      have equal := same (fun fixed => if fixed.val = edge then p else q)
        (fun star => if star.val.val = edge then p else q, fun _ => q)
      rw [nonsplit_test_read tree edge notSplit p q,
        nonsplit_test_read tree edge notSplit p q] at equal
      rcases isEnd with rfl | rfl
      · exact distinct (by simpa only [ite_eq_left rfl, ite_eq_right different.symm, ite_true] using equal.symm)
      · exact distinct (by simpa only [ite_eq_left rfl, ite_eq_right different, ite_true] using equal)
    exact (mem_treeConsumedMask_iff_split tree presentations coordinate).mpr
      ⟨kind, (split _ (Or.inl rfl)).1, (split _ (Or.inr rfl)).1,
        (split _ (Or.inl rfl)).2⟩

private theorem native_untouched (terminal : TerminalComponent tree)
    (star : Definition73StarEdge (terminalData tree terminal).incidence)
    (edge : UntouchedOwned tree terminal)
    (original : terminalStarSigmaEquiv tree ⟨terminal, star⟩ = edge.val.val)
    (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (roots : RootBlocks tree d) (times : data.incidence.Atom → ℝ) :
    (terminalState tree d fixed (starReader tree d (rootBlockReader tree d roots), times)
      terminal).1 star.val = roots.1 edge.val := by
  rw [terminalState_phase_eq_original, terminalOriginalEdge_star, original]
  exact allEdgeReader_untouched tree d fixed (rootBlockReader tree d roots) edge.val

private theorem native_owned (terminal : TerminalComponent tree)
    (star : Definition73StarEdge (terminalData tree terminal).incidence)
    (c : OwnedClass tree terminal) (bond : BondAt tree terminal c.val)
    (original : terminalStarSigmaEquiv tree ⟨terminal, star⟩ =
      starBlockEquiv tree (Sum.inr ⟨c.val, bond.val⟩))
    (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (roots : RootBlocks tree d) (times : data.incidence.Atom → ℝ) :
    (terminalState tree d fixed (starReader tree d (rootBlockReader tree d roots), times)
      terminal).1 star.val = roots.2 c.val := by
  rw [terminalState_phase_eq_original, terminalOriginalEdge_star, original]
  exact allEdgeReader_bond tree d fixed (rootBlockReader tree d roots) c.val bond.val

private theorem complementary_tags
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (first second : Definition73StarEdge (terminalData tree terminal).incidence)
    (atom : (terminalData tree terminal).incidence.Atom)
    (kind : (terminalData tree terminal).incidence.atomKind atom = .O)
    (serial : (terminalData tree terminal).incidence.SerialAt atom first.val second.val)
    (firstDifferent : first ≠ nativeStar tree terminal copy)
    (secondDifferent : second ≠ nativeStar tree terminal copy) :
    ∃ incoming outgoing : RootCoordinate tree,
      rootCoordinateOwner tree incoming = terminal ∧
      rootCoordinateOwner tree outgoing = terminal ∧
      ∀ (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (roots : RootBlocks tree d) (times : data.incidence.Atom → ℝ),
        (terminalState tree d fixed (starReader tree d (rootBlockReader tree d roots), times)
          terminal).1 first.val = Sum.elim roots.1 roots.2 incoming ∧
        (terminalState tree d fixed (starReader tree d (rootBlockReader tree d roots), times)
          terminal).1 second.val = Sum.elim roots.1 roots.2 outgoing := by
  rcases complementary_pair_original_source tree terminal shape copy first second atom kind
      (Or.inl serial) firstDifferent secondDifferent with
    ⟨c, left, right, _, _, leftOriginal, rightOriginal, _⟩ |
      ⟨left, right, _, _, leftOriginal, rightOriginal, _⟩ |
      ⟨c, bond, untouched, _, _, leftOriginal, rightOriginal, _, _⟩ |
      ⟨untouched, c, bond, _, _, leftOriginal, rightOriginal, _, _⟩
  · refine ⟨Sum.inr c.val, Sum.inr c.val, c.property, c.property, ?_⟩
    intro d fixed roots times
    exact ⟨native_owned tree terminal first c left leftOriginal d fixed roots times,
      native_owned tree terminal second c right rightOriginal d fixed roots times⟩
  · refine ⟨Sum.inl left.val, Sum.inl right.val, left.property, right.property, ?_⟩
    intro d fixed roots times
    exact ⟨native_untouched tree terminal first left leftOriginal d fixed roots times,
      native_untouched tree terminal second right rightOriginal d fixed roots times⟩
  · refine ⟨Sum.inr c.val, Sum.inl untouched.val, c.property, untouched.property, ?_⟩
    intro d fixed roots times
    exact ⟨native_owned tree terminal first c bond leftOriginal d fixed roots times,
      native_untouched tree terminal second untouched rightOriginal d fixed roots times⟩
  · refine ⟨Sum.inl untouched.val, Sum.inr c.val, untouched.property, c.property, ?_⟩
    intro d fixed roots times
    exact ⟨native_untouched tree terminal first untouched leftOriginal d fixed roots times,
      native_owned tree terminal second c bond rightOriginal d fixed roots times⟩

/-- Split the outgoing original root coordinate, then use the exact
top-minus-bottom residual. Every other tagged root is left untouched. -/
def complementResidualChart (d : ℕ) (incoming outgoing : RootCoordinate tree)
    (different : incoming ≠ outgoing) :
    RootBlocks tree d ≃ᵐ
      PhasePoint d × ({other : RootCoordinate tree // other ≠ outgoing} → PhasePoint d) :=
  (rootCoordinateChart tree d outgoing).trans
    { toFun := fun pair => (pair.1 - pair.2 ⟨incoming, different⟩, pair.2)
      invFun := fun pair => (pair.1 + pair.2 ⟨incoming, different⟩, pair.2)
      left_inv := by intro pair; simp only [sub_add_cancel]
      right_inv := by intro pair; simp only [add_sub_cancel_right]
      measurable_toFun := by
        change Measurable (fun pair : PhasePoint d ×
          ({other : RootCoordinate tree // other ≠ outgoing} → PhasePoint d) =>
            (pair.1 - pair.2 ⟨incoming, different⟩, pair.2))
        have eval : Measurable (fun rest :
            {other : RootCoordinate tree // other ≠ outgoing} → PhasePoint d =>
              rest ⟨incoming, different⟩) := measurable_pi_apply _
        exact (measurable_fst.sub (eval.comp measurable_snd)).prodMk measurable_snd
      measurable_invFun := by
        change Measurable (fun pair : PhasePoint d ×
          ({other : RootCoordinate tree // other ≠ outgoing} → PhasePoint d) =>
            (pair.1 + pair.2 ⟨incoming, different⟩, pair.2))
        have eval : Measurable (fun rest :
            {other : RootCoordinate tree // other ≠ outgoing} → PhasePoint d =>
              rest ⟨incoming, different⟩) := measurable_pi_apply _
        exact (measurable_fst.add (eval.comp measurable_snd)).prodMk measurable_snd }

/-- Exact scalar-one original ROOT source law; spectator Pi is explicit. -/
theorem measurePreserving_complementResidualChart (d : ℕ)
    (incoming outgoing : RootCoordinate tree) (different : incoming ≠ outgoing) :
    MeasurePreserving (complementResidualChart tree d incoming outgoing different)
      (rootBlockMeasure tree d)
      ((volume : Measure (PhasePoint d)).prod
        (Measure.pi fun _ : {other : RootCoordinate tree // other ≠ outgoing} =>
          (volume : Measure (PhasePoint d)))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  let spectators := Measure.pi fun _ :
    {other : RootCoordinate tree // other ≠ outgoing} => (volume : Measure (PhasePoint d))
  letI : SigmaFinite spectators := Measure.pi.sigmaFinite _
  have shear := (MeasurePreserving.id spectators).skew_product
    (g := fun rest (phase : PhasePoint d) => phase - rest ⟨incoming, different⟩)
    (measurable_snd.sub ((measurable_pi_apply
      (⟨incoming, different⟩ : {other : RootCoordinate tree // other ≠ outgoing})).comp measurable_fst))
    (Filter.Eventually.of_forall fun rest =>
      (measurePreserving_definition814SerialResidual (rest ⟨incoming, different⟩)).map_eq)
  simpa only [complementResidualChart, MeasurableEquiv.coe_trans,
    MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Function.comp_def, Prod.swap,
    id_eq, spectators] using
    ((Measure.measurePreserving_swap).comp
    (shear.comp Measure.measurePreserving_swap)).comp
    (measurePreserving_rootCoordinateChart tree d outgoing)

/-- The inverse residual chart changes only the selected outgoing coordinate. -/
theorem complementResidualChart_inverse_readback (d : ℕ)
    (incoming outgoing : RootCoordinate tree) (different : incoming ≠ outgoing)
    (residual : PhasePoint d)
    (spectators : {other : RootCoordinate tree // other ≠ outgoing} → PhasePoint d) :
    let roots := (complementResidualChart tree d incoming outgoing different).symm
      (residual, spectators)
    Sum.elim roots.1 roots.2 outgoing = residual + spectators ⟨incoming, different⟩ ∧
      ∀ other : {other : RootCoordinate tree // other ≠ outgoing},
        Sum.elim roots.1 roots.2 other.val = spectators other := by
  dsimp only [complementResidualChart, MeasurableEquiv.trans, MeasurableEquiv.symm]
  have forward := (rootCoordinateChart tree d outgoing).apply_symm_apply
    (residual + spectators ⟨incoming, different⟩, spectators)
  rw [rootCoordinateChart_apply] at forward
  change Sum.elim
      ((rootCoordinateChart tree d outgoing).symm
        (residual + spectators ⟨incoming, different⟩, spectators)).1
      ((rootCoordinateChart tree d outgoing).symm
        (residual + spectators ⟨incoming, different⟩, spectators)).2 outgoing = _ ∧ _
  exact ⟨congrArg Prod.fst forward, fun other => congrFun (congrArg Prod.snd forward) other⟩

/-- Actual original-row application. The original mask is decided exactly:
same-root diagonal branches are consumed; every independent complementary
row has the unit-volume residual chart above. Original Bool order, the full
signed clock tuple, original fixed parameters and all other roots survive.
The two displayed slot equalities only identify actual native STAR ends;
no source, measure, row alignment or regularity premise is supplied. -/
theorem complementary_original_row_source
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (atom : (terminalData tree terminal).incidence.Atom) (branch : Bool)
    (kind : (terminalData tree terminal).incidence.atomKind atom = .O)
    (first second : Definition73StarEdge (terminalData tree terminal).incidence)
    (firstSlot : first.val = branchBottomEdge
      (terminalPresentations tree presentations terminal) (atom, branch))
    (secondSlot : second.val = branchTopEdge
      (terminalPresentations tree presentations terminal) (atom, branch))
    (firstDifferent : first ≠ nativeStar tree terminal copy)
    (secondDifferent : second ≠ nativeStar tree terminal copy) :
    let coordinate := (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩, branch)
    (coordinate ∈ treeConsumedMask tree presentations ∧
      ∀ (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (roots : RootBlocks tree d) (epsilon : ℝ) (times : data.incidence.Atom → ℝ),
        branchPrintedResidual presentations epsilon
          (allEdgeReader tree d fixed (rootBlockReader tree d roots), times) coordinate = 0) ∨
    (∃ (incoming outgoing : RootCoordinate tree) (different : incoming ≠ outgoing),
      rootCoordinateOwner tree incoming = terminal ∧
      rootCoordinateOwner tree outgoing = terminal ∧
      outgoing ≠ Sum.inr copy.1.val ∧
      coordinate ∉ treeConsumedMask tree presentations ∧
      ∀ (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (epsilon : ℝ) (times : data.incidence.Atom → ℝ) (residual : PhasePoint d)
        (spectators : {other : RootCoordinate tree // other ≠ outgoing} → PhasePoint d),
        let roots := (complementResidualChart tree d incoming outgoing different).symm
          (residual, spectators)
        branchPrintedResidual presentations epsilon
            (allEdgeReader tree d fixed (rootBlockReader tree d roots), times) coordinate = residual ∧
          (terminalState tree d fixed (starReader tree d (rootBlockReader tree d roots), times)
            terminal).1 first.val = spectators ⟨incoming, different⟩ ∧
          (terminalState tree d fixed (starReader tree d (rootBlockReader tree d roots), times)
            terminal).1 second.val = residual + spectators ⟨incoming, different⟩) := by
  dsimp only
  have serial : (terminalData tree terminal).incidence.SerialAt atom first.val second.val := by
    rw [firstSlot, secondSlot]
    exact branch_serial (terminalPresentations tree presentations terminal) (atom, branch)
  obtain ⟨incoming, outgoing, ownIncoming, ownOutgoing, read⟩ :=
    complementary_tags tree terminal shape copy first second atom kind serial
      firstDifferent secondDifferent
  have originalKind : data.incidence.atomKind
      (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩) = .O :=
    (terminalAtomSigmaEquiv_kind tree terminal atom).trans kind
  have row (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
      (roots : RootBlocks tree d) (epsilon : ℝ) (times : data.incidence.Atom → ℝ) :
      branchPrintedResidual presentations epsilon
        (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
        (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩, branch) =
        Sum.elim roots.1 roots.2 outgoing - Sum.elim roots.1 roots.2 incoming := by
    have aligned := terminal_branchResidual_eq_original tree d presentations epsilon fixed
      (starReader tree d (rootBlockReader tree d roots), times)
      (rootBlockReader_consumedEquations tree d presentations roots fixed epsilon times)
      terminal atom branch
    change branchPrintedResidual (terminalPresentations tree presentations terminal) epsilon
        (terminalState tree d fixed
          (starReader tree d (rootBlockReader tree d roots), times) terminal) (atom, branch) =
      branchPrintedResidual presentations epsilon
        (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
        (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩, branch) at aligned
    rw [← aligned, branchPrintedResidual_of_overlap _ _ _ _ kind,
      ← firstSlot, ← secondSlot, (read d fixed roots times).1, (read d fixed roots times).2]
  by_cases same : incoming = outgoing
  · subst outgoing
    have zero : ∀ d fixed roots epsilon times,
        branchPrintedResidual presentations epsilon
          (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
          (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩, branch) = 0 := by
      intro d fixed roots epsilon times
      rw [row, sub_self]
    exact Or.inl ⟨(consumed_iff_root_zero tree presentations _ originalKind).mpr
      (fun fixed roots => zero 1 fixed roots 0 (fun _ => 0)), zero⟩
  · have notConsumed :
        (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩, branch) ∉ treeConsumedMask tree presentations := by
      intro consumed
      obtain ⟨p, q, different⟩ := exists_pair_ne (PhasePoint 1)
      let residual := p - q
      have nonzero : residual ≠ 0 := sub_ne_zero.mpr different
      let spectators : {other : RootCoordinate tree // other ≠ outgoing} → PhasePoint 1 := fun _ => 0
      let roots := (complementResidualChart tree 1 incoming outgoing same).symm (residual, spectators)
      have zero := rootBlockReader_consumedEquations tree 1 presentations roots (fun _ => 0)
        0 (fun _ => 0) _ consumed
      have decoder := complementResidualChart_inverse_readback tree 1 incoming outgoing same
        residual spectators
      rw [row, decoder.1, decoder.2 ⟨incoming, same⟩, add_sub_cancel_right] at zero
      exact nonzero zero
    have notCopy : outgoing ≠ Sum.inr copy.1.val := by
      intro equal
      apply copy.1.property
      exact (congrArg (rootCoordinateOwner tree) equal).symm.trans ownOutgoing
    refine Or.inr ⟨incoming, outgoing, same, ownIncoming, ownOutgoing, notCopy, notConsumed, ?_⟩
    intro d fixed epsilon times residual spectators
    let roots := (complementResidualChart tree d incoming outgoing same).symm (residual, spectators)
    have decoder := complementResidualChart_inverse_readback tree d incoming outgoing same
      residual spectators
    refine ⟨?_, ?_, ?_⟩
    · rw [row, decoder.1, decoder.2 ⟨incoming, same⟩, add_sub_cancel_right]
    · exact (read d fixed roots times).1.trans (decoder.2 ⟨incoming, same⟩)
    · exact (read d fixed roots times).2.trans decoder.1

end

end Boltzmann.Molecule.ActualComplementResidualChart
