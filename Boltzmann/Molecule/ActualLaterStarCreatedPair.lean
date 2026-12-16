module

public import Boltzmann.Molecule.ActualFreeChildClassPreservation
public import Boltzmann.Molecule.ActualInheritedFreeCreatedPair
public import Boltzmann.Molecule.ActualCreatedCopyTerminalPair
public import Boltzmann.Molecule.ActualUntouchedClassSide

/-!
# Every later actual STAR of an original O-class has its own created pair

The selected-spine induction needed by the actual terminal native factors
tracks nonempty STARs, not only bonds: an original bond can become FREE.
At an unaffected cut, actual port connectivity keeps both labels on one
side and in one native class. On the free side use the proved selected-chain
preservation. On an affected fixed side the actual bond/FREE producers
construct the STAR's own new fixed partner; retained-pair induction follows
that exact pair to its terminal, independently of the other STAR.

Leaves use complete molecule components, including unrelated isolated empty
edges. No target-bond, regularity, alignment, coverage or source-law premise
is introduced. This is finite actual-carrier geometry, not a measure or
contact assertion. Ignored draft; ROOT owns compilation and promotion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLaterStarCreatedPair

open Classical ComponentRestrictionConstruction
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalStarOrigin
open ActualCreatedEventOrigin ActualCreatedFixedOrigin ActualTerminalRetainedFixed
open ActualTerminalRetainedSimplePair ActualCutCreatedSimplePair
open ActualFreeChildClassPreservation ActualInheritedFreeCreatedPair
open ActualComponentCarrierPartition ActualCutStarVectorSplit
open GeneralCutStarEmptyPreservation
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open GeneralCutStarData GeneralCutFixedData

noncomputable section

private theorem nonempty_port {M : RawIncidence} (hp : M.LinePathWellFormed)
    (edge : M.Edge) (nonempty : M.edgeForm edge ≠ .emptyEnd) :
    ∃ port : M.Port, M.portEdge port = edge := by
  cases form : M.edgeForm edge with
  | bond => exact ⟨hp.bondOrientation.portOnSide ⟨edge, form⟩ .bottom,
      hp.bondOrientation.portEdge_portOnSide ⟨edge, form⟩ .bottom⟩
  | nonemptyEnd status =>
      obtain ⟨port, member⟩ := Finset.card_pos.mp
        (show 0 < (M.portsOfEdge edge).card by rw [hp.nonemptyEndArity edge status form]; omega)
      exact ⟨port, (M.mem_portsOfEdge edge port).mp member⟩
  | emptyEnd => exact False.elim (nonempty form)

section SingleCut

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)
local notation "Out" side => MoleculeData.incidence (generalCutOutputData data wf selection side)

/-- The unaffected step retains the actual port even when the original
STAR is already FREE, which is the needed recursive generalization of bonds. -/
private theorem unaffected_star_port
    (star : Definition73StarEdge M) (nonempty : (M).edgeForm star.val ≠ .emptyEnd)
    (unaffected : ¬ OriginalClassAffected (hp) selection ((M).maximalOvSegmentOf star.val)) :
    ∃ port : (M).Port, (M).portEdge port = star.val ∧
      (Whole).portEdge port = ((generalCutStarEdgeEquiv (hp) (ha) selection).symm star).val := by
  let untouched : UntouchedOriginalEdge (hp) selection :=
    ⟨star.val, fun affected => unaffected affected.2⟩
  have nonfixed : (M).edgeForm star.val ≠ .nonemptyEnd .fixed := by
    intro fixed
    rcases ((M).mem_starEdges star.val).mp star.property with bond | free | empty
    · rw [fixed] at bond
      cases bond
    · rw [fixed] at free
      cases free
    · rw [fixed] at empty
      cases empty
  let whole := generalCutStarNamedEquiv (hp) (ha) selection
    ⟨Sum.inl untouched, nonfixed⟩
  have label : generalCutStarEdgeEquiv (hp) (ha) selection whole = star := by
    apply Subtype.ext
    exact generalCutStarEdgeEquiv_untouched (hp) (ha) selection untouched nonfixed
  obtain ⟨port, original⟩ := nonempty_port (hp) star.val nonempty
  refine ⟨port, original, ?_⟩
  rw [← label, Equiv.symm_apply_apply]
  exact (generalCutRaw_untouched_fiber (hp) (ha) selection untouched port).mpr original

private theorem whole_star_val (side : Bool) (star : Definition73StarEdge (Out side)) :
    ((generalCutStarEdgeEquiv (hp) (ha) selection).symm
      (outputOriginalStar data wf selection side star)).val =
      (generalCutOutputEdgeEquiv data wf selection side star.val).val := by
  cases side with
  | false =>
      change ((generalCutStarEdgeEquiv (hp) (ha) selection).symm
        (generalCutStarEdgeEquiv (hp) (ha) selection
          (generalCutOutputStarSumEquiv data wf selection (Sum.inr star)))).val = _
      rw [Equiv.symm_apply_apply, generalCutOutputStarSumEquiv_inr_val]
  | true =>
      change ((generalCutStarEdgeEquiv (hp) (ha) selection).symm
        (generalCutStarEdgeEquiv (hp) (ha) selection
          (generalCutOutputStarSumEquiv data wf selection (Sum.inl star)))).val = _
      rw [Equiv.symm_apply_apply, generalCutOutputStarSumEquiv_inl_val]

private theorem unaffected_children_whole_same
    (firstSide secondSide : Bool)
    (first : Definition73StarEdge (Out firstSide))
    (second : Definition73StarEdge (Out secondSide))
    (firstNonempty : (M).edgeForm (outputOriginalStar data wf selection firstSide first).val ≠ .emptyEnd)
    (secondNonempty : (M).edgeForm (outputOriginalStar data wf selection secondSide second).val ≠ .emptyEnd)
    (same : (M).SameMaximalOvSegment
      (outputOriginalStar data wf selection firstSide first).val
      (outputOriginalStar data wf selection secondSide second).val)
    (unaffected : ¬ OriginalClassAffected (hp) selection
      ((M).maximalOvSegmentOf (outputOriginalStar data wf selection secondSide second).val)) :
    (Whole).SameMaximalOvSegment
      (generalCutOutputEdgeEquiv data wf selection firstSide first.val).val
      (generalCutOutputEdgeEquiv data wf selection secondSide second.val).val := by
  have classes : (M).maximalOvSegmentOf (outputOriginalStar data wf selection firstSide first).val =
      (M).maximalOvSegmentOf (outputOriginalStar data wf selection secondSide second).val :=
    Subtype.ext (((M).maximalOvSegmentEdges_eq_iff _ _).mpr same)
  have firstUnaffected : ¬ OriginalClassAffected (hp) selection
      ((M).maximalOvSegmentOf (outputOriginalStar data wf selection firstSide first).val) := by
    simpa only [classes] using unaffected
  obtain ⟨p, pe, pw⟩ := unaffected_star_port data wf selection _ firstNonempty firstUnaffected
  obtain ⟨q, qe, qw⟩ := unaffected_star_port data wf selection _ secondNonempty unaffected
  rw [whole_star_val] at pw qw
  rw [← pw, ← qw]
  apply (ActualNestedConsumedMask.cut_sameClass_iff (hp) (ha) selection p q
    (by simpa only [pe] using firstUnaffected)).mpr
  simpa only [pe, qe] using same

private theorem affected_fixed_child_pair
    (child : Definition73StarEdge (Out false))
    (nonempty : (M).edgeForm (outputOriginalStar data wf selection false child).val ≠ .emptyEnd)
    (affected : OriginalClassAffected (hp) selection
      ((M).maximalOvSegmentOf (outputOriginalStar data wf selection false child).val)) :
    ∃ (edgeClass : AffectedOriginalClass (hp) selection)
      (copy : AffectedFixedCopy (hp) (ha) selection edgeClass) (atom : (Out false).Atom),
      (Out false).atomKind atom = .O ∧
      (Out false).SimplePairAt atom (createdFixedOutput data wf selection edgeClass copy).val
        child.val := by
  let original := outputOriginalStar data wf selection false child
  let edgeClass : AffectedOriginalClass (hp) selection := ⟨_, affected⟩
  have allocation := outputOriginalStar_side data wf selection false child
  rcases ((M).mem_starEdges original.val).mp original.property with bond | free | empty
  · let originalBond := canonicalAffectedOriginalBond (hp) selection original.val ⟨bond, affected⟩
    have originalRead : originalStarBlockEquiv (hp) selection
        (Sum.inr ⟨edgeClass, originalBond⟩) = original := by
      apply Subtype.ext
      rfl
    let assigned : BondOnSide data wf selection false edgeClass :=
      ⟨originalBond, by rw [originalRead]; exact allocation⟩
    have exactChild : starBlocksOutputEquiv data wf selection false
        (Sum.inr ⟨edgeClass, assigned⟩) = child := by
      apply (outputStarOriginalSubtypeEquiv data wf selection false).injective
      apply Subtype.ext
      exact (outputOriginalStar_bond data wf selection false edgeClass assigned).trans originalRead
    obtain ⟨copy, atom, kind, pair⟩ :=
      fixed_side_bond_has_created_simple_pair data wf selection edgeClass assigned
    rw [exactChild] at pair
    exact ⟨edgeClass, copy, atom, kind, pair⟩
  · let originalFree : {edge : (M).Edge // (M).edgeForm edge = .nonemptyEnd .free} :=
      ⟨original.val, free⟩
    have member : original.val ∈ (canonicalOriginalSegment (hp) edgeClass.val).edges := by
      apply List.mem_toFinset.mp
      rw [canonicalOriginalSegment_edges]
      exact (M).mem_maximalOvSegmentOf original.val
    have originalClass := (canonicalOriginalSegment (hp) edgeClass.val).sameMaximalOvSegment_firstEdge_of_mem member
    obtain ⟨copy, atom, kind, pair, _same, _read⟩ :=
      fixed_side_inherited_free_has_created_simple_pair data wf selection
        edgeClass originalFree originalClass allocation
    have exactChild : (outputStarOriginalSubtypeEquiv data wf selection false).symm
        ⟨original, allocation⟩ = child :=
      (outputStarOriginalSubtypeEquiv data wf selection false).symm_apply_apply child
    change (Out false).SimplePairAt atom
      (createdFixedOutput data wf selection edgeClass copy).val
      ((outputStarOriginalSubtypeEquiv data wf selection false).symm
        ⟨original, allocation⟩).val at pair
    rw [exactChild] at pair
    exact ⟨edgeClass, copy, atom, kind, pair⟩
  · exact False.elim (nonempty empty)

end SingleCut

private theorem current_fixed_pair
    (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
    (freeTree : CutTree (generalCutOutputData data wf selection true)
      (generalCutOutputData_wellFormed data wf selection true))
    (fixedTree : CutTree (generalCutOutputData data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false))
    (second : Σ terminal : TerminalComponent fixedTree,
      Definition73StarEdge (terminalData fixedTree terminal).incidence)
    (nonempty : data.incidence.edgeForm
      (outputOriginalStar data wf selection false (terminalStarSigmaEquiv fixedTree second)).val ≠ .emptyEnd)
    (affected : OriginalClassAffected wf.linePathWellFormed selection
      (data.incidence.maximalOvSegmentOf
        (outputOriginalStar data wf selection false (terminalStarSigmaEquiv fixedTree second)).val)) :
    ∃ (event : CreatedEvent (.cut selection freeTree fixedTree))
      (terminal : TerminalComponent (.cut selection freeTree fixedTree))
      (star : Definition73StarEdge (terminalData (.cut selection freeTree fixedTree) terminal).incidence)
      (fixed : Definition73FixedEdge (terminalData (.cut selection freeTree fixedTree) terminal).incidence)
      (atom : (terminalData (.cut selection freeTree fixedTree) terminal).incidence.Atom),
      terminalStarSigmaEquiv (.cut selection freeTree fixedTree) ⟨terminal, star⟩ =
        outputOriginalStar data wf selection false (terminalStarSigmaEquiv fixedTree second) ∧
      createdFixedLocation (.cut selection freeTree fixedTree) event = ⟨terminal, fixed⟩ ∧
      (terminalData (.cut selection freeTree fixedTree) terminal).incidence.atomKind atom = .O ∧
      (terminalData (.cut selection freeTree fixedTree) terminal).incidence.SimplePairAt
        atom fixed.val star.val ∧
      (terminalData (.cut selection freeTree fixedTree) terminal).incidence.SameMaximalOvSegment
        fixed.val star.val := by
  let child := terminalStarSigmaEquiv fixedTree second
  obtain ⟨edgeClass, copy, atom, kind, pair⟩ :=
    affected_fixed_child_pair data wf selection child nonempty affected
  let childFree : {edge : (generalCutOutputData data wf selection false).incidence.Edge //
      (generalCutOutputData data wf selection false).incidence.edgeForm edge = .nonemptyEnd .free} :=
    ⟨child.val, pair.2.1⟩
  obtain ⟨terminal, terminalAtom, terminalFree, terminalFixed,
    freeRoute, fixedRoute, terminalKind, terminalPair, sameClass⟩ :=
      terminal_retained_simple_pair fixedTree atom kind childFree
        (createdFixedOutput data wf selection edgeClass copy) pair
  let terminalStar : Definition73StarEdge (terminalData fixedTree terminal).incidence :=
    ⟨terminalFree.val, ((terminalData fixedTree terminal).incidence.mem_starEdges _).mpr
      (Or.inr (Or.inl terminalFree.property))⟩
  have exactRoute : (terminalStarSigmaEquiv fixedTree).symm child =
      ⟨terminal, terminalStar⟩ := freeRoute
  have childRead : terminalStarSigmaEquiv fixedTree ⟨terminal, terminalStar⟩ = child := by
    rw [← exactRoute, Equiv.apply_symm_apply]
  refine ⟨Sum.inl ⟨edgeClass, copy⟩, Sum.inr terminal, terminalStar,
    terminalFixed, terminalAtom, ?_, ?_, terminalKind, terminalPair, sameClass⟩
  · rw [terminalStarSigmaEquiv_inr, childRead]
    rfl
  · change (⟨Sum.inr (terminalRetainedFixed fixedTree
      (createdFixedOutput data wf selection edgeClass copy)).1,
      (terminalRetainedFixed fixedTree
        (createdFixedOutput data wf selection edgeClass copy)).2⟩ :
      Σ part : TerminalComponent (.cut selection freeTree fixedTree),
        Definition73FixedEdge (terminalData (.cut selection freeTree fixedTree) part).incidence) = _
    rw [fixedRoute]

private theorem later_pair
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    ∀ (first second : Σ terminal : TerminalComponent tree,
      Definition73StarEdge (terminalData tree terminal).incidence),
      data.incidence.edgeForm (terminalStarSigmaEquiv tree first).val ≠ .emptyEnd →
      data.incidence.edgeForm (terminalStarSigmaEquiv tree second).val ≠ .emptyEnd →
      data.incidence.SameMaximalOvSegment
        (terminalStarSigmaEquiv tree first).val (terminalStarSigmaEquiv tree second).val →
      terminalEquivFin tree first.1 < terminalEquivFin tree second.1 →
      ∃ (event : CreatedEvent tree) (terminal : TerminalComponent tree)
        (star : Definition73StarEdge (terminalData tree terminal).incidence)
        (fixed : Definition73FixedEdge (terminalData tree terminal).incidence)
        (atom : (terminalData tree terminal).incidence.Atom),
        terminalStarSigmaEquiv tree ⟨terminal, star⟩ = terminalStarSigmaEquiv tree second ∧
        createdFixedLocation tree event = ⟨terminal, fixed⟩ ∧
        (terminalData tree terminal).incidence.atomKind atom = .O ∧
        (terminalData tree terminal).incidence.SimplePairAt atom fixed.val star.val ∧
        (terminalData tree terminal).incidence.SameMaximalOvSegment fixed.val star.val := by
  induction tree with
  | leaf data wf =>
      intro first second _firstNonempty _secondNonempty same before
      have owner (point : Σ terminal : TerminalComponent (.leaf data wf),
          Definition73StarEdge (terminalData (.leaf data wf) terminal).incidence) :
          data.incidence.moleculeComponentOfEdge
            (terminalStarSigmaEquiv (.leaf data wf) point).val = point.1 := by
        rcases point with ⟨component, edge⟩
        change data.incidence.moleculeComponentOfEdge
          ((canonicalComponentRestrictionRealization wf {component}).edgeEquiv.symm edge.val).val = component
        have retained := ((canonicalComponentRestrictionRealization wf {component}).edgeEquiv.symm edge.val).property
        have membership : data.incidence.moleculeComponentOfEdge
            ((canonicalComponentRestrictionRealization wf {component}).edgeEquiv.symm edge.val).val ∈
              ({component} : Finset data.incidence.MoleculeComponent) :=
          (data.mem_edgesInMoleculeComponents_iff {component} _).mp retained
        exact Finset.mem_singleton.mp membership
      have equal : first.1 = second.1 := (owner first).symm.trans
        (((data.incidence.moleculeComponentOfEdge_eq_iff _ _).mpr
          same.sameDeletedCluster.sameMoleculeComponent).trans (owner second))
      rw [equal] at before
      exact False.elim (lt_irrefl _ before)
  | @cut data wf selection freeTree fixedTree ihFree ihFixed =>
      rintro ⟨firstTerminal, firstStar⟩ ⟨secondTerminal, secondStar⟩
        firstNonempty secondNonempty same before
      cases firstTerminal with
      | inl firstTerminal =>
          cases secondTerminal with
          | inl secondTerminal =>
              let firstChild := terminalStarSigmaEquiv freeTree ⟨firstTerminal, firstStar⟩
              let secondChild := terminalStarSigmaEquiv freeTree ⟨secondTerminal, secondStar⟩
              have kept := actual_free_child_same_class data wf selection
                (outputOriginalStar data wf selection true firstChild)
                (outputOriginalStar data wf selection true secondChild)
                firstNonempty secondNonempty same
                (outputOriginalStar_side data wf selection true firstChild)
                (outputOriginalStar_side data wf selection true secondChild)
              have firstExact : (outputStarOriginalSubtypeEquiv data wf selection true).symm
                  ⟨outputOriginalStar data wf selection true firstChild,
                    outputOriginalStar_side data wf selection true firstChild⟩ = firstChild :=
                (outputStarOriginalSubtypeEquiv data wf selection true).symm_apply_apply firstChild
              have secondExact : (outputStarOriginalSubtypeEquiv data wf selection true).symm
                  ⟨outputOriginalStar data wf selection true secondChild,
                    outputOriginalStar_side data wf selection true secondChild⟩ = secondChild :=
                (outputStarOriginalSubtypeEquiv data wf selection true).symm_apply_apply secondChild
              dsimp only at kept
              rw [firstExact, secondExact] at kept
              have firstChildNonempty :=
                (generalCutOutputOriginalStarSumEquiv_ne_emptyEnd_iff data wf selection
                  (Sum.inl firstChild)).mpr firstNonempty
              have secondChildNonempty :=
                (generalCutOutputOriginalStarSumEquiv_ne_emptyEnd_iff data wf selection
                  (Sum.inl secondChild)).mpr secondNonempty
              have childBefore : terminalEquivFin freeTree firstTerminal <
                  terminalEquivFin freeTree secondTerminal := before
              obtain ⟨event, terminal, star, fixed, atom, readback, location, kind, pair, native⟩ :=
                ihFree ⟨firstTerminal, firstStar⟩ ⟨secondTerminal, secondStar⟩
                  firstChildNonempty secondChildNonempty kept.2.2 childBefore
              refine ⟨Sum.inr (Sum.inl event), Sum.inl terminal, star, fixed, atom,
                ?_, ?_, kind, pair, native⟩
              · rw [terminalStarSigmaEquiv_inl, terminalStarSigmaEquiv_inl, readback]
              · change (⟨Sum.inl (createdFixedLocation freeTree event).1,
                  (createdFixedLocation freeTree event).2⟩ :
                  Σ part : TerminalComponent (.cut selection freeTree fixedTree),
                    Definition73FixedEdge (terminalData (.cut selection freeTree fixedTree) part).incidence) = _
                rw [location]
          | inr secondTerminal =>
              let firstChild := terminalStarSigmaEquiv freeTree ⟨firstTerminal, firstStar⟩
              let secondChild := terminalStarSigmaEquiv fixedTree ⟨secondTerminal, secondStar⟩
              by_cases affected : OriginalClassAffected wf.linePathWellFormed selection
                  (data.incidence.maximalOvSegmentOf
                    (outputOriginalStar data wf selection false secondChild).val)
              · exact current_fixed_pair data wf selection freeTree fixedTree
                  ⟨secondTerminal, secondStar⟩ secondNonempty affected
              · have wholeSame := unaffected_children_whole_same data wf selection true false
                  firstChild secondChild firstNonempty secondNonempty same affected
                have allocation := generalCutEdgeFree_iff_of_sameComponent data wf selection
                  wholeSame.sameDeletedCluster.sameMoleculeComponent
                have firstAllocation := generalCutOutputEdgeEquiv_allocation data wf selection true firstChild.val
                have secondAllocation := generalCutOutputEdgeEquiv_allocation data wf selection false secondChild.val
                have freeFirst := of_decide_eq_true firstAllocation
                have notFreeSecond := of_decide_eq_false secondAllocation
                exact False.elim (notFreeSecond (allocation.mp freeFirst))
      | inr firstTerminal =>
          cases secondTerminal with
          | inl secondTerminal =>
              have reversed := free_before_fixed selection freeTree fixedTree secondTerminal firstTerminal
              exact False.elim (lt_asymm before reversed)
          | inr secondTerminal =>
              let firstChild := terminalStarSigmaEquiv fixedTree ⟨firstTerminal, firstStar⟩
              let secondChild := terminalStarSigmaEquiv fixedTree ⟨secondTerminal, secondStar⟩
              by_cases affected : OriginalClassAffected wf.linePathWellFormed selection
                  (data.incidence.maximalOvSegmentOf
                    (outputOriginalStar data wf selection false secondChild).val)
              · exact current_fixed_pair data wf selection freeTree fixedTree
                  ⟨secondTerminal, secondStar⟩ secondNonempty affected
              · have wholeSame := unaffected_children_whole_same data wf selection false false
                  firstChild secondChild firstNonempty secondNonempty same affected
                let r := generalCutOutputRealization data wf selection false
                have childSame := r.sameMaximalOvSegment_map
                  (r.edgeEquiv.symm firstChild.val).property
                  (r.edgeEquiv.symm secondChild.val).property wholeSame
                rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at childSame
                have firstChildNonempty :=
                  (generalCutOutputOriginalStarSumEquiv_ne_emptyEnd_iff data wf selection
                    (Sum.inr firstChild)).mpr firstNonempty
                have secondChildNonempty :=
                  (generalCutOutputOriginalStarSumEquiv_ne_emptyEnd_iff data wf selection
                    (Sum.inr secondChild)).mpr secondNonempty
                have childBefore : terminalEquivFin fixedTree firstTerminal <
                    terminalEquivFin fixedTree secondTerminal := by
                  change terminalCount freeTree + (terminalEquivFin fixedTree firstTerminal).val <
                    terminalCount freeTree + (terminalEquivFin fixedTree secondTerminal).val at before
                  exact Nat.lt_of_add_lt_add_left before
                obtain ⟨event, terminal, star, fixed, atom, readback, location, kind, pair, native⟩ :=
                  ihFixed ⟨firstTerminal, firstStar⟩ ⟨secondTerminal, secondStar⟩
                    firstChildNonempty secondChildNonempty childSame childBefore
                refine ⟨Sum.inr (Sum.inr event), Sum.inr terminal, star, fixed, atom,
                  ?_, ?_, kind, pair, native⟩
                · rw [terminalStarSigmaEquiv_inr, terminalStarSigmaEquiv_inr, readback]
                · change (⟨Sum.inr (createdFixedLocation fixedTree event).1,
                    (createdFixedLocation fixedTree event).2⟩ :
                    Σ part : TerminalComponent (.cut selection freeTree fixedTree),
                      Definition73FixedEdge (terminalData (.cut selection freeTree fixedTree) part).incidence) = _
                  rw [location]

/-- The later actual STAR in one original maximal O-class has its OWN
created fixed edge in an actual native terminal O simple pair. Both exact
locations are returned through the existing literal carrier maps, before
any coordinate or measure is supplied. Original bonds that become FREE
remain covered, and no global coverage hypothesis is assumed. -/
theorem later_star_has_created_pair
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (first second : Definition73StarEdge data.incidence)
    (firstNonempty : data.incidence.edgeForm first.val ≠ .emptyEnd)
    (secondNonempty : data.incidence.edgeForm second.val ≠ .emptyEnd)
    (same : data.incidence.SameMaximalOvSegment first.val second.val)
    (before : terminalEquivFin tree ((terminalStarSigmaEquiv tree).symm first).1 <
      terminalEquivFin tree ((terminalStarSigmaEquiv tree).symm second).1) :
    ∃ (event : CreatedEvent tree) (terminal : TerminalComponent tree)
      (star : Definition73StarEdge (terminalData tree terminal).incidence)
      (fixed : Definition73FixedEdge (terminalData tree terminal).incidence)
      (atom : (terminalData tree terminal).incidence.Atom),
      (terminalStarSigmaEquiv tree).symm second = ⟨terminal, star⟩ ∧
      createdFixedLocation tree event = ⟨terminal, fixed⟩ ∧
      (terminalData tree terminal).incidence.atomKind atom = .O ∧
      (terminalData tree terminal).incidence.SimplePairAt atom fixed.val star.val ∧
      (terminalData tree terminal).incidence.SameMaximalOvSegment fixed.val star.val := by
  obtain ⟨event, terminal, star, fixed, atom, readback, location, kind, pair, native⟩ :=
    later_pair tree ((terminalStarSigmaEquiv tree).symm first)
      ((terminalStarSigmaEquiv tree).symm second)
      (by simpa only [Equiv.apply_symm_apply] using firstNonempty)
      (by simpa only [Equiv.apply_symm_apply] using secondNonempty)
      (by simpa only [Equiv.apply_symm_apply] using same) before
  refine ⟨event, terminal, star, fixed, atom, ?_, location, kind, pair, native⟩
  apply (terminalStarSigmaEquiv tree).injective
  exact readback.symm

end

end Boltzmann.Molecule.ActualLaterStarCreatedPair
