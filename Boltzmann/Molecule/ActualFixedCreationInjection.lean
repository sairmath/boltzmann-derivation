module

public import Boltzmann.Molecule.Definition818ActualCreatedEventOrigin
public import Mathlib.Data.Sum.Basic

/-!
# Actual fixed creation events never collide with retained fixed origins


A private decoder follows the existing actual terminal fixed carriers
back through their literal free/fixed child. Child-original fixed edges
are decoded by the existing whole-cut fixed-edge equivalence; child
creation events keep their exact branch tags. The resulting tag is
either an original fixed edge or the complete actual cut-node/class/copy
creation event. Readback proves a left inverse to the joint routing.

Thus different creation events have different terminal fixed positions,
and none occupies a retained original fixed position. All terminal
components, arbitrary cut selections and original fixed ends remain.
No phase assignment, source premise, fullness or atom-kind assumption is
used. In particular no injectivity is claimed for createdStarLocation:
distinct fixed copies can still read the same earlier anchor.

This is the tree-wide fixed-origin nonduplication prerequisite for the
printed Proposition 9.9 exploration, not the consume-once C-pair energy
invariant, a G-to-F contraction, or a Y-volume estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedCreationInjection

open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualCreatedEventOrigin ActualCreatedFixedOrigin ActualTerminalRetainedFixed
open ActualComponentFixedPartition
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOrderedCoordinates
open RawIncidence.OvSegment.GeneralCutFixedData

noncomputable section

private def fixedOriginDecode {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) :
    (Σ terminal : TerminalComponent tree,
      Definition73FixedEdge (terminalData tree terminal).incidence) →
      Definition73FixedEdge data.incidence ⊕ CreatedEvent tree :=
  match tree with
  | .leaf data wellFormed => fun located =>
      Sum.inl (fixedSigmaEquiv data wellFormed located)
  | .cut selection free fixed => fun located =>
      match located with
      | ⟨Sum.inl terminal, edge⟩ =>
          match fixedOriginDecode free ⟨terminal, edge⟩ with
          | Sum.inl inherited =>
              Sum.map id Sum.inl
                (generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
                  wellFormed.parentAcyclic selection
                  (generalCutOutputFixedEdge data wellFormed selection true inherited))
          | Sum.inr event => Sum.inr (Sum.inr (Sum.inl event))
      | ⟨Sum.inr terminal, edge⟩ =>
          match fixedOriginDecode fixed ⟨terminal, edge⟩ with
          | Sum.inl inherited =>
              Sum.map id Sum.inl
                (generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
                  wellFormed.parentAcyclic selection
                  (generalCutOutputFixedEdge data wellFormed selection false inherited))
          | Sum.inr event => Sum.inr (Sum.inr (Sum.inr event))

private theorem fixedOriginDecode_retained
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) :
    ∀ original : Definition73FixedEdge data.incidence,
      fixedOriginDecode tree (terminalRetainedFixed tree original) = Sum.inl original := by
  induction tree with
  | leaf data wellFormed =>
      intro original
      change Sum.inl (fixedSigmaEquiv data wellFormed
        ((fixedSigmaEquiv data wellFormed).symm original)) = Sum.inl original
      rw [Equiv.apply_symm_apply]
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro original
      rw [terminalRetainedFixed_cut]
      cases route : (generalCutOutputFixedSumEquiv data wellFormed selection).symm
          ((generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
            wellFormed.parentAcyclic selection).symm (Sum.inl original)) with
      | inl child =>
          have whole : generalCutOutputFixedEdge data wellFormed selection true child =
              (generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
                wellFormed.parentAcyclic selection).symm (Sum.inl original) := by
            calc
              _ = generalCutOutputFixedSumEquiv data wellFormed selection (Sum.inl child) := by
                apply Subtype.ext
                exact (generalCutOutputFixedSumEquiv_inl_val
                  data wellFormed selection child).symm
              _ = _ := by
                rw [← route]
                exact (generalCutOutputFixedSumEquiv data wellFormed selection).apply_symm_apply _
          change (match fixedOriginDecode free (terminalRetainedFixed free child) with
            | Sum.inl inherited => Sum.map id Sum.inl
                (generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
                  wellFormed.parentAcyclic selection
                  (generalCutOutputFixedEdge data wellFormed selection true inherited))
            | Sum.inr event => Sum.inr (Sum.inr (Sum.inl event))) = Sum.inl original
          rw [ihFree child]
          change Sum.map id Sum.inl
            (generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
              wellFormed.parentAcyclic selection
              (generalCutOutputFixedEdge data wellFormed selection true child)) = Sum.inl original
          rw [whole, Equiv.apply_symm_apply]
          rfl
      | inr child =>
          have whole : generalCutOutputFixedEdge data wellFormed selection false child =
              (generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
                wellFormed.parentAcyclic selection).symm (Sum.inl original) := by
            calc
              _ = generalCutOutputFixedSumEquiv data wellFormed selection (Sum.inr child) := by
                apply Subtype.ext
                exact (generalCutOutputFixedSumEquiv_inr_val
                  data wellFormed selection child).symm
              _ = _ := by
                rw [← route]
                exact (generalCutOutputFixedSumEquiv data wellFormed selection).apply_symm_apply _
          change (match fixedOriginDecode fixed (terminalRetainedFixed fixed child) with
            | Sum.inl inherited => Sum.map id Sum.inl
                (generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
                  wellFormed.parentAcyclic selection
                  (generalCutOutputFixedEdge data wellFormed selection false inherited))
            | Sum.inr event => Sum.inr (Sum.inr (Sum.inr event))) = Sum.inl original
          rw [ihFixed child]
          change Sum.map id Sum.inl
            (generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
              wellFormed.parentAcyclic selection
              (generalCutOutputFixedEdge data wellFormed selection false child)) = Sum.inl original
          rw [whole, Equiv.apply_symm_apply]
          rfl

private theorem fixedOriginDecode_created
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) :
    ∀ event : CreatedEvent tree,
      fixedOriginDecode tree (createdFixedLocation tree event) = Sum.inr event := by
  induction tree with
  | leaf data wellFormed =>
      intro event
      exact Empty.elim event
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro event
      rcases event with block | child | child
      · change (match fixedOriginDecode fixed (terminalRetainedFixed fixed
            (createdFixedOutput data wellFormed selection block.1 block.2)) with
          | Sum.inl inherited => Sum.map id Sum.inl
              (generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
                wellFormed.parentAcyclic selection
                (generalCutOutputFixedEdge data wellFormed selection false inherited))
          | Sum.inr event => Sum.inr (Sum.inr (Sum.inr event))) = Sum.inr (Sum.inl block)
        rw [fixedOriginDecode_retained]
        change Sum.map id Sum.inl
          (generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
            wellFormed.parentAcyclic selection
            (generalCutOutputFixedEdge data wellFormed selection false
              (createdFixedOutput data wellFormed selection block.1 block.2))) =
          Sum.inr (Sum.inl block)
        rw [createdFixedOutput_whole, Equiv.apply_symm_apply]
        rfl
      · change (match fixedOriginDecode free (createdFixedLocation free child) with
          | Sum.inl inherited => Sum.map id Sum.inl
              (generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
                wellFormed.parentAcyclic selection
                (generalCutOutputFixedEdge data wellFormed selection true inherited))
          | Sum.inr event => Sum.inr (Sum.inr (Sum.inl event))) =
          Sum.inr (Sum.inr (Sum.inl child))
        rw [ihFree child]
      · change (match fixedOriginDecode fixed (createdFixedLocation fixed child) with
          | Sum.inl inherited => Sum.map id Sum.inl
              (generalCutFixedEdgeEquiv wellFormed.linePathWellFormed
                wellFormed.parentAcyclic selection
                (generalCutOutputFixedEdge data wellFormed selection false inherited))
          | Sum.inr event => Sum.inr (Sum.inr (Sum.inr event))) =
          Sum.inr (Sum.inr (Sum.inr child))
        rw [ihFixed child]

/-- The actual original-fixed and creation-event routings are jointly
injective. The tags retain every cut node, affected class and local copy. -/
theorem original_and_created_location_injective
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) :
    Function.Injective (Sum.elim (terminalRetainedFixed tree) (createdFixedLocation tree)) := by
  have leftInverse : Function.LeftInverse (fixedOriginDecode tree)
      (Sum.elim (terminalRetainedFixed tree) (createdFixedLocation tree)) := by
    intro origin
    cases origin with
    | inl original => exact fixedOriginDecode_retained tree original
    | inr event => exact fixedOriginDecode_created tree event
  exact leftInverse.injective

/-- Two literal creation events cannot occupy the same terminal fixed
position, even when their associated earlier star anchors coincide. -/
theorem createdFixedLocation_injective
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) :
    Function.Injective (createdFixedLocation tree) := by
  intro first second same
  have tagged : (Sum.inr first : Definition73FixedEdge data.incidence ⊕ CreatedEvent tree) =
      Sum.inr second := original_and_created_location_injective tree same
  exact Sum.inr.inj tagged

/-- A created fixed position never coincides with the retained position
of an original fixed end. No exclusion hypothesis is needed. -/
theorem disjoint_range_createdFixedLocation_retained
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) :
    Disjoint (Set.range (createdFixedLocation tree)) (Set.range (terminalRetainedFixed tree)) := by
  apply Set.disjoint_left.mpr
  rintro position ⟨event, created⟩ ⟨original, retained⟩
  have tagged : (Sum.inr event : Definition73FixedEdge data.incidence ⊕ CreatedEvent tree) =
      Sum.inl original := original_and_created_location_injective tree (created.trans retained.symm)
  exact Sum.inr_ne_inl tagged

end

end Boltzmann.Molecule.ActualFixedCreationInjection
