module

public import Boltzmann.HardSphere.Section5CanonicalPhysicalPresentation

/-!
# Complete actual paper weight on physical subset presentations

All three original factors reduce to BODY times existence of genuinely
ordered O contacts. Canonical physical presentation transport retains these
same contact times and the literal original order, on arbitrary subsets.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {d N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : ℝ≥0)
  (indexing : Definition57ExactPaperOAtomIndexing M)

/-- Existence of original ordered contacts, with genuine interaction
contexts at every O atom and the molecule's own literal order. -/
def paperOrderedContactEvent (initial : Definition51FullConfiguration d N) : Prop :=
  ∃ times : PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing,
    Definition57OverlapOrderEvent M times.overlapTime

/-- The complete actual three-factor weight equals BODY times its genuine
ordered-contact event on one original-input conull set. -/
theorem ae_paperWeight_eq_body_mul_orderedContact :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      paperWeight M boundary hd positive Lambda Gamma tau initial indexing =
        clusterSupportIndicator M boundary hd positive Lambda Gamma tau initial *
          definition57PropositionIndicator
            (paperOrderedContactEvent M boundary hd positive Lambda Gamma tau indexing initial) := by
  filter_upwards [ae_paperWeight_eq_atRealization M boundary hd positive Lambda Gamma tau indexing]
    with initial read
  by_cases ordered : paperOrderedContactEvent M boundary hd positive Lambda Gamma tau indexing initial
  · obtain ⟨times, order⟩ := ordered
    have pairs : (∏ pair, definition57PropositionIndicator
        (JoinedPairInteractionEvent M boundary hd positive Lambda Gamma tau initial pair)) = 1 := by
      apply Finset.prod_eq_one
      intro pair _
      exact (definition57PropositionIndicator_eq_one_iff _).mpr (times.pairEvent pair)
    rw [read times, paperWeightAtRealization, pairs,
      (definition57PropositionIndicator_eq_one_iff _).mpr order,
      (definition57PropositionIndicator_eq_one_iff _).mpr ⟨times, order⟩, mul_one, mul_one]
  · rw [(definition57PropositionIndicator_eq_zero_iff _).mpr ordered, mul_zero]
    by_cases existsTimes : Nonempty (PaperOverlapTimeRealization M boundary hd positive Lambda Gamma tau initial indexing)
    · obtain ⟨times⟩ := existsTimes
      have noOrder : ¬ Definition57OverlapOrderEvent M times.overlapTime := fun order => ordered ⟨times, order⟩
      rw [read times, paperWeightAtRealization,
        (definition57PropositionIndicator_eq_zero_iff _).mpr noOrder, mul_zero]
    · exact dite_eq_right existsTimes

variable {first second : Definition57OneLayerMolecule ell}
  (firstDeletion : AllODeletedCMolecule first.molecule.data)
  (secondDeletion : AllODeletedCMolecule second.molecule.data)
  (firstBounds : ∀ line, first.molecule.labels line ∈ Finset.Icc 1 N)
  (secondBounds : ∀ line, second.molecule.labels line ∈ Finset.Icc 1 N)
  (iso : PhysicalLabeledMoleculeIso first.molecule second.molecule)

local notation "firstBoundary" => definition57ExactCanonicalCarrierBoundary_of_labels
  first firstDeletion firstBounds first.molecule.labels.injective
local notation "secondBoundary" => definition57ExactCanonicalCarrierBoundary_of_labels
  second secondDeletion secondBounds second.molecule.labels.injective

/-- Genuine contact-time realizations transport through canonical physical
presentations, including proper particle subsets. -/
def PaperOverlapTimeRealization.canonicalPhysicalMap
    {initial : Definition51FullConfiguration d N}
    {firstIndex : Definition57ExactPaperOAtomIndexing first}
    (secondIndex : Definition57ExactPaperOAtomIndexing second)
    (times : PaperOverlapTimeRealization first firstBoundary hd positive Lambda Gamma tau initial firstIndex) :
    PaperOverlapTimeRealization second secondBoundary hd positive Lambda Gamma tau initial secondIndex := by
  let atoms := definition57ExactLayerOAtomEquiv (source := first) (target := second) iso.dataIso.incidenceIso
  have contacts (atom : Definition57LayerOAtom second) :
      ∃ context : EdgeContext hd positive Lambda Gamma tau
          (joinedPairMolecules second secondBoundary (secondIndex.joinedPair atom)) initial,
        EdgeInteraction context ((secondBoundary).joinedPair (secondIndex.joinedPair atom)).firstEdge
            ((secondBoundary).joinedPair (secondIndex.joinedPair atom)).secondEdge ∧
          EdgePrecollisionAt context ((secondBoundary).joinedPair (secondIndex.joinedPair atom)).firstEdge
            ((secondBoundary).joinedPair (secondIndex.joinedPair atom)).secondEdge
            (times.overlapTime (atoms.symm atom)) := by
    have mapped := (canonicalPhysical_joinedPairTimedEvent_iff firstDeletion secondDeletion firstBounds secondBounds
      iso hd positive Lambda Gamma tau initial (firstIndex.joinedPair (atoms.symm atom))
      (times.overlapTime (atoms.symm atom))).mp
      ⟨(times.interaction (atoms.symm atom)).context, (times.interaction (atoms.symm atom)).interaction,
        times.actualPrecollision (atoms.symm atom)⟩
    have indexRead := paperOAtomIndexing_joinedPair_presentation iso.dataIso firstIndex secondIndex (atoms.symm atom)
    change secondIndex.joinedPair (atoms (atoms.symm atom)) = _ at indexRead
    rw [atoms.apply_symm_apply] at indexRead
    rw [← indexRead] at mapped
    exact mapped
  exact {
    interaction := fun atom => ⟨Classical.choose (contacts atom), (Classical.choose_spec (contacts atom)).1⟩
    overlapTime := fun atom => times.overlapTime (atoms.symm atom)
    actualPrecollision := fun atom => (Classical.choose_spec (contacts atom)).2 }

include iso in
/-- The complete original order event is invariant under canonical
physical presentation, with no assumption about unused ambient labels. -/
theorem paperOrderedContactEvent_canonicalPhysical_iff
    (firstIndex : Definition57ExactPaperOAtomIndexing first)
    (secondIndex : Definition57ExactPaperOAtomIndexing second)
    (initial : Definition51FullConfiguration d N) :
    paperOrderedContactEvent first firstBoundary hd positive Lambda Gamma tau firstIndex initial ↔
      paperOrderedContactEvent second secondBoundary hd positive Lambda Gamma tau secondIndex initial := by
  constructor
  · rintro ⟨times, ordered⟩
    let mapped := times.canonicalPhysicalMap hd positive Lambda Gamma tau
      firstDeletion secondDeletion firstBounds secondBounds iso secondIndex
    refine ⟨mapped, (overlapOrderEvent_presentation_iff iso.dataIso times.overlapTime mapped.overlapTime ?_).mp ordered⟩
    intro atom
    exact congrArg times.overlapTime
      ((definition57ExactLayerOAtomEquiv (source := first) (target := second) iso.dataIso.incidenceIso).symm_apply_apply atom)
  · rintro ⟨times, ordered⟩
    let mapped := times.canonicalPhysicalMap hd positive Lambda Gamma tau
      secondDeletion firstDeletion secondBounds firstBounds iso.symm firstIndex
    refine ⟨mapped, (overlapOrderEvent_presentation_iff iso.symm.dataIso times.overlapTime mapped.overlapTime ?_).mp ordered⟩
    intro atom
    exact congrArg times.overlapTime
      ((definition57ExactLayerOAtomEquiv (source := second) (target := first) iso.symm.dataIso.incidenceIso).symm_apply_apply atom)

include iso in
/-- The full actual paper weight descends to physical presentations on
proper particle subsets, independently of canonical deletion choices. -/
theorem ae_canonicalPhysical_paperWeight_eq
    (firstIndex : Definition57ExactPaperOAtomIndexing first)
    (secondIndex : Definition57ExactPaperOAtomIndexing second) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      paperWeight first firstBoundary hd positive Lambda Gamma tau initial firstIndex =
        paperWeight second secondBoundary hd positive Lambda Gamma tau initial secondIndex := by
  filter_upwards [ae_paperWeight_eq_body_mul_orderedContact first firstBoundary hd positive Lambda Gamma tau firstIndex,
    ae_paperWeight_eq_body_mul_orderedContact second secondBoundary hd positive Lambda Gamma tau secondIndex]
    with initial firstRead secondRead
  rw [firstRead, secondRead,
    canonicalPhysical_clusterSupport_eq firstDeletion secondDeletion firstBounds secondBounds iso
      hd positive Lambda Gamma tau initial,
    propext (paperOrderedContactEvent_canonicalPhysical_iff hd positive Lambda Gamma tau
      firstDeletion secondDeletion firstBounds secondBounds iso firstIndex secondIndex initial)]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
