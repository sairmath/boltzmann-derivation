module

public import Boltzmann.Molecule.ActualGlobalFreeFixedRoute
public import Boltzmann.Molecule.Definition814GeneralCutRegularContactSupport

/-!
# Phase readback for the SAME actual one-cut free route


The route is exactly C1776's cutFreeRoute, including its once-chosen
localCopyRoute. No new existential map or choice of birth evidence is
introduced. Inherited nonempty free ends read their original star phase
without any source condition. Created free labels read the SAME named
fixed copy on the original affected-bond diagonal. This proves full phase
equality, hence velocity equality by projection, including internal pairs.

The diagonal is supplied by original all-atom regular contact in the final
specialization. This remains a one-cut genuine-source statement; it does
not assume global node contact, independent terminal coordinates, an
anchor injection, or equality of an incoming bond with an external end.
Original fixed edges and isolated empty components remain unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCutFreeRouteReadback

open Classical Definition812OrderedCut
open ActualGlobalFreeFixedRoute ActualTerminalFreeBirth ActualCreatedFreeFixedRoute
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open GeneralCutStarData GeneralCutFixedData GeneralCutPhaseReader GeneralCutRegularContactSupport
open MoleculeData.GeneralCutData

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)
local notation "Labels" => Σ edgeClass : AffectedOriginalClass hp selection,
  CreatedFreeLabel data wellFormed selection edgeClass
local notation "Copies" => Σ edgeClass : AffectedOriginalClass hp selection,
  AffectedFixedCopy hp ha selection edgeClass

/-- The retained route reads the literal original phase, unconditionally. -/
theorem cutFreeRoute_inherited_phase (d : ℕ)
    (source : Definition73AllEdgePhaseConfiguration d (M))
    (edge : OriginalNonemptyFree (Whole)) (original : OriginalNonemptyFree (M))
    (routed : cutFreeRoute data wellFormed selection edge = Sum.inl original) :
    generalCutPhaseReader hp ha selection d source edge.val.val = source original.val.val := by
  rw [generalCutPhaseReader_star,
    (cutFreeRoute_original_iff data wellFormed selection edge original).mp routed]

private theorem local_free_classification (edge : OriginalNonemptyFree (Whole)) :
    (M).edgeForm (generalCutStarEdgeEquiv hp ha selection edge.val).val = .nonemptyEnd .free ∨
      ∃ label : Labels, edge.val = createdFreeStar data wellFormed selection label.1 label.2 := by
  rcases edge with ⟨edge, freeForm⟩
  obtain ⟨carrier, rfl⟩ := (generalCutStarNamedEquiv hp ha selection).surjective edge
  rcases carrier with ⟨untouched | ⟨edgeClass, localEdge⟩, nonfixed⟩
  · left
    rw [generalCutStarEdgeEquiv_untouched]
    change (generalCutRaw hp ha selection).edgeForm
      (generalCutEdgeNaming hp ha selection (Sum.inl untouched)) = .nonemptyEnd .free at freeForm
    rwa [generalCutRaw_untouched_edgeForm] at freeForm
  · rcases localEdge with output | copied
    · right
      change (generalCutRaw hp ha selection).edgeForm
        (generalCutEdgeNaming hp ha selection (Sum.inr ⟨edgeClass, Sum.inl output⟩)) =
          .nonemptyEnd .free at freeForm
      rw [generalCutRaw_edgeForm_named] at freeForm
      exact ⟨⟨edgeClass, ⟨output, freeForm⟩⟩, rfl⟩
    · exact False.elim (nonfixed rfl)

private theorem chosen_copy_phase (d : ℕ)
    (source : Definition73AllEdgePhaseConfiguration d (M))
    (diagonal : OriginalAffectedBondDiagonal hp selection d source) (label : Labels) :
    generalCutPhaseReader hp ha selection d source
        (createdFreeStar data wellFormed selection label.1 label.2).val =
      generalCutPhaseReader hp ha selection d source
        (generalCutEdgeNaming hp ha selection
          (Sum.inr ⟨(localCopyRoute data wellFormed selection label).1,
            Sum.inr (localCopyRoute data wellFormed selection label).2⟩)) := by
  have sameClass := ((Classical.choose_spec
    (exists_injective_created_free_to_fixed_copy data wellFormed selection)).2.1 label).1
  change (localCopyRoute data wellFormed selection label).1 = label.1 at sameClass
  generalize localCopyRoute data wellFormed selection label = target at sameClass ⊢
  rcases target with ⟨targetClass, copy⟩
  dsimp only at sameClass
  cases sameClass
  change generalCutPhaseReader hp ha selection d source
      (generalCutEdgeNaming hp ha selection (Sum.inr ⟨label.1, Sum.inl label.2.val⟩)) =
    generalCutPhaseReader hp ha selection d source
      (generalCutEdgeNaming hp ha selection (Sum.inr ⟨label.1, Sum.inr copy⟩))
  rw [generalCutPhaseReader_named_nonfixed, generalCutPhaseReader_named_new_fixed]
  exact diagonal label.1 _ _

/-- The created summand reads its SAME actual named fixed copy. Only the
original affected-bond diagonal is required, not global O-copy equations. -/
theorem cutFreeRoute_created_phase (d : ℕ)
    (source : Definition73AllEdgePhaseConfiguration d (M))
    (diagonal : OriginalAffectedBondDiagonal hp selection d source)
    (edge : OriginalNonemptyFree (Whole)) (copy : Copies)
    (routed : cutFreeRoute data wellFormed selection edge = Sum.inr copy) :
    generalCutPhaseReader hp ha selection d source edge.val.val =
      generalCutPhaseReader hp ha selection d source
        (generalCutEdgeNaming hp ha selection (Sum.inr ⟨copy.1, Sum.inr copy.2⟩)) := by
  rcases local_free_classification data wellFormed selection edge with inherited | ⟨label, readback⟩
  · let original : OriginalNonemptyFree (M) :=
      ⟨generalCutStarEdgeEquiv hp ha selection edge.val, inherited⟩
    have impossible := (cutFreeRoute_original_iff data wellFormed selection edge original).mpr rfl
    rw [routed] at impossible
    cases impossible
  · have sameEdge : edge = ⟨createdFreeStar data wellFormed selection label.1 label.2,
        (createdFreeStar_form_and_original_bond data wellFormed selection label.1 label.2).1⟩ :=
      Subtype.ext readback
    have sameRoute := cutFreeRoute_created data wellFormed selection label
    rw [← sameEdge, routed] at sameRoute
    have sameCopy := Sum.inr.inj sameRoute
    rw [sameCopy]
    simpa only [readback] using chosen_copy_phase data wellFormed selection d source diagonal label

/-- One full-phase equation for the existing chosen route; both summands
retain their original carriers and the created-copy name. -/
theorem cutFreeRoute_phase (d : ℕ)
    (source : Definition73AllEdgePhaseConfiguration d (M))
    (diagonal : OriginalAffectedBondDiagonal hp selection d source)
    (edge : OriginalNonemptyFree (Whole)) :
    generalCutPhaseReader hp ha selection d source edge.val.val =
      match cutFreeRoute data wellFormed selection edge with
      | Sum.inl original => source original.val.val
      | Sum.inr copy => generalCutPhaseReader hp ha selection d source
          (generalCutEdgeNaming hp ha selection (Sum.inr ⟨copy.1, Sum.inr copy.2⟩)) := by
  cases routed : cutFreeRoute data wellFormed selection edge with
  | inl original =>
      exact cutFreeRoute_inherited_phase data wellFormed selection d source edge original routed
  | inr copy =>
      exact cutFreeRoute_created_phase data wellFormed selection d source diagonal edge copy routed

/-- Genuine original regular-contact support supplies the diagonal itself.
The source retains all-edge phases and the same signed real atom times. -/
theorem cutFreeRoute_phase_of_regularContact (d : ℕ)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (source : Definition73AllEdgeRealAssociatedVariables d (M))
    (regular : ∀ atom : (M).Atom,
      source ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (edge : OriginalNonemptyFree (Whole)) :
    generalCutPhaseReader hp ha selection d source.1 edge.val.val =
      match cutFreeRoute data wellFormed selection edge with
      | Sum.inl original => source.1 original.val.val
      | Sum.inr copy => generalCutPhaseReader hp ha selection d source.1
          (generalCutEdgeNaming hp ha selection (Sum.inr ⟨copy.1, Sum.inr copy.2⟩)) :=
  cutFreeRoute_phase data wellFormed selection d source.1
    (originalAffectedBondDiagonal_of_regularContact hp selection d presentations epsilon source regular)
    edge

end

end Boltzmann.Molecule.ActualCutFreeRouteReadback
