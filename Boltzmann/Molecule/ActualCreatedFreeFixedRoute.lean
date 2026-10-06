module

public import Boltzmann.Molecule.ActualTerminalFreeBirth
public import Boltzmann.Molecule.ActualInternalCopyRoute

/-!
# All created free labels route injectively to their actual fixed copies


At one actual general cut, a created nonempty free Output is either the
top boundary, the last selected-down boundary, or an internal omitted
simple-pair member. The map targets respectively original ordered index
zero, the last index, or that same internal index. Every target is proved
omitted and retains the SAME affected class. Endpoint injectivity and
internal-own-copy injectivity/disjointness are reused from their actual
carrier proofs, so no injectivity premise or anchor injection is added.

The map is chosen before dimension and source velocities. Its actual
phase-reader velocity equality uses the existing original affected-bond
diagonal: both reader labels are original bonds in the same affected
segment. That precise condition has an existing restored-compressed-source
producer; no global O-serial-copy premise is added. This is not an
unconditional equality for arbitrary original assignments. In particular,
the singleton-lowest-C reader keeps its genuine incoming bond anchor,
never an identified external bottom edge.

This one-cut theorem includes internal simple pairs but excludes inherited
ends by using the actual created-label carrier. It proves no recursive
exploration, terminal energy accounting, source law or global contraction.
All other edges, empty components and arbitrary selections remain intact.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCreatedFreeFixedRoute

open Classical Definition812OrderedCut
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open GeneralCutAnchors GeneralCutFixedData GeneralCutPhaseReader
open MoleculeData.GeneralCutData
open ActualTerminalFreeBirth ActualExplorationFrontier ActualInternalCopyRoute

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)
local notation "Entries" => Σ edgeClass : AffectedOriginalClass hp selection,
  CreatedFreeLabel data wellFormed selection edgeClass
local notation "Copies" => Σ edgeClass : AffectedOriginalClass hp selection,
  AffectedFixedCopy hp ha selection edgeClass

private theorem created_free_name_injective :
    Function.Injective (fun entry : Entries =>
      (createdFreeStar data wellFormed selection entry.1 entry.2).val) := by
  rintro ⟨class₁, label₁⟩ ⟨class₂, label₂⟩ equal
  have tagged := Sum.inr.inj ((generalCutEdgeNaming hp ha selection).injective equal)
  have sameClass : class₁ = class₂ := congrArg Sigma.fst tagged
  subst class₂
  have localEqual := eq_of_heq (Sigma.mk.inj tagged).2
  have outputEqual := Sum.inl.inj localEqual
  have labelEqual : label₁ = label₂ := Subtype.ext outputEqual
  subst label₂
  rfl

private theorem exists_same_class_copy (entry : Entries) :
    ∃ copy : AffectedFixedCopy hp ha selection entry.1,
      EndpointRoute data wellFormed selection
        (createdFreeStar data wellFormed selection entry.1 entry.2).val
        (generalCutEdgeNaming hp ha selection (Sum.inr ⟨entry.1, Sum.inr copy⟩)) ∨
      ∃ internal : InternalUnselected (affectedSelectedIndices hp ha selection entry.1),
        entry.2.val = Sum.inr (Sum.inr internal) ∧
        copy = ⟨internal.val, internal.property.2.2⟩ := by
  rcases entry with ⟨edgeClass, ⟨output, freeForm⟩⟩
  rcases output with down | boundary | internal
  · have noLater : ¬ (Arity.selectedBelow
        (affectedSelectedIndices hp ha selection edgeClass) down.val).Nonempty :=
      (Arity.selectedDownForm_free_iff _ down).mp freeForm
    have maximal (atom : Fin
        ((bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length + 1))
        (member : atom ∈ affectedSelectedIndices hp ha selection edgeClass) :
        atom.val ≤ down.val.val := by
      by_contra notLe
      exact noLater ⟨atom, Finset.mem_filter.mpr ⟨member, by omega⟩⟩
    have omitted : Fin.last
        (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length ∉
          affectedSelectedIndices hp ha selection edgeClass := by
      intro member
      have bound := maximal _ member
      have below := down.property.2
      simp only [Fin.val_last] at bound
      omega
    let copy : AffectedFixedCopy hp ha selection edgeClass :=
      ⟨Fin.last (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length, omitted⟩
    refine ⟨copy, Or.inl ?_⟩
    exact ⟨edgeClass, Sum.inl down, copy, rfl, rfl,
      Or.inr ⟨down, rfl, maximal, rfl⟩⟩
  · have omitted : (0 : Fin
        ((bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length + 1)) ∉
          affectedSelectedIndices hp ha selection edgeClass := by
      intro member
      have bound := anchor_le
        (affectedSelectedIndices hp ha selection edgeClass)
        (affectedSelectedIndices_nonempty hp ha selection edgeClass) member
      have positive := boundary.property
      simp only [Fin.val_zero] at bound
      omega
    let copy : AffectedFixedCopy hp ha selection edgeClass := ⟨0, omitted⟩
    refine ⟨copy, Or.inl ?_⟩
    exact ⟨edgeClass, Sum.inr (Sum.inl boundary), copy, rfl, rfl,
      Or.inl ⟨boundary, rfl, rfl⟩⟩
  · exact ⟨⟨internal.val, internal.property.2.2⟩,
      Or.inr ⟨internal, rfl, rfl⟩⟩

/-- One actual map for ALL created nonempty free labels, chosen before
source variables. Endpoint and internal alternatives are exact; velocity
readback uses the original affected-bond diagonal, not a target law. -/
theorem exists_injective_created_free_to_fixed_copy :
    ∃ route : Entries → Copies,
      Function.Injective route ∧
      (∀ entry : Entries, (route entry).1 = entry.1 ∧
        (EndpointRoute data wellFormed selection
          (createdFreeStar data wellFormed selection entry.1 entry.2).val
          (generalCutEdgeNaming hp ha selection
            (Sum.inr ⟨(route entry).1, Sum.inr (route entry).2⟩)) ∨
        ∃ internal : InternalUnselected (affectedSelectedIndices hp ha selection entry.1),
          entry.2.val = Sum.inr (Sum.inr internal) ∧
          route entry = ⟨entry.1, ⟨internal.val, internal.property.2.2⟩⟩)) ∧
      ∀ (d : ℕ) (source : Definition73AllEdgePhaseConfiguration d (M)),
        OriginalAffectedBondDiagonal hp selection d source →
        ∀ entry : Entries,
          (generalCutPhaseReader hp ha selection d source
            (createdFreeStar data wellFormed selection entry.1 entry.2).val).2 =
          (generalCutPhaseReader hp ha selection d source
            (generalCutEdgeNaming hp ha selection
              (Sum.inr ⟨(route entry).1, Sum.inr (route entry).2⟩))).2 := by
  choose copy routed using exists_same_class_copy data wellFormed selection
  let route : Entries → Copies := fun entry => ⟨entry.1, copy entry⟩
  let reached : Entries → (Whole).Edge := fun entry =>
    (createdFreeStar data wellFormed selection entry.1 entry.2).val
  let copied : Entries → (Whole).Edge := fun entry =>
    generalCutEdgeNaming hp ha selection (Sum.inr ⟨entry.1, Sum.inr (copy entry)⟩)
  have internalRead (entry : Entries)
      (internal : InternalUnselected (affectedSelectedIndices hp ha selection entry.1))
      (outputEq : entry.2.val = Sum.inr (Sum.inr internal))
      (copyEq : copy entry = ⟨internal.val, internal.property.2.2⟩) :
      reached entry = internalFreeEdge data wellFormed selection ⟨entry.1, internal⟩ ∧
      copied entry = (internalFixedCopy data wellFormed selection ⟨entry.1, internal⟩).val := by
    constructor
    · change generalCutEdgeNaming hp ha selection (Sum.inr ⟨entry.1, Sum.inl entry.2.val⟩) = _
      rw [outputEq]
      rfl
    · change generalCutEdgeNaming hp ha selection (Sum.inr ⟨entry.1, Sum.inr (copy entry)⟩) = _
      rw [copyEq]
      rfl
  refine ⟨route, ?_, ?_, ?_⟩
  · intro first second same
    have sameCopied : copied first = copied second := congrArg
      (fun target : Copies => generalCutEdgeNaming hp ha selection
        (Sum.inr ⟨target.1, Sum.inr target.2⟩)) same
    apply created_free_name_injective data wellFormed selection
    change reached first = reached second
    rcases routed first with firstEndpoint | ⟨firstInternal, firstOutput, firstCopy⟩
    · rcases routed second with secondEndpoint | ⟨secondInternal, secondOutput, secondCopy⟩
      · apply endpoint_route_left_unique data wellFormed selection firstEndpoint
        change EndpointRoute data wellFormed selection (reached second) (copied first)
        rw [sameCopied]
        exact secondEndpoint
      · have secondRead := internalRead second secondInternal secondOutput secondCopy
        apply False.elim
        apply internalFixedCopy_not_endpoint_route data wellFormed selection
          ⟨second.1, secondInternal⟩ (reached first)
        rw [← secondRead.2, ← sameCopied]
        exact firstEndpoint
    · have firstRead := internalRead first firstInternal firstOutput firstCopy
      rcases routed second with secondEndpoint | ⟨secondInternal, secondOutput, secondCopy⟩
      · apply False.elim
        apply internalFixedCopy_not_endpoint_route data wellFormed selection
          ⟨first.1, firstInternal⟩ (reached second)
        rw [← firstRead.2, sameCopied]
        exact secondEndpoint
      · have secondRead := internalRead second secondInternal secondOutput secondCopy
        have equalFixed : internalFixedCopy data wellFormed selection ⟨first.1, firstInternal⟩ =
            internalFixedCopy data wellFormed selection ⟨second.1, secondInternal⟩ := by
          apply Subtype.ext
          exact firstRead.2.symm.trans (sameCopied.trans secondRead.2)
        have equalInternal := internalFixedCopy_injective data wellFormed selection equalFixed
        exact firstRead.1.trans
          ((congrArg (internalFreeEdge data wellFormed selection) equalInternal).trans
            secondRead.1.symm)
  · intro entry
    refine ⟨rfl, ?_⟩
    rcases routed entry with endpoint | ⟨internal, outputEq, copyEq⟩
    · exact Or.inl endpoint
    · refine Or.inr ⟨internal, outputEq, ?_⟩
      change (⟨entry.1, copy entry⟩ : Copies) = _
      rw [copyEq]
  · intro d source diagonal entry
    change (generalCutPhaseReader hp ha selection d source
        (generalCutEdgeNaming hp ha selection (Sum.inr ⟨entry.1, Sum.inl entry.2.val⟩))).2 =
      (generalCutPhaseReader hp ha selection d source
        (generalCutEdgeNaming hp ha selection (Sum.inr ⟨entry.1, Sum.inr (copy entry)⟩))).2
    rw [generalCutPhaseReader_named_nonfixed, generalCutPhaseReader_named_new_fixed]
    exact congrArg Prod.snd (diagonal entry.1 _ _)

end

end Boltzmann.Molecule.ActualCreatedFreeFixedRoute
