module

public import Boltzmann.Molecule.ActualGlobalFreeFixedRoute
public import Boltzmann.Molecule.ActualSelectedSingletonSlots

/-!
# Actual selected opposite slots route into fixed or external inputs


The H and R slots are the literal carriers supplied by C1771. Only its
unique-fixed, opposite-free and global-star-injectivity conclusions are
used. The route itself is constructed here from the SAME C1776 joint
free-origin decoder. An inherited original nonempty free edge enters the
original end carrier. A created event enters its actual terminal fixed
location: selected locations enter H, all other locations enter the full
edge carrier of their actual bad terminal.

Injection follows from the joint origin decoder and the injectivity of
actual created fixed locations, never from the generally noninjective
shared anchor. Exact original-star and created-location equations remain
in the conclusion for subsequent readback. Choices precede all source or
velocity assignments; none occur in this theorem.

Original isolated empty ends and every bad component remain in the target
carrier, although the inherited branch here is explicitly nonempty free.
No phase equality, selected C-pair energy law, contraction, or full P9.9
conclusion is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false

namespace Boltzmann.Molecule.ActualSelectedInputRoute

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalStarOrigin ActualCreatedEventOrigin ActualFixedCreationInjection
open ActualGlobalFreeFixedRoute

noncomputable section

variable {data : MoleculeData} {wellFormed : data.WellFormed}
  (tree : CutTree data wellFormed) (selected : Finset (TerminalComponent tree))

local notation "Bad" =>
  Σ terminal : {t : TerminalComponent tree // t ∉ selected},
    (terminalData tree terminal.val).incidence.Edge
local notation "Target" => ↥selected ⊕ (↥(data.incidence.endEdges) ⊕ Bad)
local notation "LocatedEdge" =>
  Σ terminal : TerminalComponent tree, (terminalData tree terminal).incidence.Edge

private def fixedLocation
    (location : Σ terminal : TerminalComponent tree,
      Definition73FixedEdge (terminalData tree terminal).incidence) : LocatedEdge :=
  ⟨location.1, location.2.val⟩

private theorem fixedLocation_injective : Function.Injective (fixedLocation tree) := by
  rintro ⟨first, edge₁⟩ ⟨second, edge₂⟩ equal
  have same : first = second := congrArg Sigma.fst equal
  subst second
  have edges : edge₁ = edge₂ := Subtype.ext (eq_of_heq (Sigma.mk.inj equal).2)
  subst edge₂
  rfl

private def originLocation
    (origin : OriginalNonemptyFree data.incidence ⊕ CreatedEvent tree) :
    data.incidence.Edge ⊕ LocatedEdge :=
  match origin with
  | Sum.inl original => Sum.inl original.val.val
  | Sum.inr event => Sum.inr (fixedLocation tree (createdFixedLocation tree event))

private theorem originLocation_injective : Function.Injective (originLocation tree) := by
  intro first second equal
  cases first with
  | inl first =>
      cases second with
      | inl second =>
          exact congrArg Sum.inl (Subtype.ext (Subtype.ext (Sum.inl.inj equal)))
      | inr second => exact False.elim (Sum.inl_ne_inr equal)
  | inr first =>
      cases second with
      | inl second => exact False.elim (Sum.inr_ne_inl equal)
      | inr second =>
          exact congrArg Sum.inr ((createdFixedLocation_injective tree)
            ((fixedLocation_injective tree) (Sum.inr.inj equal)))

private def encodeOrigin
    (origin : OriginalNonemptyFree data.incidence ⊕ CreatedEvent tree) : Target :=
  match origin with
  | Sum.inl original =>
      Sum.inr (Sum.inl ⟨original.val.val,
        (data.incidence.mem_endEdges _).mpr (Or.inl original.property)⟩)
  | Sum.inr event =>
      let location := createdFixedLocation tree event
      if member : location.1 ∈ selected then Sum.inl ⟨location.1, member⟩
      else Sum.inr (Sum.inr ⟨⟨location.1, member⟩, location.2.val⟩)

private def targetLocation
    (H : (t : ↥selected) → Definition73FixedEdge (terminalData tree t.1).incidence)
    (target : Target) : data.incidence.Edge ⊕ LocatedEdge :=
  match target with
  | Sum.inl terminal => Sum.inr ⟨terminal.val, (H terminal).val⟩
  | Sum.inr (Sum.inl original) => Sum.inl original.val
  | Sum.inr (Sum.inr bad) => Sum.inr ⟨bad.1.val, bad.2⟩

private theorem targetLocation_encodeOrigin
    (H : (t : ↥selected) → Definition73FixedEdge (terminalData tree t.1).incidence)
    (uniqueFixed : ∀ (t : ↥selected) (edge : (terminalData tree t.1).incidence.Edge),
      edge ∈ (terminalData tree t.1).incidence.fixedEndEdges ↔ edge = (H t).val)
    (origin : OriginalNonemptyFree data.incidence ⊕ CreatedEvent tree) :
    targetLocation tree selected H (encodeOrigin tree selected origin) =
      originLocation tree origin := by
  cases origin with
  | inl original => rfl
  | inr event =>
      dsimp only [encodeOrigin]
      split_ifs with member
      · change (Sum.inr (⟨(createdFixedLocation tree event).1,
            (H ⟨(createdFixedLocation tree event).1, member⟩).val⟩ : LocatedEdge) :
            data.incidence.Edge ⊕ LocatedEdge) =
          Sum.inr (⟨(createdFixedLocation tree event).1,
            (createdFixedLocation tree event).2.val⟩ : LocatedEdge)
        have same := (uniqueFixed ⟨(createdFixedLocation tree event).1, member⟩
          (createdFixedLocation tree event).2.val).mp
            (createdFixedLocation tree event).2.property
        rw [same]
      · rfl

/-- Construct the actual R-to-H-or-input injection. The three explicit
branches retain their original star label or complete creation-event fixed
location. The only slot facts are already derived for selected whole-{3}
terminals by exists_selected_singleton_slots; no routing law is assumed. -/
theorem exists_injective_selected_input_route
    (H : (t : ↥selected) → Definition73FixedEdge (terminalData tree t.1).incidence)
    (R : (t : ↥selected) → Fin 2 → Definition73StarEdge (terminalData tree t.1).incidence)
    (uniqueFixed : ∀ (t : ↥selected) (edge : (terminalData tree t.1).incidence.Edge),
      edge ∈ (terminalData tree t.1).incidence.fixedEndEdges ↔ edge = (H t).val)
    (freeR : ∀ (t : ↥selected) (slot : Fin 2),
      (terminalData tree t.1).incidence.edgeForm (R t slot).val = .nonemptyEnd .free)
    (starInjective : Function.Injective (fun input : ↥selected × Fin 2 =>
      terminalStarSigmaEquiv tree ⟨input.1.val, R input.1 input.2⟩)) :
    let reached : ↥selected × Fin 2 → TerminalNonemptyFree tree :=
      fun input => ⟨input.1.val, ⟨R input.1 input.2, freeR input.1 input.2⟩⟩
    ∃ route : (↥selected × Fin 2) → Target,
      Function.Injective route ∧
      (∀ (input : ↥selected × Fin 2) (original : OriginalNonemptyFree data.incidence),
        freeOriginDecode tree (reached input) = Sum.inl original →
        route input = Sum.inr (Sum.inl ⟨original.val.val,
          (data.incidence.mem_endEdges _).mpr (Or.inl original.property)⟩) ∧
        terminalStarSigmaEquiv tree ⟨input.1.val, R input.1 input.2⟩ = original.val) ∧
      (∀ (input : ↥selected × Fin 2) (event : CreatedEvent tree),
        freeOriginDecode tree (reached input) = Sum.inr event →
        (∃ target : ↥selected, route input = Sum.inl target ∧
          createdFixedLocation tree event = ⟨target.val, H target⟩) ∨
        (∃ target : Bad, route input = Sum.inr (Sum.inr target) ∧
          (⟨(createdFixedLocation tree event).1,
            (createdFixedLocation tree event).2.val⟩ : LocatedEdge) =
            ⟨target.1.val, target.2⟩)) := by
  dsimp only
  let reached : ↥selected × Fin 2 → TerminalNonemptyFree tree :=
    fun input => ⟨input.1.val, ⟨R input.1 input.2, freeR input.1 input.2⟩⟩
  let route : (↥selected × Fin 2) → Target :=
    fun input => encodeOrigin tree selected (freeOriginDecode tree (reached input))
  have reachedInjective : Function.Injective reached := by
    intro first second equal
    apply starInjective
    exact congrArg (fun edge => terminalStarSigmaEquiv tree (terminalFreeStar tree edge)) equal
  have encodedInjective : Function.Injective (encodeOrigin tree selected) := by
    intro first second equal
    apply originLocation_injective tree
    rw [← targetLocation_encodeOrigin tree selected H uniqueFixed first,
      ← targetLocation_encodeOrigin tree selected H uniqueFixed second, equal]
  refine ⟨route, encodedInjective.comp ((freeOriginDecode_injective tree).comp reachedInjective),
    ?_, ?_⟩
  · intro input original decoded
    constructor
    · change encodeOrigin tree selected (freeOriginDecode tree (reached input)) = _
      exact congrArg (encodeOrigin tree selected) decoded
    · exact freeOriginDecode_original_readback tree (reached input) original decoded
  · intro input event decoded
    by_cases member : (createdFixedLocation tree event).1 ∈ selected
    · let target : ↥selected := ⟨(createdFixedLocation tree event).1, member⟩
      have location : createdFixedLocation tree event = ⟨target.val, H target⟩ := by
        have same : (createdFixedLocation tree event).2 = H target :=
          Subtype.ext ((uniqueFixed target (createdFixedLocation tree event).2.val).mp
            (createdFixedLocation tree event).2.property)
        exact Sigma.ext rfl (heq_of_eq same)
      refine Or.inl ⟨target, ?_, location⟩
      change encodeOrigin tree selected (freeOriginDecode tree (reached input)) = _
      rw [decoded]
      simp only [encodeOrigin, dite_eq_left member, target]
    · let target : Bad :=
        ⟨⟨(createdFixedLocation tree event).1, member⟩, (createdFixedLocation tree event).2.val⟩
      refine Or.inr ⟨target, ?_, rfl⟩
      change encodeOrigin tree selected (freeOriginDecode tree (reached input)) = _
      rw [decoded]
      simp only [encodeOrigin, dite_eq_right member, target]

end

end Boltzmann.Molecule.ActualSelectedInputRoute
