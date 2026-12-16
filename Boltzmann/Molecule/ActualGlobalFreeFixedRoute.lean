module

public import Boltzmann.Molecule.ActualCreatedFreeFixedRoute
public import Boltzmann.Molecule.ActualFixedCreationInjection

/-!
# Actual terminal free origins and their injective created-fixed route


Structural recursion on the existing CutTree classifies every terminal
nonempty free position as an original free end or a literal CreatedEvent.
At each actual cut the SAME chosen C1773 class/copy map is used. The
terminal child tags, ordered local Output labels and current/below event
tags are retained in the computation equations. No arbitrary proof of
the Prop-valued FreeBirth relation is selected.

The joint decoder is injective. Restricting to genuinely new terminal
free positions gives an injection to creation events and, by C1767, to
their actual terminal fixed locations. Original fixed ends and every
component remain in the existing tree; isolated empty coordinates are
not confused with the explicitly nonempty free carrier below.

This is a carrier theorem only. It assumes no source, phase-copy law,
global route, rank, termination certificate or energy inequality. The
same-decoded-source phase transport and consume-once energy step remain
separate; no singleton incoming anchor is identified with an external end.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualGlobalFreeFixedRoute

open Classical Definition812OrderedCut
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualComponentCarrierPartition
open ActualTerminalStarOrigin ActualTerminalFreeBirth ActualCreatedEventOrigin
open ActualFixedCreationInjection ActualCreatedFreeFixedRoute
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath
open GeneralCutStarData GeneralCutFixedData
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume

noncomputable section

/-- A literal original integrated edge with nonempty free form. -/
abbrev OriginalNonemptyFree (M : RawIncidence) :=
  {edge : Definition73StarEdge M // M.edgeForm edge.val = .nonemptyEnd .free}

/-- Every actual terminal component keeps its own free-edge carrier. -/
abbrev TerminalNonemptyFree {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) :=
  Σ terminal : TerminalComponent tree,
    OriginalNonemptyFree (terminalData tree terminal).incidence

/-- Forget only the free-form proof, retaining the exact terminal position. -/
def terminalFreeStar {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (edge : TerminalNonemptyFree tree) :
    Σ terminal : TerminalComponent tree,
      Definition73StarEdge (terminalData tree terminal).incidence := ⟨edge.1, edge.2.val⟩

private theorem terminalFreeStar_injective {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) : Function.Injective (terminalFreeStar tree) := by
  rintro ⟨first, edge₁⟩ ⟨second, edge₂⟩ equal
  have same : first = second := congrArg Sigma.fst equal
  subst second
  have edges : edge₁ = edge₂ := Subtype.ext (eq_of_heq (Sigma.mk.inj equal).2)
  subst edge₂
  rfl

section Local

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed selection false)
local notation "Labels" => Σ edgeClass : AffectedOriginalClass hp selection,
  CreatedFreeLabel data wellFormed selection edgeClass
local notation "Copies" => Σ edgeClass : AffectedOriginalClass hp selection,
  AffectedFixedCopy hp ha selection edgeClass

/-- Fix the existing local class/copy choice once, before the tree route. -/
def localCopyRoute : Labels → Copies :=
  Classical.choose (exists_injective_created_free_to_fixed_copy data wellFormed selection)

private theorem localCopyRoute_injective : Function.Injective
    (localCopyRoute data wellFormed selection) :=
  (Classical.choose_spec
    (exists_injective_created_free_to_fixed_copy data wellFormed selection)).1

private theorem classify_local (edge : OriginalNonemptyFree (Whole)) :
    data.incidence.edgeForm (generalCutStarEdgeEquiv hp ha selection edge.val).val =
      .nonemptyEnd .free ∨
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

private def localOrigin (edge : OriginalNonemptyFree (Whole)) :
    OriginalNonemptyFree data.incidence ⊕ Labels :=
  if original : data.incidence.edgeForm
      (generalCutStarEdgeEquiv hp ha selection edge.val).val = .nonemptyEnd .free then
    Sum.inl ⟨generalCutStarEdgeEquiv hp ha selection edge.val, original⟩
  else Sum.inr (Classical.choose ((classify_local data wellFormed selection edge).resolve_left original))

private theorem localOrigin_spec (edge : OriginalNonemptyFree (Whole)) :
    match localOrigin data wellFormed selection edge with
    | Sum.inl original => generalCutStarEdgeEquiv hp ha selection edge.val = original.val
    | Sum.inr label => edge.val = createdFreeStar data wellFormed selection label.1 label.2 := by
  by_cases original : data.incidence.edgeForm
      (generalCutStarEdgeEquiv hp ha selection edge.val).val = .nonemptyEnd .free
  · simp only [localOrigin, dite_eq_left original]
  · simp only [localOrigin, dite_eq_right original]
    exact Classical.choose_spec ((classify_local data wellFormed selection edge).resolve_left original)

private theorem localOrigin_injective : Function.Injective
    (localOrigin data wellFormed selection) := by
  intro first second equal
  have firstRead := localOrigin_spec data wellFormed selection first
  have secondRead := localOrigin_spec data wellFormed selection second
  rw [← equal] at secondRead
  cases value : localOrigin data wellFormed selection first with
  | inl original =>
      rw [value] at firstRead secondRead
      exact Subtype.ext
        ((generalCutStarEdgeEquiv hp ha selection).injective (firstRead.trans secondRead.symm))
  | inr label =>
      rw [value] at firstRead secondRead
      exact Subtype.ext (firstRead.trans secondRead.symm)

/-- Classify by actual whole-cut naming, then use the SAME local copy map. -/
def cutFreeRoute (edge : OriginalNonemptyFree (Whole)) :
    OriginalNonemptyFree data.incidence ⊕ Copies :=
  Sum.map id (localCopyRoute data wellFormed selection)
    (localOrigin data wellFormed selection edge)

private theorem cutFreeRoute_injective : Function.Injective
    (cutFreeRoute data wellFormed selection) :=
  (Function.injective_id.sumMap (localCopyRoute_injective data wellFormed selection)).comp
    (localOrigin_injective data wellFormed selection)

/-- The retained summand reads exactly the original star label. -/
theorem cutFreeRoute_original_iff (edge : OriginalNonemptyFree (Whole))
    (original : OriginalNonemptyFree data.incidence) :
    cutFreeRoute data wellFormed selection edge = Sum.inl original ↔
      generalCutStarEdgeEquiv hp ha selection edge.val = original.val := by
  constructor
  · intro equal
    have spec := localOrigin_spec data wellFormed selection edge
    cases value : localOrigin data wellFormed selection edge with
    | inl inherited =>
        change Sum.map id _ (localOrigin data wellFormed selection edge) = _ at equal
        rw [value] at equal spec
        cases Sum.inl.inj equal
        exact spec
    | inr label => simp only [cutFreeRoute, value, Sum.map_inr, Sum.inr_ne_inl] at equal
  · intro readback
    have originalForm : data.incidence.edgeForm
        (generalCutStarEdgeEquiv hp ha selection edge.val).val = .nonemptyEnd .free := by
      rw [readback]
      exact original.property
    simp only [cutFreeRoute, localOrigin, dite_eq_left originalForm, Sum.map_inl, id_eq]
    exact congrArg Sum.inl (Subtype.ext readback)

/-- A literal current birth is mapped to its same chosen class/copy. -/
theorem cutFreeRoute_created (label : Labels) :
    cutFreeRoute data wellFormed selection
      ⟨createdFreeStar data wellFormed selection label.1 label.2,
        (createdFreeStar_form_and_original_bond data wellFormed selection label.1 label.2).1⟩ =
      Sum.inr (localCopyRoute data wellFormed selection label) := by
  let edge : OriginalNonemptyFree (Whole) := ⟨createdFreeStar data wellFormed selection
    label.1 label.2, (createdFreeStar_form_and_original_bond
      data wellFormed selection label.1 label.2).1⟩
  have spec := localOrigin_spec data wellFormed selection edge
  cases value : localOrigin data wellFormed selection edge with
  | inl original =>
      rw [value] at spec
      have bond := (createdFreeStar_form_and_original_bond
        data wellFormed selection label.1 label.2).2
      change data.incidence.edgeForm (generalCutStarEdgeEquiv hp ha selection edge.val).val =
        .bond at bond
      rw [spec, original.property] at bond
      cases bond
  | inr other =>
      rw [value] at spec
      have same : label = other := by
        have named := Sum.inr.inj ((generalCutEdgeNaming hp ha selection).injective
          (congrArg Subtype.val spec))
        rcases label with ⟨class₁, label₁⟩
        rcases other with ⟨class₂, label₂⟩
        have classes : class₁ = class₂ := congrArg Sigma.fst named
        subst class₂
        have outputs := Sum.inl.inj (eq_of_heq (Sigma.mk.inj named).2)
        have labels : label₁ = label₂ := Subtype.ext outputs
        subst label₂
        rfl
      change Sum.map id _ (localOrigin data wellFormed selection edge) = _
      rw [value, ← same]
      rfl

/-- The literal child free labels in the whole cut; no component is dropped. -/
def cutOutputFreeStar (edge : OriginalNonemptyFree (Free) ⊕ OriginalNonemptyFree (Fixed)) :
    OriginalNonemptyFree (Whole) :=
  ⟨generalCutOutputStarSumEquiv data wellFormed selection
    (Sum.map Subtype.val Subtype.val edge), by
    cases edge with
    | inl edge =>
        rw [Sum.map_inl, generalCutOutputStarSumEquiv_inl_val, generalCutOutputEdgeEquiv_edgeForm]
        exact edge.property
    | inr edge =>
        rw [Sum.map_inr, generalCutOutputStarSumEquiv_inr_val, generalCutOutputEdgeEquiv_edgeForm]
        exact edge.property⟩

private theorem cutOutputFreeStar_injective : Function.Injective
    (cutOutputFreeStar data wellFormed selection) := by
  intro first second equal
  have named := (generalCutOutputStarSumEquiv data wellFormed selection).injective
    (congrArg Subtype.val equal)
  exact (Subtype.val_injective.sumMap Subtype.val_injective) named

end Local

private def leafFree (data : MoleculeData) (wellFormed : data.WellFormed)
    (edge : TerminalNonemptyFree (.leaf data wellFormed)) : OriginalNonemptyFree data.incidence :=
  ⟨terminalStarSigmaEquiv (.leaf data wellFormed) (terminalFreeStar _ edge),
    (edgeSigmaEquiv_form data wellFormed edge.1 edge.2.val.val).trans edge.2.property⟩

/-- Structural origin decoder: a current local copy, a true child event,
or the SAME retained original nonempty free label. -/
def freeOriginDecode {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) :
    TerminalNonemptyFree tree → OriginalNonemptyFree data.incidence ⊕ CreatedEvent tree :=
  match tree with
  | .leaf data wellFormed => fun edge => Sum.inl (leafFree data wellFormed edge)
  | .cut selection free fixed =>
      (Equiv.sumAssoc _ _ _) ∘
        Sum.map ((cutFreeRoute data wellFormed selection) ∘
          cutOutputFreeStar data wellFormed selection) id ∘
        (Equiv.sumSumSumComm _ _ _ _) ∘
        Sum.map (freeOriginDecode free) (freeOriginDecode fixed) ∘
        (Equiv.sumSigmaDistrib (fun terminal =>
          OriginalNonemptyFree (terminalData (.cut selection free fixed) terminal).incidence))

/-- A leaf uses the actual complete-component star equivalence. -/
theorem freeOriginDecode_leaf (data : MoleculeData) (wellFormed : data.WellFormed)
    (edge : TerminalNonemptyFree (.leaf data wellFormed)) :
    freeOriginDecode (.leaf data wellFormed) edge =
      Sum.inl ⟨starSigmaEquiv data wellFormed (terminalFreeStar _ edge),
        (edgeSigmaEquiv_form data wellFormed edge.1 edge.2.val.val).trans edge.2.property⟩ := rfl

/-- Joint injection retains original-free versus created-event tags. -/
theorem freeOriginDecode_injective {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) : Function.Injective (freeOriginDecode tree) := by
  induction tree with
  | leaf data wellFormed =>
      intro first second equal
      apply terminalFreeStar_injective (.leaf data wellFormed)
      exact (terminalStarSigmaEquiv (.leaf data wellFormed)).injective
        (congrArg Subtype.val (Sum.inl.inj equal))
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      exact (Equiv.sumAssoc _ _ _).injective.comp
        ((((cutFreeRoute_injective data wellFormed selection).comp
          (cutOutputFreeStar_injective data wellFormed selection)).sumMap
            Function.injective_id).comp
          ((Equiv.sumSumSumComm _ _ _ _).injective.comp
            ((ihFree.sumMap ihFixed).comp (Equiv.sumSigmaDistrib _).injective)))

section Equations

variable {data : MoleculeData} {wellFormed : data.WellFormed}
  (selection : Finset data.incidence.Atom)
  (free : CutTree (generalCutOutputData data wellFormed selection true)
    (generalCutOutputData_wellFormed data wellFormed selection true))
  (fixed : CutTree (generalCutOutputData data wellFormed selection false)
    (generalCutOutputData_wellFormed data wellFormed selection false))

/-- Free-child retained labels use the current cut; below events keep their tag. -/
theorem freeOriginDecode_inl (edge : TerminalNonemptyFree free) :
    freeOriginDecode (.cut selection free fixed) ⟨Sum.inl edge.1, edge.2⟩ =
      match freeOriginDecode free edge with
      | Sum.inl original => Sum.map id Sum.inl (cutFreeRoute data wellFormed selection
          (cutOutputFreeStar data wellFormed selection (Sum.inl original)))
      | Sum.inr event => Sum.inr (Sum.inr (Sum.inl event)) := by
  change (Equiv.sumAssoc _ _ _) (Sum.map
    ((cutFreeRoute data wellFormed selection) ∘ cutOutputFreeStar data wellFormed selection) id
      ((Equiv.sumSumSumComm _ _ _ _) (Sum.inl (freeOriginDecode free edge)))) = _
  cases freeOriginDecode free edge <;> rfl

/-- Fixed-child origins retain the distinct fixed-child event tag. -/
theorem freeOriginDecode_inr (edge : TerminalNonemptyFree fixed) :
    freeOriginDecode (.cut selection free fixed) ⟨Sum.inr edge.1, edge.2⟩ =
      match freeOriginDecode fixed edge with
      | Sum.inl original => Sum.map id Sum.inl (cutFreeRoute data wellFormed selection
          (cutOutputFreeStar data wellFormed selection (Sum.inr original)))
      | Sum.inr event => Sum.inr (Sum.inr (Sum.inr event)) := by
  change (Equiv.sumAssoc _ _ _) (Sum.map
    ((cutFreeRoute data wellFormed selection) ∘ cutOutputFreeStar data wellFormed selection) id
      ((Equiv.sumSumSumComm _ _ _ _) (Sum.inr (freeOriginDecode fixed edge)))) = _
  cases freeOriginDecode fixed edge <;> rfl

end Equations

/-- Any retained result reads the exact original label, not a chosen birth witness. -/
theorem freeOriginDecode_original_readback
    {data : MoleculeData} {wellFormed : data.WellFormed} (tree : CutTree data wellFormed) :
    ∀ (edge : TerminalNonemptyFree tree) (original : OriginalNonemptyFree data.incidence),
      freeOriginDecode tree edge = Sum.inl original →
      terminalStarSigmaEquiv tree (terminalFreeStar tree edge) = original.val := by
  induction tree with
  | leaf data wellFormed =>
      intro edge original equal
      exact congrArg Subtype.val (Sum.inl.inj equal)
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      rintro ⟨terminal, edge⟩ original equal
      cases terminal with
      | inl terminal =>
          replace equal := (freeOriginDecode_inl selection free fixed ⟨terminal, edge⟩).symm.trans equal
          cases child : freeOriginDecode free ⟨terminal, edge⟩ with
          | inl inherited =>
              rw [child] at equal
              have localEqual : cutFreeRoute data wellFormed selection
                  (cutOutputFreeStar data wellFormed selection (Sum.inl inherited)) =
                    Sum.inl original := by
                cases localValue : cutFreeRoute data wellFormed selection
                    (cutOutputFreeStar data wellFormed selection (Sum.inl inherited)) <;>
                  simp_all only [Sum.map_inl, Sum.map_inr, id_eq, Sum.inl.injEq, Sum.inr_ne_inl]
              have localRead := (cutFreeRoute_original_iff data wellFormed selection _ _).mp localEqual
              change generalCutStarEdgeEquiv wellFormed.linePathWellFormed
                wellFormed.parentAcyclic selection (generalCutOutputStarSumEquiv data wellFormed
                  selection (Sum.inl (terminalStarSigmaEquiv free ⟨terminal, edge.val⟩))) = _
              exact (congrArg (fun star : Definition73StarEdge
                  (generalCutOutputData data wellFormed selection true).incidence =>
                generalCutStarEdgeEquiv wellFormed.linePathWellFormed
                  wellFormed.parentAcyclic selection
                  (generalCutOutputStarSumEquiv data wellFormed selection (Sum.inl star)))
                (ihFree ⟨terminal, edge⟩ inherited child)).trans localRead
          | inr event => simp only [child, Sum.inr_ne_inl] at equal
      | inr terminal =>
          replace equal := (freeOriginDecode_inr selection free fixed ⟨terminal, edge⟩).symm.trans equal
          cases child : freeOriginDecode fixed ⟨terminal, edge⟩ with
          | inl inherited =>
              rw [child] at equal
              have localEqual : cutFreeRoute data wellFormed selection
                  (cutOutputFreeStar data wellFormed selection (Sum.inr inherited)) =
                    Sum.inl original := by
                cases localValue : cutFreeRoute data wellFormed selection
                    (cutOutputFreeStar data wellFormed selection (Sum.inr inherited)) <;>
                  simp_all only [Sum.map_inl, Sum.map_inr, id_eq, Sum.inl.injEq, Sum.inr_ne_inl]
              have localRead := (cutFreeRoute_original_iff data wellFormed selection _ _).mp localEqual
              change generalCutStarEdgeEquiv wellFormed.linePathWellFormed
                wellFormed.parentAcyclic selection (generalCutOutputStarSumEquiv data wellFormed
                  selection (Sum.inr (terminalStarSigmaEquiv fixed ⟨terminal, edge.val⟩))) = _
              exact (congrArg (fun star : Definition73StarEdge
                  (generalCutOutputData data wellFormed selection false).incidence =>
                generalCutStarEdgeEquiv wellFormed.linePathWellFormed
                  wellFormed.parentAcyclic selection
                  (generalCutOutputStarSumEquiv data wellFormed selection (Sum.inr star)))
                (ihFixed ⟨terminal, edge⟩ inherited child)).trans localRead
          | inr event => simp only [child, Sum.inr_ne_inl] at equal

/-- Genuinely new terminal free positions route to distinct actual fixed
creation locations. The event is exactly the structural decoder result. -/
theorem exists_injective_new_free_created_route
    {data : MoleculeData} {wellFormed : data.WellFormed} (tree : CutTree data wellFormed) :
    let NewFree := {edge : TerminalNonemptyFree tree //
      data.incidence.edgeForm (terminalStarSigmaEquiv tree (terminalFreeStar tree edge)).val ≠
        .nonemptyEnd .free}
    ∃ route : NewFree → CreatedEvent tree,
      (∀ edge, freeOriginDecode tree edge.val = Sum.inr (route edge)) ∧
      Function.Injective route ∧
      Function.Injective (fun edge => createdFixedLocation tree (route edge)) := by
  dsimp only
  have existsEvent (edge : {edge : TerminalNonemptyFree tree //
      data.incidence.edgeForm (terminalStarSigmaEquiv tree (terminalFreeStar tree edge)).val ≠
        .nonemptyEnd .free}) :
      ∃ event : CreatedEvent tree, freeOriginDecode tree edge.val = Sum.inr event := by
    cases value : freeOriginDecode tree edge.val with
    | inl original =>
        have readback := freeOriginDecode_original_readback tree edge.val original value
        exact False.elim (edge.property (by rw [readback]; exact original.property))
    | inr event => exact ⟨event, rfl⟩
  choose route computes using existsEvent
  have injective : Function.Injective route := by
    intro first second equal
    apply Subtype.ext
    apply freeOriginDecode_injective tree
    rw [computes, computes, equal]
  exact ⟨route, computes, injective, (createdFixedLocation_injective tree).comp injective⟩

end

end Boltzmann.Molecule.ActualGlobalFreeFixedRoute
