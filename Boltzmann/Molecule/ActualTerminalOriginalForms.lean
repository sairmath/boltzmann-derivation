module

public import Boltzmann.Molecule.ActualTerminalClassReflection
public import Boltzmann.Molecule.Definition818ActualCreatedEventOrigin

/-!
# Original bond identity of every actual copied terminal boundary

For the native terminal factors in (9.64), distinguish an inherited original
fixed end from a newly copied original bond. Replacements only originate
from bonds. Prove this along the actual tree, then identify the specified
creation event's fixed reader with its actual earlier STAR label. The class
of that bond is therefore the one given by C1986, not an arbitrary earlier
class chosen from a phase equality on a singular support.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalOriginalForms

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalClassReflection ActualTerminalAllEdgeOrigin
open ActualTerminalStarOrigin ActualTerminalCoordinateChart ActualTerminalBoundaryCausality
open ActualCreatedEventOrigin
open RawIncidence.OvSegment GeneralCutRaw GeneralCutLinePath AffectedSegmentPorts
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers

noncomputable section

theorem cut_original_form_or_bond {M : RawIncidence}
    (hp : M.LinePathWellFormed) (ha : M.ParentAcyclic) (selection : Finset M.Atom)
    (edge : (generalCutIncidence hp ha selection).Edge) :
    M.edgeForm (ActualCutClassReflection.originalEdge hp ha selection edge) =
        (generalCutIncidence hp ha selection).edgeForm edge ∨
      M.edgeForm (ActualCutClassReflection.originalEdge hp ha selection edge) = .bond := by
  obtain ⟨named, rfl⟩ := (generalCutEdgeNaming hp ha selection).surjective edge
  unfold ActualCutClassReflection.originalEdge
  rw [Equiv.symm_apply_apply]
  rcases named with untouched | ⟨edgeClass, output | copy⟩
  · left
    exact (generalCutRaw_edgeForm_named hp ha selection (Sum.inl untouched)).symm
  · right
    exact ((originalBondOutputEquiv hp ha
      (canonicalOriginalSegment hp edgeClass.val)
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp selection edgeClass) selection
      (affectedClass_selected_nonempty hp selection edgeClass)).symm output).val.property
  · right
    exact (RawIncidence.OvSegment.GeneralCutAnchors.affectedAnchorBond
      hp ha selection edgeClass).val.property

theorem child_original_form_or_bond (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (edge : (generalCutOutputData data wf selection side).incidence.Edge) :
    data.incidence.edgeForm (childOriginalEdge data wf selection side edge) =
        (generalCutOutputData data wf selection side).incidence.edgeForm edge ∨
      data.incidence.edgeForm (childOriginalEdge data wf selection side edge) = .bond := by
  have result := cut_original_form_or_bond wf.linePathWellFormed wf.parentAcyclic selection
    (generalCutOutputEdgeEquiv data wf selection side edge).val
  rcases result with same | bond
  · exact Or.inl (same.trans (generalCutOutputEdgeEquiv_edgeForm data wf selection side edge))
  · exact Or.inr bond

theorem sourceEdge_form_or_bond {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) :
    ∀ (terminal : TerminalComponent tree)
      (edge : (terminalData tree terminal).incidence.Edge),
      data.incidence.edgeForm (sourceEdge tree terminal edge) =
          (terminalData tree terminal).incidence.edgeForm edge ∨
        data.incidence.edgeForm (sourceEdge tree terminal edge) = .bond := by
  induction tree with
  | leaf data wf =>
      intro component edge
      left
      have forms := (ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
        wf {component}).edgeForm_map
          ((ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
            wf {component}).edgeEquiv.symm edge)
      simpa only [sourceEdge, terminalData, Equiv.apply_symm_apply] using forms.symm
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro terminal edge
      cases terminal with
      | inl terminal =>
          rcases child_original_form_or_bond data wf selection true
            (sourceEdge free terminal edge) with same | bond
          · rcases ihFree terminal edge with childSame | childBond
            · exact Or.inl (same.trans childSame)
            · exact Or.inr (same.trans childBond)
          · exact Or.inr bond
      | inr terminal =>
          rcases child_original_form_or_bond data wf selection false
            (sourceEdge fixed terminal edge) with same | bond
          · rcases ihFixed terminal edge with childSame | childBond
            · exact Or.inl (same.trans childSame)
            · exact Or.inr (same.trans childBond)
          · exact Or.inr bond

theorem terminalOriginalEdge_form_or_bond {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree)
    (edge : (terminalData tree terminal).incidence.Edge) :
    data.incidence.edgeForm (terminalOriginalEdge tree terminal edge) =
        (terminalData tree terminal).incidence.edgeForm edge ∨
      data.incidence.edgeForm (terminalOriginalEdge tree terminal edge) = .bond := by
  rw [terminalOriginalEdge_eq_sourceEdge]
  exact sourceEdge_form_or_bond tree terminal edge

private theorem original_labels_eq {M : RawIncidence} (left right : M.Edge)
    (same : ∀ (fixed : Definition73FixedPhaseConfiguration 1 M)
      (star : Definition73StarPhaseConfiguration 1 M),
      definition73GlueFixedPhase 1 M fixed star left =
        definition73GlueFixedPhase 1 M fixed star right) : left = right := by
  by_contra different
  obtain ⟨p, q, distinct⟩ := exists_pair_ne (PhasePoint 1)
  let phases : M.Edge → PhasePoint 1 := fun edge => if edge = left then p else q
  obtain ⟨⟨star, fixed⟩, readback⟩ :=
    (definition73StarFixedPhaseMeasurableEquiv 1 M).surjective phases
  have equal := same fixed star
  change (definition73StarFixedPhaseMeasurableEquiv 1 M (star, fixed)) left =
    (definition73StarFixedPhaseMeasurableEquiv 1 M (star, fixed)) right at equal
  rw [readback] at equal
  exact distinct (by simpa only [phases, ite_eq_left rfl, ite_eq_right (Ne.symm different)] using equal)

/-- The existing original-coordinate reader uses the actual STAR label. -/
theorem terminalOriginalEdge_star {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree)
    (edge : Definition73StarEdge (terminalData tree terminal).incidence) :
    terminalOriginalEdge tree terminal edge.val =
      (terminalStarSigmaEquiv tree ⟨terminal, edge⟩).val := by
  apply original_labels_eq
  intro fixed star
  rw [← terminalState_phase_eq_original tree terminal edge.val 1 fixed (star, fun _ => 0)]
  change definition73GlueFixedPhase 1 (terminalData tree terminal).incidence
    (terminalFixedParameters tree 1 fixed
      (terminalMeasurableEquiv tree 1 (star, fun _ => 0)) terminal)
    (terminalMeasurableEquiv tree 1 (star, fun _ => 0) terminal).1 edge.val = _
  rw [definition73GlueFixedPhase_apply_star, terminalMeasurableEquiv_phase,
    definition73GlueFixedPhase_apply_star]

/-- THIS event's fixed copy reads THIS event's earlier original STAR label. -/
theorem createdEvent_originalEdge {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (event : CreatedEvent tree) :
    terminalOriginalEdge tree (createdFixedLocation tree event).1
        (createdFixedLocation tree event).2.val =
      (terminalStarSigmaEquiv tree (createdStarLocation tree event)).val := by
  apply original_labels_eq
  intro fixed star
  rw [← terminalState_phase_eq_original tree (createdFixedLocation tree event).1
    (createdFixedLocation tree event).2.val 1 fixed (star, fun _ => 0)]
  change definition73GlueFixedPhase 1
    (terminalData tree (createdFixedLocation tree event).1).incidence
    (terminalFixedParameters tree 1 fixed
      (terminalMeasurableEquiv tree 1 (star, fun _ => 0)) (createdFixedLocation tree event).1)
    (terminalMeasurableEquiv tree 1 (star, fun _ => 0)
      (createdFixedLocation tree event).1).1 (createdFixedLocation tree event).2.val = _
  rw [definition73GlueFixedPhase_apply_fixed, (createdEvent_earlier tree event).2.2,
    terminalMeasurableEquiv_phase, definition73GlueFixedPhase_apply_star]

/-- A copied fixed boundary originates from a genuine original bond,
even if its earlier terminal STAR now has free-end form. -/
theorem createdEvent_original_bond {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (event : CreatedEvent tree) :
    data.incidence.edgeForm
      (terminalStarSigmaEquiv tree (createdStarLocation tree event)).val = .bond := by
  have result := terminalOriginalEdge_form_or_bond tree (createdFixedLocation tree event).1
    (createdFixedLocation tree event).2.val
  rw [createdEvent_originalEdge] at result
  rcases result with same | bond
  · have fixedForm := ((terminalData tree (createdFixedLocation tree event).1).incidence.mem_fixedEndEdges
      (createdFixedLocation tree event).2.val).mp (createdFixedLocation tree event).2.property
    have originalFixed := same.trans fixedForm
    have originalStar := (terminalStarSigmaEquiv tree (createdStarLocation tree event)).property
    have notFixed := (data.incidence.not_mem_starEdges_iff_mem_fixedEndEdges _).mpr
      ((data.incidence.mem_fixedEndEdges _).mpr originalFixed)
    exact False.elim (notFixed originalStar)
  · exact bond

end

end Boltzmann.Molecule.ActualTerminalOriginalForms
