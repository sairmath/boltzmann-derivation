module

public import Boltzmann.Molecule.Section14TreeFamilyBoundaryIso
public import Boltzmann.Molecule.Section14RootBoundaryFiniteCoordinates
public import Boltzmann.Molecule.Section14TreeTimeInputTransport
public import Boltzmann.Molecule.RetainedTopIsoSource

/-! # Proposition 14.4: actual inherited coordinates survive the proper root-boundary convention -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantTree
open Classical MeasureTheory RetainedFixedTopDisintegration FixedTopIsoVolume
noncomputable section

variable {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)

local notation "B" => M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom

/-- For a proper original tree, applying its already prescribed boundary
convention transports the actual inherited schedule and ports with the
same ranks and readers. The original normalized input integral is equal.
Consumer: identifying an actual rooted child's integral with its proper
tree-family term in the P14.4 physical recurrence, then P6.1/Theorem1. -/
theorem rootBoundary_normalized_input_map
    (schedule : M.data.incidence.Definition73AtomLinearization)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth) (time : ℝ)
    (input : PhasePoint d → ℝ) (rootPhase : PhasePoint d) :
    let targetSchedule := M.section14RootBoundaryScheduleEquiv tree.uniqueRoot tree.connected tree.hasAtom schedule
    let targetPresentations := fun atom => M.section14RootBoundaryPresentationEquiv tree.uniqueRoot tree.connected tree.hasAtom
      atom (presentations atom)
    definition73AssociatedEpsilonFactor d M.data.incidence epsilon *
      (∫ state, M.data.section14TreeTimeInput tau time input state
        ∂retainedFixedTopKernel schedule M.wellFormed.linePathWellFormed presentations epsilon (fun _ => rootPhase)) =
    definition73AssociatedEpsilonFactor d (B).data.incidence epsilon *
      (∫ state, (B).data.section14TreeTimeInput tau time input state
        ∂retainedFixedTopKernel targetSchedule (B).wellFormed.linePathWellFormed targetPresentations epsilon (fun _ => rootPhase)) := by
  dsimp only
  let iso := tree.rootBoundaryIso
  let targetSchedule := M.section14RootBoundaryScheduleEquiv tree.uniqueRoot tree.connected tree.hasAtom schedule
  let targetPresentations := fun atom => M.section14RootBoundaryPresentationEquiv tree.uniqueRoot tree.connected tree.hasAtom
    atom (presentations atom)
  have rankAlign (atom : M.data.incidence.Atom) :
      (targetSchedule.indexOf (iso.dataIso.incidenceIso.atomEquiv atom)).val = (schedule.indexOf atom).val := rfl
  have presentationAlign (atom : M.data.incidence.Atom) :
      targetPresentations (iso.dataIso.incidenceIso.atomEquiv atom) =
        iso.dataIso.incidenceIso.definition73TransportAtomBranchPresentation (presentations atom) := by
    rfl
  have law := RetainedTopIsoSource.map_retainedFixedTopKernel_iso iso.dataIso.incidenceIso
    schedule M.wellFormed.linePathWellFormed presentations targetSchedule (B).wellFormed.linePathWellFormed
    targetPresentations rankAlign presentationAlign epsilon (fun _ => rootPhase)
  have fixed : fixedPhaseEquiv iso.dataIso.incidenceIso d (fun _ => rootPhase) = fun _ => rootPhase := by
    funext edge
    obtain ⟨old, rfl⟩ := (fixedEdgeEquiv iso.dataIso.incidenceIso).surjective edge
    exact MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : FixedTopEdge (B).data.incidence => PhasePoint d)
      (fixedEdgeEquiv iso.dataIso.incidenceIso) (fun _ => rootPhase) old
  have transported :
      (∫ state, (B).data.section14TreeTimeInput tau time input
        (iso.dataIso.incidenceIso.definition73RealStateMeasurableEquiv d state)
        ∂retainedFixedTopKernel schedule M.wellFormed.linePathWellFormed presentations epsilon (fun _ => rootPhase)) =
      ∫ state, (B).data.section14TreeTimeInput tau time input state
        ∂retainedFixedTopKernel targetSchedule (B).wellFormed.linePathWellFormed targetPresentations epsilon (fun _ => rootPhase) := by
    rw [← integral_map_equiv, law, fixed]
  simp only [iso.dataIso.section14TreeTimeInput_map] at transported
  rw [transported, iso.dataIso.incidenceIso.definition73AssociatedEpsilonFactor_eq]

end
end Boltzmann.Molecule.Section14DescendantTree
