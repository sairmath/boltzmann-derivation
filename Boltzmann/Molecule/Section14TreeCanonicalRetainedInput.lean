module

public import Boltzmann.Molecule.Section14TreeCanonicalCoordinates
public import Boltzmann.Molecule.Section14TreeTimeInputTransport

/-! # Proposition 14.4: original canonical normalized tree integrals respect original representatives -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantTree
open Classical MeasureTheory RetainedFixedTopDisintegration FixedTopIsoVolume
noncomputable section

variable {n m : ℕ} {M N : LabeledMolecule}
  (source : Section14DescendantTree n M) (target : Section14DescendantTree m N)

local notation "B" => M.section14RootBoundary source.uniqueRoot source.connected source.hasAtom
local notation "C" => N.section14RootBoundary target.uniqueRoot target.connected target.hasAtom

/-- The literal original normalized, time-truncated common input integral
is unchanged under original representative change, using the actual
canonical ranks and ports whose alignment has been proved. -/
theorem canonical_normalized_input_map (iso : LabeledMoleculeIso M N) {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (time : ℝ) (input : PhasePoint d → ℝ) (rootPhase : PhasePoint d) :
    definition73AssociatedEpsilonFactor d (B).data.incidence epsilon *
      (∫ state, (B).data.section14TreeTimeInput tau time input state
        ∂retainedFixedTopKernel source.canonicalSchedule (B).wellFormed.linePathWellFormed
          (B).section14CanonicalPresentations epsilon (fun _ => rootPhase)) =
    definition73AssociatedEpsilonFactor d (C).data.incidence epsilon *
      (∫ state, (C).data.section14TreeTimeInput tau time input state
        ∂retainedFixedTopKernel target.canonicalSchedule (C).wellFormed.linePathWellFormed
          (C).section14CanonicalPresentations epsilon (fun _ => rootPhase)) := by
  let boundaryIso := iso.section14RootBoundary source.noInitialLinks source.uniqueRoot target.uniqueRoot
    source.connected target.connected source.hasAtom target.hasAtom
  have law := RetainedTopIsoSource.map_retainedFixedTopKernel_iso boundaryIso.dataIso.incidenceIso
    source.canonicalSchedule (B).wellFormed.linePathWellFormed (B).section14CanonicalPresentations
    target.canonicalSchedule (C).wellFormed.linePathWellFormed (C).section14CanonicalPresentations
    (source.canonicalSchedule_index_map target iso) (source.canonicalPresentations_map target iso)
    epsilon (fun _ => rootPhase)
  have fixed : fixedPhaseEquiv boundaryIso.dataIso.incidenceIso d (fun _ => rootPhase) = fun _ => rootPhase := by
    funext edge
    obtain ⟨old, rfl⟩ := (fixedEdgeEquiv boundaryIso.dataIso.incidenceIso).surjective edge
    exact MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : FixedTopEdge (C).data.incidence => PhasePoint d)
      (fixedEdgeEquiv boundaryIso.dataIso.incidenceIso) (fun _ => rootPhase) old
  have transported :
      (∫ state, (C).data.section14TreeTimeInput tau time input
        (boundaryIso.dataIso.incidenceIso.definition73RealStateMeasurableEquiv d state)
        ∂retainedFixedTopKernel source.canonicalSchedule (B).wellFormed.linePathWellFormed
          (B).section14CanonicalPresentations epsilon (fun _ => rootPhase)) =
      ∫ state, (C).data.section14TreeTimeInput tau time input state
        ∂retainedFixedTopKernel target.canonicalSchedule (C).wellFormed.linePathWellFormed
          (C).section14CanonicalPresentations epsilon (fun _ => rootPhase) := by
    rw [← integral_map_equiv, law, fixed]
  simp only [boundaryIso.dataIso.section14TreeTimeInput_map] at transported
  rw [transported, boundaryIso.dataIso.incidenceIso.definition73AssociatedEpsilonFactor_eq]

end
end Boltzmann.Molecule.Section14DescendantTree
