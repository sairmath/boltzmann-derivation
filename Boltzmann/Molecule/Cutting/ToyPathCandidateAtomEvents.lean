module

public import Boltzmann.Molecule.Cutting.ToySeparatedPolygonOccurrences
public import Boltzmann.Molecule.Cutting.ToyPathCandidateEventTimes
public import Boltzmann.Molecule.AssociatedReductionIsoTransport

/-!
# Original associated atom-event correspondence of the native path candidate

The original collision-atom equivalence is transported along the equality
of the two-layer associated horizon. The actual atom clock is its actual
collision time. The original C-molecule has no overlap atoms, so the overlap
embedding is the unique empty-domain map. Layer windows and original parent
time order follow from the displayed native event formulas; they are not
assumed. No segment/port reduction or source-density support is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- The native candidate has an actual original associated atom-event
correspondence with its exact native time formulas, interior times, original
layer windows, and strict original parent time order. The perturbation
bound is fixed before the diameter is chosen. -/
theorem candidate_associated_atom_events
    (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
    (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
    (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2) (hm : 2 ≤ m)
    (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let tStar := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
    let tauNN : ℝ≥0 := ⟨tau, htau.le⟩
    let M := candidate parameters hL m hcap₁ hcap₂
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta, ∀ epsilon ∈ Set.Ioo (0 : ℝ) 1,
      ∃ events : AssociatedAtomEventCorrespondence M.data epsilon
          (toySeparatedPolygonTrajectory m tau u epsilon) tauNN,
        (∀ atom, (events.eventTime atom : ℝ) =
          match candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ atom with
          | Sum.inl index => toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
              (toyPolygonPairFirst m index.1.1 index.1.2)
              (toyPolygonPairSecond m index.1.1 index.1.2)
          | Sum.inr _ => tStar) ∧
        (∀ atom, 0 < events.eventTime atom ∧ (events.eventTime atom : ℝ) < 2 * tau) ∧
        (∀ atom, events.eventTime atom ∈ associatedLayerTimeWindow M.data tauNN
          (M.data.layers.atomLayer atom)) ∧
        (∀ {parent child}, M.data.incidence.Parent parent child →
          events.eventTime child < events.eventTime parent) := by
  let alpha := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let tStar := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
  let tauNN : ℝ≥0 := ⟨tau, htau.le⟩
  let horizon : ℝ≥0 := ⟨2 * tau, by positivity⟩
  let M := candidate parameters hL m hcap₁ hcap₂
  have hHorizon : horizon = associatedTransportTime M.data tauNN := by
    apply NNReal.eq
    change 2 * tau = (2 : ℝ) * tau
    rfl
  have hC : M.data.incidence.IsCMolecule := candidate_C parameters hL m hcap₁ hcap₂
  have hO (atom : M.data.incidence.OverlapAtom) : False := by
    have hcollision := hC atom.1
    have hoverlap := atom.2
    rw [hcollision] at hoverlap
    cases hoverlap
  obtain ⟨mapBound, hmapBound, hmaps⟩ :=
    candidateCollisionAtomEquivOccurrences parameters hL m hcap₁ hcap₂ hm tau htau
  obtain ⟨orderBound, horderBound, horders⟩ :=
    candidate_native_event_times_ordered parameters hL m hcap₁ hcap₂ hm tau htau
  refine ⟨min mapBound orderBound, lt_min hmapBound horderBound, ?_⟩
  intro u hu epsilon hepsilon
  obtain ⟨eventMap, heventMap⟩ := hmaps u
    ⟨hu.1, hu.2.trans (min_le_left _ _)⟩ epsilon hepsilon
  let collisionMap := eventMap.trans (collisionOccurrenceHorizonCast hHorizon)
  let events : AssociatedAtomEventCorrespondence M.data epsilon
      (toySeparatedPolygonTrajectory m tau u epsilon) tauNN := {
    eventTime := fun atom => (eventMap (hC.cAtomEquivAtom.symm atom)).time
    collisionEquiv := collisionMap
    overlapEmbedding := { toFun := fun atom => (hO atom).elim
                          inj' := fun atom _ _ => (hO atom).elim }
    collision_time := fun _ => rfl
    overlap_time := fun atom => (hO atom).elim }
  have hformula : ∀ atom, (events.eventTime atom : ℝ) =
      match candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ atom with
      | Sum.inl index => toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
          (toyPolygonPairFirst m index.1.1 index.1.2)
          (toyPolygonPairSecond m index.1.1 index.1.2)
      | Sum.inr _ => tStar := by
    intro atom
    exact heventMap (hC.cAtomEquivAtom.symm atom)
  exact ⟨events, hformula, horders u
    ⟨hu.1, hu.2.trans (min_le_right _ _)⟩ events.eventTime hformula⟩

end

end Boltzmann.Molecule.ToyPathSequence
