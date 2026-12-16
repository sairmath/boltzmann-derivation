module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateEventIncidence
public import Boltzmann.Molecule.Cutting.ToySeparatedPolygonOccurrences
public import Boltzmann.Molecule.AssociatedReductionIsoTransport

/-!
# Candidate event correspondence uniform in the later scale parameters

The three perturbation bounds are obtained solely from the actual separated
polygon trajectory, before any candidate scale record or cap proof is given.
For each later valid record, its original collision-atom/event-index map is
composed with the same native event equivalence. The exact static original
line incidence then identifies each physical particle's full velocity-event
set. No candidate equality, cardinality correspondence, or quantifier exchange
is used. This module supplies original events and their exact clock and jump
classification; layer/parent time laws and maximal-piece assembly are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- The geometric perturbation interval precedes every later scale record.
The actual original event clock and every original line's complete physical
jump classification are retained for that same candidate and diameter. -/
theorem candidate_associated_atom_events_uniform_parameters
    (m : ℕ) (hm : 2 ≤ m) (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let tStar := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
    let tauNN : ℝ≥0 := ⟨tau, htau.le⟩
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta,
      ∀ (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
        (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
        (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2),
      ∀ epsilon ∈ Set.Ioo (0 : ℝ) 1,
      let M := candidate parameters hL m hcap₁ hcap₂
      ∃ events : AssociatedAtomEventCorrespondence M.data epsilon
          (toySeparatedPolygonTrajectory m tau u epsilon) tauNN,
        (∀ atom, (events.eventTime atom : ℝ) =
          match candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ atom with
          | Sum.inl index => toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
              (toyPolygonPairFirst m index.1.1 index.1.2)
              (toyPolygonPairSecond m index.1.1 index.1.2)
          | Sum.inr _ => tStar) ∧
        (∀ time ∈ Set.Icc 0 (associatedTransportTime M.data tauNN),
          ∀ line : M.data.incidence.Line,
            VelocityDiscontinuousAt (toySeparatedPolygonTrajectory m tau u epsilon)
              (candidateLineEquivParticle parameters hL m hcap₁ hcap₂ line) time ↔
              ∃ atom : M.data.incidence.Atom,
                M.data.incidence.AtomOnLine atom line ∧ time = events.eventTime atom) := by
  let alpha := Real.pi / (2 * m + 2)
  let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
  let c := Real.tan (2 * alpha)
  let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
  let V := fun label => (c / tau) * Real.sin (angle label)
  let tStar := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
  let tauNN : ℝ≥0 := ⟨tau, htau.le⟩
  let horizon : ℝ≥0 := ⟨2 * tau, by positivity⟩
  obtain ⟨etaEvents, hetaEvents, hevents⟩ :=
    toySeparatedPolygonTrajectory_collision_occurrence_equiv m hm tau htau
  obtain ⟨etaRanks, hetaRanks, hranks⟩ :=
    toySeparatedPolygonTrajectory_participates_iff_event_ranks m hm tau htau
  obtain ⟨etaAdmissible, hetaAdmissible, hadmissible⟩ :=
    toySeparatedPolygonTrajectory_admissible_nonoverlap m hm tau htau
  refine ⟨min etaEvents (min etaRanks etaAdmissible),
    lt_min hetaEvents (lt_min hetaRanks hetaAdmissible), ?_⟩
  intro u hu parameters hL hcap₁ hcap₂ epsilon hepsilon
  let M := candidate parameters hL m hcap₁ hcap₂
  let indexOf := candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂
  let rankOf := candidateLineEquivParticle parameters hL m hcap₁ hcap₂
  have huEvents : u ∈ Set.Ioc 0 etaEvents := ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
  have huRanks : u ∈ Set.Ioc 0 etaRanks :=
    ⟨hu.1, hu.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have huAdmissible : u ∈ Set.Ioc 0 etaAdmissible :=
    ⟨hu.1, hu.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨nativeMap, hcore, htail⟩ := hevents u huEvents epsilon hepsilon
  have hHorizon : horizon = associatedTransportTime M.data tauNN := by
    apply NNReal.eq
    change 2 * tau = (2 : ℝ) * tau
    rfl
  have hC : M.data.incidence.IsCMolecule := candidate_C parameters hL m hcap₁ hcap₂
  have hO (atom : M.data.incidence.OverlapAtom) : False := by
    have hoverlap := atom.2
    rw [hC atom.1] at hoverlap
    cases hoverlap
  let eventMap := (candidateCollisionAtomEquivEventIndex parameters hL m hcap₁ hcap₂).trans
    (nativeMap.trans (collisionOccurrenceHorizonCast hHorizon))
  let events : AssociatedAtomEventCorrespondence M.data epsilon
      (toySeparatedPolygonTrajectory m tau u epsilon) tauNN := {
    eventTime := fun atom => (nativeMap (indexOf atom)).time
    collisionEquiv := eventMap
    overlapEmbedding := { toFun := fun atom => (hO atom).elim
                          inj' := fun atom _ _ => (hO atom).elim }
    collision_time := fun _ => rfl
    overlap_time := fun atom => (hO atom).elim }
  have hclock (atom : M.data.incidence.Atom) : (events.eventTime atom : ℝ) =
      match indexOf atom with
      | Sum.inl index => toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
          (toyPolygonPairFirst m index.1.1 index.1.2)
          (toyPolygonPairSecond m index.1.1 index.1.2)
      | Sum.inr _ => tStar := by
    change ((nativeMap (indexOf atom)).val : ℝ) = _
    cases hi : indexOf atom with
    | inl index => exact hcore index
    | inr isolated => cases isolated; exact htail
  have hincidence (atom : M.data.incidence.Atom) (line : M.data.incidence.Line) :
      M.data.incidence.AtomOnLine atom line ↔
        VelocityDiscontinuousAt (toySeparatedPolygonTrajectory m tau u epsilon)
          (rankOf line) (events.eventTime atom) := by
    have hphysical := (hranks u huRanks epsilon hepsilon (indexOf atom)
      (events.eventTime atom) (hclock atom) (rankOf line)).1
    have hnative := candidate_atomOnLine_iff_event_ranks parameters hL m hcap₁ hcap₂ atom line
    change M.data.incidence.AtomOnLine atom line ↔
      (match indexOf atom with
      | Sum.inl i => rankOf line = Fin.castAdd 2 (i.1.2).castSucc ∨
          rankOf line = Fin.castAdd 2 (i.1.2).succ
      | Sum.inr _ => rankOf line = Fin.natAdd (2 * m + 2) 0 ∨
          rankOf line = Fin.natAdd (2 * m + 2) 1) at hnative
    cases hi : indexOf atom with
    | inl index =>
      simp only [hi] at hnative hphysical
      exact hnative.trans hphysical.symm
    | inr isolated =>
      simp only [hi] at hnative hphysical
      exact hnative.trans hphysical.symm
  have hadm := (hadmissible u huAdmissible epsilon hepsilon).1
  refine ⟨events, hclock, ?_⟩
  intro time htime line
  have hwindow : time ∈ {t : ℝ≥0 | (t : ℝ) ∈ Set.Icc 0 (2 * tau)} := by
    change (0 : ℝ) ≤ (time : ℝ) ∧ (time : ℝ) ≤ 2 * tau
    constructor
    · positivity
    · have hle := htime.2
      change time ≤ (2 : ℝ≥0) * tauNN at hle
      exact_mod_cast hle
  constructor
  · intro hjump
    have hcollision : CollisionAt epsilon (toySeparatedPolygonTrajectory m tau u epsilon) time :=
      hadm.collisionLaw hwindow ⟨rankOf line, hjump⟩
    let event : CollisionOccurrenceOn epsilon (toySeparatedPolygonTrajectory m tau u epsilon)
        (associatedTransportTime M.data tauNN) := ⟨time, htime, hcollision⟩
    obtain ⟨atom, hatom⟩ := events.collisionEquiv.surjective event
    have hevent : events.eventTime atom.1 = time :=
      (events.collision_time atom).trans
        (congrArg (fun original => CollisionOccurrenceOn.time original) hatom)
    refine ⟨atom.1, (hincidence atom.1 line).mpr ?_, hevent.symm⟩
    rw [hevent]
    exact hjump
  · rintro ⟨atom, hon, hevent⟩
    rw [hevent]
    exact (hincidence atom line).mp hon

end

end Boltzmann.Molecule.ToyPathSequence
