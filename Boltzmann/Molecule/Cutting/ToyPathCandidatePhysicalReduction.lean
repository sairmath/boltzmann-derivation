module

public import Boltzmann.Molecule.Cutting.ToyAssociatedReductionFromEvents
public import Boltzmann.Molecule.Cutting.ToyPathCandidateDynamicIncidence
public import Boltzmann.Molecule.Cutting.ToySeparatedPolygonRegularity
public import Boltzmann.Molecule.Cutting.ToySeparatedPolygonWindowCoverage

/-!
# An actual associated reduction of the original native path candidate

The original candidate is reduced from the complete separated trajectory.
Its original atoms are actual collisions, its original edge identities
are actual global maximal pieces, and every original port has the correct
incoming or outgoing collision germ. The actual particle of a represented
edge is its original label minus one. No output incidence, piece count,
upper-atom condition, or topological reduction is an assumption.

The physical time width and sphere diameter are retained explicitly. This
result establishes the original associated reduction and non-overlap. It
does not assert a prescribed nonzero operator contribution or a positive
measure set of initial data, nor does it prove Proposition 10.4 or 11.24.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere
open scoped NNReal

/-- The actual separated raw trajectory admits the original associated
topological reduction to the same native candidate, with every represented
edge's original physical label and native event-time formula preserved,
together with global-in-time non-overlap.
One positive perturbation bound is fixed before choosing the diameter. -/
theorem candidate_associated_topological_reduction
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
    let M := candidate parameters hL m hcap₁ hcap₂
    let tauNN : ℝ≥0 := ⟨tau, htau.le⟩
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta, ∀ epsilon ∈ Set.Ioo (0 : ℝ) 1,
      ∃ reduction : AssociatedTopologicalReduction M.data epsilon
          (toySeparatedPolygonTrajectory m tau u epsilon) tauNN,
        (∀ atom, (reduction.events.eventTime atom : ℝ) =
          match candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ atom with
          | Sum.inl index => toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
              (toyPolygonPairFirst m index.1.1 index.1.2)
              (toyPolygonPairSecond m index.1.1 index.1.2)
          | Sum.inr _ => tStar) ∧
        (∀ (segment : M.data.incidence.MaximalOvSegment) (edge : M.data.incidence.Edge),
          edge ∈ segment.val →
          (reduction.segmentPieceEquiv segment).val.particle =
            candidateLineEquivParticle parameters hL m hcap₁ hcap₂
              (M.data.incidence.lineOfEdge edge)) ∧
        (∀ time : ℝ≥0, Nonoverlap epsilon (toySeparatedPolygonTrajectory m tau u epsilon time)) := by
  let M := candidate parameters hL m hcap₁ hcap₂
  let tauNN : ℝ≥0 := ⟨tau, htau.le⟩
  let horizon : ℝ≥0 := ⟨2 * tau, by positivity⟩
  have hHorizon : horizon = associatedTransportTime M.data tauNN := by
    apply NNReal.eq
    change 2 * tau = (2 : ℝ) * tau
    rfl
  have hWindow : associatedReductionTimeWindow M.data tauNN =
      {time : ℝ≥0 | (time : ℝ) ∈ Set.Icc 0 (2 * tau)} := by
    unfold associatedReductionTimeWindow
    rw [← hHorizon]
    rfl
  obtain ⟨eventBound, heventBound, hevents⟩ :=
    candidate_associated_atom_events_dynamic_incidence parameters hL m hcap₁ hcap₂ hm tau htau
  obtain ⟨admissibleBound, hadmissibleBound, hadmissible⟩ :=
    toySeparatedPolygonTrajectory_admissible_nonoverlap m hm tau htau
  obtain ⟨coverageBound, hcoverageBound, hcoverage⟩ :=
    toySeparatedPolygonTrajectory_endpoint_continuous_and_piece_coverage m hm tau htau
  refine ⟨min eventBound (min admissibleBound coverageBound),
    lt_min heventBound (lt_min hadmissibleBound hcoverageBound), ?_⟩
  intro u hu epsilon hepsilon
  have huEvents : u ∈ Set.Ioc 0 eventBound := ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
  have huAdmissible : u ∈ Set.Ioc 0 admissibleBound :=
    ⟨hu.1, hu.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have huCoverage : u ∈ Set.Icc 0 coverageBound :=
    ⟨hu.1.le, hu.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨events, hclock, hinterior, hlayer, hparent, hEvents⟩ := hevents u huEvents epsilon hepsilon
  obtain ⟨hAdmissible, hNonoverlap⟩ := hadmissible u huAdmissible epsilon hepsilon
  obtain ⟨hEndpoint, hPieceWindow⟩ := hcoverage u huCoverage epsilon
  have hregular := toySeparatedPolygonTrajectory_position_velocity_regular m hm tau htau u epsilon
  have hAdmissibleAssociated : AdmissibleTrajectoryOn epsilon
      (toySeparatedPolygonTrajectory m tau u epsilon) (associatedReductionTimeWindow M.data tauNN) := by
    rw [hWindow]
    exact hAdmissible
  have hinteriorAssociated : ∀ atom, 0 < events.eventTime atom ∧
      events.eventTime atom < associatedTransportTime M.data tauNN := by
    intro atom
    refine ⟨(hinterior atom).1, ?_⟩
    rw [← hHorizon]
    exact (hinterior atom).2
  have hPieceWindowAssociated :
      ∀ piece : MaximalTrajectoryLinearPiece (toySeparatedPolygonTrajectory m tau u epsilon)
          (associatedTransportTime M.data tauNN),
        (piece.val.times ∩ associatedReductionTimeWindow M.data tauNN).Nonempty := by
    unfold associatedReductionTimeWindow
    rw [← hHorizon]
    exact hPieceWindow
  obtain ⟨reduction, heventEq, howner⟩ := toy_associatedReduction_of_cMolecule_events
    M.data M.wellFormed (candidate_C parameters hL m hcap₁ hcap₂)
    (candidate_line_has_atom parameters hL m hcap₁ hcap₂)
    (candidateLineEquivParticle parameters hL m hcap₁ hcap₂)
    epsilon hepsilon.1 tauNN htau (by decide) (show 1 ≤ M.data.layers.bounds.ellLo by change 1 ≤ 1; exact le_rfl)
    (toySeparatedPolygonTrajectory m tau u epsilon) hAdmissibleAssociated events
    hinteriorAssociated (fun _ _ h => hparent h) hlayer (fun line time h => hEvents time h line)
    (fun particle _times hconnected hcontinuous =>
      toySeparatedPolygonTrajectory_freeFlightOn_of_particle_continuous
        m hm tau htau u epsilon particle hconnected hcontinuous)
    (fun particle => (hregular particle).1) (fun particle => (hregular particle).2)
    (fun particle => (hEndpoint particle).1) hPieceWindowAssociated
  refine ⟨reduction, ?_, howner, hNonoverlap⟩
  rw [heventEq]
  exact hclock

end Boltzmann.Molecule.ToyPathSequence
