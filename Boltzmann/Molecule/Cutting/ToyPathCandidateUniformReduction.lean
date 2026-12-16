module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateUniformEvents
public import Boltzmann.Molecule.Cutting.ToyPathCandidateUniformEventDomain
public import Boltzmann.Molecule.Cutting.ToyPathCandidatePhysicalReduction

/-!
# Actual native candidate reduction uniform in all later scale parameters

All perturbation bounds come from parameter-independent trajectory geometry,
event correspondences, strict event domains, and global-piece coverage.
Their minimum is fixed before any candidate scale record or diameter is
supplied. The existing actual line-traversal constructor then builds the
full original associated reduction, retaining its native clock, strict
Definition 7.3 time domain, original edge-owner particle labels, and global
non-overlap. No exchange of parameter-dependent existential quantifiers or
cross-parameter molecule identification is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere
open scoped NNReal

/-- The original full associated reduction exists on one perturbation
interval chosen before every later source parameter record and diameter.
Its clock, strict original time domain, edge-owner particle identity and
all-time non-overlap belong to the same actual trajectory and candidate. -/
theorem candidate_associated_topological_reduction_uniform_parameters
    (m : ℕ) (hm : 2 ≤ m) (tau : PositiveLayerWidth) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / (tau.1 : ℝ)) * Real.sin (angle label)
    let tStar := ((tau.1 : ℝ) * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta,
      ∀ (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
        (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
        (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2),
      ∀ epsilon ∈ Set.Ioo (0 : ℝ) 1,
      let M := candidate parameters hL m hcap₁ hcap₂
      ∃ reduction : AssociatedTopologicalReduction M.data epsilon
          (toySeparatedPolygonTrajectory m tau.1 u epsilon) tau.1,
        (∀ atom, (reduction.events.eventTime atom : ℝ) =
          match candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂ atom with
          | Sum.inl index => toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
              (toyPolygonPairFirst m index.1.1 index.1.2)
              (toyPolygonPairSecond m index.1.1 index.1.2)
          | Sum.inr _ => tStar) ∧
        reduction.events.eventTime ∈ definition73AssociatedTimeDomain M.data.layers tau ∧
        (∀ (segment : M.data.incidence.MaximalOvSegment) (edge : M.data.incidence.Edge),
          edge ∈ segment.val →
          (reduction.segmentPieceEquiv segment).val.particle =
            candidateLineEquivParticle parameters hL m hcap₁ hcap₂
              (M.data.incidence.lineOfEdge edge)) ∧
        (∀ time : ℝ≥0, Nonoverlap epsilon
          (toySeparatedPolygonTrajectory m tau.1 u epsilon time)) := by
  have htau : 0 < (tau.1 : ℝ) := tau.2
  let horizon : ℝ≥0 := ⟨2 * (tau.1 : ℝ), by positivity⟩
  obtain ⟨eventBound, heventBound, hevents⟩ :=
    candidate_associated_atom_events_uniform_parameters m hm tau.1 htau
  obtain ⟨domainBound, hdomainBound, hdomains⟩ :=
    candidate_native_event_times_uniform_domain m hm tau
  obtain ⟨admissibleBound, hadmissibleBound, hadmissible⟩ :=
    toySeparatedPolygonTrajectory_admissible_nonoverlap m hm tau.1 htau
  obtain ⟨coverageBound, hcoverageBound, hcoverage⟩ :=
    toySeparatedPolygonTrajectory_endpoint_continuous_and_piece_coverage m hm tau.1 htau
  refine ⟨min (min eventBound domainBound) (min admissibleBound coverageBound),
    lt_min (lt_min heventBound hdomainBound) (lt_min hadmissibleBound hcoverageBound), ?_⟩
  intro u hu parameters hL hcap₁ hcap₂ epsilon hepsilon
  let M := candidate parameters hL m hcap₁ hcap₂
  have huEvents : u ∈ Set.Ioc 0 eventBound :=
    ⟨hu.1, hu.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have huDomain : u ∈ Set.Ioc 0 domainBound :=
    ⟨hu.1, hu.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have huAdmissible : u ∈ Set.Ioc 0 admissibleBound :=
    ⟨hu.1, hu.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have huCoverage : u ∈ Set.Icc 0 coverageBound :=
    ⟨hu.1.le, hu.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨events, hclock, hEvents⟩ :=
    hevents u huEvents parameters hL hcap₁ hcap₂ epsilon hepsilon
  obtain ⟨hDomain, hinterior, hparent⟩ :=
    hdomains u huDomain parameters hL hcap₁ hcap₂ events.eventTime hclock
  obtain ⟨hAdmissible, hNonoverlap⟩ := hadmissible u huAdmissible epsilon hepsilon
  obtain ⟨hEndpoint, hPieceWindow⟩ := hcoverage u huCoverage epsilon
  have hregular := toySeparatedPolygonTrajectory_position_velocity_regular m hm tau.1 htau u epsilon
  have hHorizon : horizon = associatedTransportTime M.data tau.1 := by
    apply NNReal.eq
    change 2 * (tau.1 : ℝ) = (2 : ℝ) * (tau.1 : ℝ)
    rfl
  have hWindow : associatedReductionTimeWindow M.data tau.1 =
      {time : ℝ≥0 | (time : ℝ) ∈ Set.Icc 0 (2 * (tau.1 : ℝ))} := by
    unfold associatedReductionTimeWindow
    rw [← hHorizon]
    rfl
  have hAdmissibleAssociated : AdmissibleTrajectoryOn epsilon
      (toySeparatedPolygonTrajectory m tau.1 u epsilon)
      (associatedReductionTimeWindow M.data tau.1) := by
    rw [hWindow]
    exact hAdmissible
  have hinteriorAssociated : ∀ atom, 0 < events.eventTime atom ∧
      events.eventTime atom < associatedTransportTime M.data tau.1 := by
    intro atom
    refine ⟨(hinterior atom).1, ?_⟩
    rw [← hHorizon]
    exact (hinterior atom).2
  have hlayer : ∀ atom, events.eventTime atom ∈ associatedLayerTimeWindow M.data tau.1
      (M.data.layers.atomLayer atom) := by
    intro atom
    have hbounds := definition73AssociatedTimeDomain_layer_bounds hDomain atom
    have hlow : 1 ≤ (M.data.layers.atomLayer atom).val :=
      AtomLayer.lower_le (M.data.layers.atomLayer atom)
    rw [associatedLayerTimeWindow_eq_layerTimeWindow_of_ellLo_eq_one (by rfl)]
    change (((M.data.layers.atomLayer atom).val - 1 : ℕ) : ℝ≥0) * tau.1 ≤
        events.eventTime atom ∧ events.eventTime atom ≤
        ((M.data.layers.atomLayer atom).val : ℝ≥0) * tau.1
    constructor
    · have hreal : (((M.data.layers.atomLayer atom).val - 1 : ℕ) : ℝ) * (tau.1 : ℝ) ≤
          (events.eventTime atom : ℝ) := by
        simpa only [Nat.cast_sub hlow, Nat.cast_one] using hbounds.1.le
      exact_mod_cast hreal
    · exact_mod_cast hbounds.2.le
  have hPieceWindowAssociated :
      ∀ piece : MaximalTrajectoryLinearPiece (toySeparatedPolygonTrajectory m tau.1 u epsilon)
          (associatedTransportTime M.data tau.1),
        (piece.val.times ∩ associatedReductionTimeWindow M.data tau.1).Nonempty := by
    unfold associatedReductionTimeWindow
    rw [← hHorizon]
    exact hPieceWindow
  obtain ⟨reduction, heventEq, howner⟩ := toy_associatedReduction_of_cMolecule_events
    M.data M.wellFormed (candidate_C parameters hL m hcap₁ hcap₂)
    (candidate_line_has_atom parameters hL m hcap₁ hcap₂)
    (candidateLineEquivParticle parameters hL m hcap₁ hcap₂)
    epsilon hepsilon.1 tau.1 tau.2 (by decide)
    (show 1 ≤ M.data.layers.bounds.ellLo by change 1 ≤ 1; exact le_rfl)
    (toySeparatedPolygonTrajectory m tau.1 u epsilon) hAdmissibleAssociated events
    hinteriorAssociated (fun _ _ h => hparent h) hlayer (fun line time h => hEvents time h line)
    (fun particle _times hconnected hcontinuous =>
      toySeparatedPolygonTrajectory_freeFlightOn_of_particle_continuous
        m hm tau.1 htau u epsilon particle hconnected hcontinuous)
    (fun particle => (hregular particle).1) (fun particle => (hregular particle).2)
    (fun particle => (hEndpoint particle).1) hPieceWindowAssociated
  refine ⟨reduction, ?_, ?_, howner, hNonoverlap⟩
  · rw [heventEq]
    exact hclock
  · rw [heventEq]
    exact hDomain

end Boltzmann.Molecule.ToyPathSequence
