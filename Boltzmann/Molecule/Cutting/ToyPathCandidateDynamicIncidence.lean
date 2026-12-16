module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateEventIncidence
public import Boltzmann.Molecule.Cutting.ToyPathCandidateAtomEvents

/-!
# Complete original line traversals and their actual velocity events

Every original line has an explicitly chosen incident native atom. Together
with the original line-path well-formedness this gives a complete actual
traversal; even the two upper empty continuations belong to nonempty global
lines. The actual collision correspondence and exact participation identity
then classify every velocity event of each original particle in the window.
No count-selected incidence or maximal-piece correspondence is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
variable (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
variable (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)

local notation "M" => candidate parameters hL m hcap₁ hcap₂
local notation "rankOf" => candidateLineEquivParticle parameters hL m hcap₁ hcap₂
local notation "indexOf" => candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂

/-- Each original global line contains an actual native atom. The core
witness is its adjacent interface (the last rank uses the last interface);
either appended particle uses the original isolated atom. -/
theorem candidate_line_has_atom (line : (M).data.incidence.Line) :
    ∃ atom : (M).data.incidence.Atom, (M).data.incidence.AtomOnLine atom line := by
  have hexists (rank : Fin ((2 * m + 2) + 2)) :
      ∃ atom : (M).data.incidence.Atom,
        match indexOf atom with
        | Sum.inl i => rank = Fin.castAdd 2 (i.1.2).castSucc ∨ rank = Fin.castAdd 2 (i.1.2).succ
        | Sum.inr _ => rank = Fin.natAdd (2 * m + 2) 0 ∨ rank = Fin.natAdd (2 * m + 2) 1 := by
    refine Fin.addCases (fun core => ?_) (fun tail => ?_) rank
    · by_cases hbound : core.val < 2 * m + 1
      · let atom : Fin (2 * m + 1) := ⟨core.val, hbound⟩
        let event : {index : Fin 4 × Fin (2 * m + 1) // index.2.val % 2 = index.1.val % 2} ⊕ Unit :=
          Sum.inl ⟨(⟨atom.val % 2, by omega⟩, atom), by dsimp; omega⟩
        refine ⟨(indexOf).symm event, ?_⟩
        rw [Equiv.apply_symm_apply]
        exact Or.inl (congrArg (Fin.castAdd 2) (Fin.ext rfl))
      · let atom : Fin (2 * m + 1) := ⟨2 * m, by omega⟩
        let event : {index : Fin 4 × Fin (2 * m + 1) // index.2.val % 2 = index.1.val % 2} ⊕ Unit :=
          Sum.inl ⟨(⟨atom.val % 2, by omega⟩, atom), by dsimp; omega⟩
        refine ⟨(indexOf).symm event, ?_⟩
        rw [Equiv.apply_symm_apply]
        apply Or.inr
        apply congrArg (Fin.castAdd 2)
        apply Fin.ext
        have := core.isLt
        change core.val = 2 * m + 1
        omega
    · refine ⟨(indexOf).symm (Sum.inr ()), ?_⟩
      rw [Equiv.apply_symm_apply]
      fin_cases tail <;> simp
  obtain ⟨atom, hatom⟩ := hexists (rankOf line)
  exact ⟨atom, (candidate_atomOnLine_iff_event_ranks parameters hL m hcap₁ hcap₂ atom line).mpr hatom⟩

/-- Each original line has nonempty original end edges and a complete
original parent traversal with both edge and atom lists duplicate-free. -/
theorem candidate_line_complete_traversal (line : (M).data.incidence.Line) :
    let hpath := (M).wellFormed.linePathWellFormed
    (M).data.incidence.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd ∧
    (M).data.incidence.edgeForm (hpath.lineEnds.topEndOf line).1 ≠ .emptyEnd ∧
      ∃ (start : (M).data.incidence.Atom)
        (walk : (M).data.incidence.LineTraversal (hpath.lineEnds.bottomEndOf line).1 start
          (hpath.lineEnds.topEndOf line).1),
        walk.edges.Nodup ∧ walk.atoms.Nodup ∧
          walk.edges.toFinset = (M).data.incidence.edgesOfLine line := by
  let hpath := (M).wellFormed.linePathWellFormed
  have hnonempty : (M).data.incidence.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro hempty
    obtain ⟨atom, hatom⟩ := candidate_line_has_atom parameters hL m hcap₁ hcap₂ line
    have hmem := ((M).data.incidence.mem_atomsOnLine line atom).mpr hatom
    rw [(M).data.incidence.atomsOnLine_eq_empty_of_bottom_emptyEnd hpath line hempty] at hmem
    exact Finset.notMem_empty atom hmem
  exact ⟨hnonempty, hpath.exists_traversal_of_bottom_not_emptyEnd line hnonempty⟩

/-- The same original associated atom-event correspondence retains its
clock, strict interior times, layer windows and parent order, and completely
classifies every original particle's velocity jumps in the local horizon.
The original incident atom is obtained from the actual collision bijection,
not from an assumed event or line-incidence certificate. -/
theorem candidate_associated_atom_events_dynamic_incidence
    (hm : 2 ≤ m) (tau : ℝ) (htau : 0 < tau) :
    let alpha := Real.pi / (2 * m + 2)
    let angle := fun label : Fin (2 * m + 2) => (2 * (label.val : ℝ) - 1 / 2) * alpha
    let c := Real.tan (2 * alpha)
    let X := fun label => Real.cos (angle label) - c * Real.sin (angle label)
    let V := fun label => (c / tau) * Real.sin (angle label)
    let tStar := (tau * (1 + Real.tan ((0 - 3 / 2) * alpha) / c)) / 2
    let tauNN : ℝ≥0 := ⟨tau, htau.le⟩
    ∃ eta : ℝ, 0 < eta ∧ ∀ u ∈ Set.Ioc 0 eta, ∀ epsilon ∈ Set.Ioo (0 : ℝ) 1,
      ∃ events : AssociatedAtomEventCorrespondence (M).data epsilon
          (toySeparatedPolygonTrajectory m tau u epsilon) tauNN,
        (∀ atom, (events.eventTime atom : ℝ) =
          match indexOf atom with
          | Sum.inl index => toyAffineCrossingTime (fun label => X label + u * V label ^ 2) V
              (toyPolygonPairFirst m index.1.1 index.1.2)
              (toyPolygonPairSecond m index.1.1 index.1.2)
          | Sum.inr _ => tStar) ∧
        (∀ atom, 0 < events.eventTime atom ∧ (events.eventTime atom : ℝ) < 2 * tau) ∧
        (∀ atom, events.eventTime atom ∈ associatedLayerTimeWindow (M).data tauNN
          ((M).data.layers.atomLayer atom)) ∧
        (∀ {parent child}, (M).data.incidence.Parent parent child →
          events.eventTime child < events.eventTime parent) ∧
        (∀ time ∈ Set.Icc 0 (associatedTransportTime (M).data tauNN),
          ∀ line : (M).data.incidence.Line,
            VelocityDiscontinuousAt (toySeparatedPolygonTrajectory m tau u epsilon) (rankOf line) time ↔
              ∃ atom : (M).data.incidence.Atom,
                (M).data.incidence.AtomOnLine atom line ∧ time = events.eventTime atom) := by
  let tauNN : ℝ≥0 := ⟨tau, htau.le⟩
  obtain ⟨etaEvents, hetaEvents, hevents⟩ :=
    candidate_associated_atom_events parameters hL m hcap₁ hcap₂ hm tau htau
  obtain ⟨etaIncidence, hetaIncidence, hincidence⟩ :=
    candidate_atomOnLine_iff_participates parameters hL m hcap₁ hcap₂ hm tau htau
  obtain ⟨etaAdmissible, hetaAdmissible, hadmissible⟩ :=
    toySeparatedPolygonTrajectory_admissible_nonoverlap m hm tau htau
  refine ⟨min etaEvents (min etaIncidence etaAdmissible),
    lt_min hetaEvents (lt_min hetaIncidence hetaAdmissible), ?_⟩
  intro u hu epsilon hepsilon
  have huEvents : u ∈ Set.Ioc 0 etaEvents := ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
  have huIncidence : u ∈ Set.Ioc 0 etaIncidence :=
    ⟨hu.1, hu.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have huAdmissible : u ∈ Set.Ioc 0 etaAdmissible :=
    ⟨hu.1, hu.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨events, hclock, hinterior, hlayer, hparent⟩ := hevents u huEvents epsilon hepsilon
  have hadm := (hadmissible u huAdmissible epsilon hepsilon).1
  refine ⟨events, hclock, hinterior, hlayer, hparent, ?_⟩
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
        (associatedTransportTime (M).data tauNN) := ⟨time, htime, hcollision⟩
    obtain ⟨atom, hatom⟩ := events.collisionEquiv.surjective event
    have hevent : events.eventTime atom.1 = time :=
      (events.collision_time atom).trans
        (congrArg (fun original => CollisionOccurrenceOn.time original) hatom)
    have hpart := (hadm.toy_participates_iff_discontinuous hwindow (rankOf line)).mpr hjump
    have hpartAt : ParticleParticipatesInCollisionAt epsilon
        (toySeparatedPolygonTrajectory m tau u epsilon) (events.eventTime atom.1) (rankOf line) := by
      rw [hevent]
      exact hpart
    exact ⟨atom.1, (hincidence u huIncidence epsilon hepsilon atom.1 line
      (events.eventTime atom.1) (hclock atom.1)).mpr hpartAt, hevent.symm⟩
  · rintro ⟨atom, hon, hevent⟩
    have hpart := (hincidence u huIncidence epsilon hepsilon atom line
      (events.eventTime atom) (hclock atom)).mp hon
    rw [← hevent] at hpart
    exact (hadm.toy_participates_iff_discontinuous hwindow (rankOf line)).mp hpart

end

end Boltzmann.Molecule.ToyPathSequence
