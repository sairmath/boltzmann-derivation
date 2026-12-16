module

public import Boltzmann.HardSphere.Definition514ProjectedAssociatedAdmissibility
public import Boltzmann.HardSphere.Definition514AssociatedAtomCarrierGluing

/-!
# General associated forward event restriction for Definition 5.14

Starting from a label-compatible associated reduction of a general exact
Definition-5.7 F-molecule, this file restricts its complete atom--event
correspondence to one canonical residual or single-root component.  Collision
occurrences are restricted through an exact component-internal occurrence
equivalence; overlap occurrences retain their full unordered pairs by exact
pullback through the component particle embedding.

All clocks use `associatedTransportTime`, so arbitrary positive physical
layers are retained.  No C-molecule assumption is made and O-atoms are not
discarded.  Incidence and the remaining full-reduction fields are separate
obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

/-! ## Collision occurrence projection under local admissibility -/

/-- A collision of the projected trajectory is exactly an ambient collision
between two particles in the literal component range.  Only admissibility on
the queried time is needed in the local-to-ambient direction. -/
theorem definition514AssociatedProjectedCollisionAt_iff_componentCollisionTime
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (times : Set ℝ≥0)
    (admissible : AdmissibleTrajectoryOn epsilon trajectory times)
    (terminal : ℝ≥0) (hterminal : terminal ∈ times) :
    CollisionAt epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          componentLabels trajectory) terminal ↔
      terminal ∈ definition514ComponentCollisionTimes M Hprev epsilon
        ambientLabels trajectory part := by
  let embedding := definition514ComponentIndexEmbedding M Hprev ambientLabels
    part componentLabels
  constructor
  · rintro ⟨first, second, omega, hlocal⟩
    have hfirst : VelocityDiscontinuousAt trajectory (embedding first) terminal :=
      (definition514ProjectedComponentVelocityDiscontinuousAt_iff M Hprev
        ambientLabels part componentLabels trajectory first terminal).mp
          hlocal.discontinuities.first
    have hsecond : VelocityDiscontinuousAt trajectory (embedding second) terminal :=
      (definition514ProjectedComponentVelocityDiscontinuousAt_iff M Hprev
        ambientLabels part componentLabels trajectory second terminal).mp
          hlocal.discontinuities.second
    obtain ⟨ambientFirst, ambientSecond, ambientOmega, hambient⟩ :=
      admissible.collisionLaw hterminal ⟨embedding first, hfirst⟩
    rcases (hambient.discontinuities.only (embedding first)).mp hfirst with
      hfirstLeft | hfirstRight <;>
      rcases (hambient.discontinuities.only (embedding second)).mp hsecond with
        hsecondLeft | hsecondRight
    · exact False.elim (hlocal.discontinuities.distinct
        (embedding.injective (hfirstLeft.trans hsecondLeft.symm)))
    · refine ⟨componentLabels.symm first, componentLabels.symm second,
          ambientOmega, ?_⟩
      have hfirstEmbedding : embedding first =
          ambientLabels (definition514ComponentLineEmbedding M Hprev part
            (componentLabels.symm first)) := rfl
      have hsecondEmbedding : embedding second =
          ambientLabels (definition514ComponentLineEmbedding M Hprev part
            (componentLabels.symm second)) := rfl
      rw [← hfirstEmbedding, ← hsecondEmbedding]
      simpa only [hfirstLeft, hsecondRight] using hambient
    · refine ⟨componentLabels.symm first, componentLabels.symm second,
          -ambientOmega, ?_⟩
      have hfirstEmbedding : embedding first =
          ambientLabels (definition514ComponentLineEmbedding M Hprev part
            (componentLabels.symm first)) := rfl
      have hsecondEmbedding : embedding second =
          ambientLabels (definition514ComponentLineEmbedding M Hprev part
            (componentLabels.symm second)) := rfl
      rw [← hfirstEmbedding, ← hsecondEmbedding]
      simpa only [hfirstRight, hsecondLeft] using hambient.swap
    · exact False.elim (hlocal.discontinuities.distinct
        (embedding.injective (hfirstRight.trans hsecondRight.symm)))
  · rintro ⟨firstLine, secondLine, omega, hambient⟩
    let first := componentLabels firstLine
    let second := componentLabels secondLine
    refine ⟨first, second, omega, ?_⟩
    apply definition514CollisionAtPair_restrict_component M Hprev ambientLabels
      part componentLabels trajectory terminal first second omega
    change CollisionAtPair epsilon trajectory terminal
      (ambientLabels (definition514ComponentLineEmbedding M Hprev part
        (componentLabels.symm (componentLabels firstLine))))
      (ambientLabels (definition514ComponentLineEmbedding M Hprev part
        (componentLabels.symm (componentLabels secondLine)))) omega
    simpa only [Equiv.symm_apply_apply] using hambient

/-- Projected collision occurrences are exactly the ambient occurrences at
component-internal collision times, with the time coordinate unchanged. -/
def definition514AssociatedProjectedCollisionOccurrenceEquiv
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (horizon : ℝ≥0)
    (admissible : AdmissibleTrajectoryOn epsilon trajectory
      (Set.Icc 0 horizon)) :
    CollisionOccurrenceOn epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          componentLabels trajectory) horizon ≃
      {event : CollisionOccurrenceOn epsilon trajectory horizon //
        event.time ∈ definition514ComponentCollisionTimes M Hprev epsilon
          ambientLabels trajectory part} where
  toFun event := by
    have hcomponent :=
      (definition514AssociatedProjectedCollisionAt_iff_componentCollisionTime
        M Hprev ambientLabels part componentLabels trajectory (Set.Icc 0 horizon)
          admissible event.time event.time_mem_window).mp
            event.collisionAt
    exact ⟨⟨event.time, event.time_mem_window,
      definition514ProjectedCollisionAt_implies_ambient_of_admissibleOn M Hprev
        ambientLabels part componentLabels trajectory admissible event.time
          event.time_mem_window event.collisionAt⟩, hcomponent⟩
  invFun event :=
    ⟨event.1.time, event.1.time_mem_window,
      (definition514AssociatedProjectedCollisionAt_iff_componentCollisionTime
        M Hprev ambientLabels part componentLabels trajectory (Set.Icc 0 horizon)
          admissible event.1.time event.1.time_mem_window).mpr event.2⟩
  left_inv event := by apply Subtype.ext; rfl
  right_inv event := by apply Subtype.ext; apply Subtype.ext; rfl

@[simp]
theorem definition514AssociatedProjectedCollisionOccurrenceEquiv_time
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (horizon : ℝ≥0)
    (admissible : AdmissibleTrajectoryOn epsilon trajectory
      (Set.Icc 0 horizon))
    (event : CollisionOccurrenceOn epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels trajectory) horizon) :
    (definition514AssociatedProjectedCollisionOccurrenceEquiv M Hprev
      ambientLabels part componentLabels trajectory horizon admissible event
      ).1.time = event.time :=
  rfl

variable {d : ℕ} {epsilon : ℝ}
    (layerWidth : PositiveLayerWidth)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (ambientReduction : LabeledAssociatedTopologicalReduction M.1.data epsilon
      trajectory layerWidth.1 ambientLabels)

/-! ## Ambient collision classification from associated incidence -/

/-- A bottom-port line of an ambient C-atom supplies a participant in the
atom's assigned collision occurrence. -/
theorem definition514AssociatedAmbientBottomPort_participates
    (atom : M.1.data.incidence.CollisionAtom)
    (port : M.1.data.incidence.Port)
    (hport : port ∈ M.1.data.incidence.bottomPortsAt atom.1) :
    ParticleParticipatesInCollisionAt epsilon trajectory
      (ambientReduction.reduction.events.collisionEquiv atom).time
      (ambientLabels
        (M.1.data.incidence.lineOfEdge (M.1.data.incidence.portEdge port))) := by
  let edge := M.1.data.incidence.portEdge port
  let segment := M.1.data.incidence.maximalOvSegmentOf edge
  have hincidence : segment.IncidentAtOnSide atom.1 .bottom :=
    ⟨edge, M.1.data.incidence.mem_maximalOvSegmentOf edge,
      RawIncidence.edgeAtAtomOnBottom_portEdge hport⟩
  have htouch := ambientReduction.reduction.collision_incidence atom segment
    .bottom hincidence
  have hlabel := ambientReduction.matchesLabels edge
  simpa only [segment, hlabel] using htouch.2

/-- The bottom-port lines of an ambient C-atom give its exact assigned
collision, including the collision normal. -/
theorem definition514AssociatedAmbientCollisionAtPair_bottomPorts
    (atom : M.1.data.incidence.CollisionAtom) :
    let ports := M.1.data.incidence.bottomPortPair
      M.1.wellFormed.atomsHaveTwoBottomPorts atom.1
    ∃ omega : Velocity d,
      CollisionAtPair epsilon trajectory
        (ambientReduction.reduction.events.collisionEquiv atom).time
        (ambientLabels
          (M.1.data.incidence.lineOfEdge
            (M.1.data.incidence.portEdge ports.first)))
        (ambientLabels
          (M.1.data.incidence.lineOfEdge
            (M.1.data.incidence.portEdge ports.second))) omega := by
  intro ports
  obtain ⟨other, omega, hfirst⟩ :=
    definition514AssociatedAmbientBottomPort_participates M layerWidth
      ambientLabels trajectory ambientReduction atom ports.first ports.first_mem
  obtain ⟨other', omega', hsecond⟩ :=
    definition514AssociatedAmbientBottomPort_participates M layerWidth
      ambientLabels trajectory ambientReduction atom ports.second ports.second_mem
  have hne :
      ambientLabels
          (M.1.data.incidence.lineOfEdge
            (M.1.data.incidence.portEdge ports.first)) ≠
        ambientLabels
          (M.1.data.incidence.lineOfEdge
            (M.1.data.incidence.portEdge ports.second)) :=
    ambientLabels.injective.ne
      (RawIncidence.BottomPortPair.lineOfPortEdge_ne
        M.1.wellFormed.linePathWellFormed ports)
  rcases (hfirst.discontinuities.only _).mp hsecond.discontinuities.first with
    heq | heq
  · exact False.elim (hne heq.symm)
  · exact ⟨omega, heq ▸ hfirst⟩

/-- The assigned collision time is internal to one canonical component
exactly when its ambient C-atom is retained by that component. -/
theorem definition514AssociatedAmbientCollisionTime_iff_atom_retained
    (atom : M.1.data.incidence.CollisionAtom)
    (part : Option (Definition514SingleRoot M Hprev)) :
    (ambientReduction.reduction.events.collisionEquiv atom).time ∈
        definition514ComponentCollisionTimes M Hprev epsilon ambientLabels
          trajectory part ↔
      atom.1 ∈ M.1.data.atomsInMoleculeComponents
        (definition514ActualComponentSet M Hprev part) := by
  let ports := M.1.data.incidence.bottomPortPair
    M.1.wellFormed.atomsHaveTwoBottomPorts atom.1
  let first := M.1.data.incidence.lineOfEdge
    (M.1.data.incidence.portEdge ports.first)
  let second := M.1.data.incidence.lineOfEdge
    (M.1.data.incidence.portEdge ports.second)
  obtain ⟨omega, hcollision⟩ :=
    definition514AssociatedAmbientCollisionAtPair_bottomPorts M layerWidth
      ambientLabels trajectory ambientReduction atom
  have hfirstAtom : M.1.data.incidence.AtomOnLine atom.1 first := by
    refine ⟨ports.first, ?_, rfl⟩
    exact ((M.1.data.incidence.mem_bottomPortsAt atom.1 ports.first).mp
      ports.first_mem).1
  have hatomRange :=
    definition514AmbientAtom_mem_componentRange_iff_retained M Hprev part atom.1
  rw [← hatomRange]
  constructor
  · rintro ⟨firstLine, secondLine, nu, hrepresented⟩
    rcases hcollision.eq_or_swap hrepresented with ⟨hfirst, _⟩ | ⟨hfirst, _⟩
    · apply (definition514AtomRange_iff_incident_lineSupport M Hprev part
        atom.1 first hfirstAtom).mpr
      exact ⟨firstLine, ambientLabels.injective hfirst |>.symm⟩
    · apply (definition514AtomRange_iff_incident_lineSupport M Hprev part
        atom.1 first hfirstAtom).mpr
      exact ⟨secondLine, ambientLabels.injective hfirst |>.symm⟩
  · intro hatom
    have hfirstSupport :=
      (definition514AtomRange_iff_incident_lineSupport M Hprev part atom.1 first
        hfirstAtom).mp hatom
    let secondPortAtom : M.1.data.incidence.AtomOnLine atom.1 second := by
      refine ⟨ports.second, ?_, rfl⟩
      exact ((M.1.data.incidence.mem_bottomPortsAt atom.1 ports.second).mp
        ports.second_mem).1
    have hsecondSupport :=
      (definition514AtomRange_iff_incident_lineSupport M Hprev part atom.1
        second secondPortAtom).mp hatom
    obtain ⟨firstLine, hfirst⟩ := hfirstSupport
    obtain ⟨secondLine, hsecond⟩ := hsecondSupport
    refine ⟨firstLine, secondLine, omega, ?_⟩
    simpa only [hfirst, hsecond] using hcollision

/-! ## Exact local collision equivalence and common event time -/

include ambientReduction

/-- Ambient associated admissibility, rewritten on the literally equal
component associated horizon. -/
theorem definition514AssociatedAmbientAdmissibleOn_componentHorizon
    (part : Option (Definition514SingleRoot M Hprev)) :
    AdmissibleTrajectoryOn epsilon trajectory
      (Set.Icc 0 (associatedTransportTime
        (definition514ComponentPart M Hprev part).data layerWidth.1)) := by
  have hadmissible := ambientReduction.reduction.trajectoryAdmissible
  change AdmissibleTrajectoryOn epsilon trajectory
    (Set.Icc 0 (associatedTransportTime M.1.data layerWidth.1)) at hadmissible
  rw [definition514Ambient_component_associatedTransportTime_eq M Hprev
    layerWidth.1 part] at hadmissible
  exact hadmissible

/-- Exact local C-atom--collision-occurrence equivalence obtained by
restricting the ambient associated correspondence to the actual component. -/
def definition514AssociatedForwardCollisionEquiv
    (part : Option (Definition514SingleRoot M Hprev)) :
    (definition514ComponentPart M Hprev part).data.incidence.CollisionAtom ≃
      CollisionOccurrenceOn epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          (componentLabels part) trajectory)
        (associatedTransportTime
          (definition514ComponentPart M Hprev part).data layerWidth.1) := by
  let restriction := definition514ActualComponentRestriction M Hprev part
  let horizon_eq :=
    definition514Ambient_component_associatedTransportTime_eq M Hprev
      layerWidth.1 part
  let ambientCollisionEquiv :=
    ambientReduction.reduction.events.collisionEquiv.trans
      (collisionOccurrenceHorizonCast horizon_eq)
  let retainedCollisionEquiv := ambientCollisionEquiv.subtypeEquiv
    (p := fun atom => atom.1 ∈ M.1.data.atomsInMoleculeComponents
      (definition514ActualComponentSet M Hprev part))
    (q := fun event => event.time ∈
      definition514ComponentCollisionTimes M Hprev epsilon ambientLabels
        trajectory part)
    (fun atom => by
      change atom.1 ∈ M.1.data.atomsInMoleculeComponents
          (definition514ActualComponentSet M Hprev part) ↔
        (ambientReduction.reduction.events.collisionEquiv atom).time ∈
          definition514ComponentCollisionTimes M Hprev epsilon ambientLabels
            trajectory part
      exact (definition514AssociatedAmbientCollisionTime_iff_atom_retained
        M Hprev layerWidth ambientLabels trajectory ambientReduction atom
          part).symm)
  let projectedOccurrenceEquiv :=
    definition514AssociatedProjectedCollisionOccurrenceEquiv M Hprev
      ambientLabels part (componentLabels part) trajectory
        (associatedTransportTime
          (definition514ComponentPart M Hprev part).data layerWidth.1)
        (definition514AssociatedAmbientAdmissibleOn_componentHorizon M Hprev
          layerWidth ambientLabels trajectory ambientReduction part)
  exact (restriction.cAtomEquivSelectedSource.trans retainedCollisionEquiv
    ).trans projectedOccurrenceEquiv.symm

/-- Collision restriction retains the exact ambient assigned event time. -/
@[simp]
theorem definition514AssociatedForwardCollisionEquiv_time
    (part : Option (Definition514SingleRoot M Hprev))
    (atom :
      (definition514ComponentPart M Hprev part).data.incidence.CollisionAtom) :
    (definition514AssociatedForwardCollisionEquiv M Hprev layerWidth
      ambientLabels componentLabels trajectory ambientReduction part atom
      ).time =
      (ambientReduction.reduction.events.collisionEquiv
        ((definition514ActualComponentRestriction M Hprev part
          ).cAtomEquivSelectedSource atom).1).time := by
  rfl

/-- The common local event time is the ambient event time of the exact
selected-source atom. -/
def definition514AssociatedForwardEventTime
    (part : Option (Definition514SingleRoot M Hprev))
    (atom : (definition514ComponentPart M Hprev part).data.incidence.Atom) :
    ℝ≥0 :=
  ambientReduction.reduction.events.eventTime
    (definition514ComponentAtomEmbedding M Hprev part atom)

/-- The common local time agrees with the restricted collision occurrence. -/
theorem definition514AssociatedForwardEventTime_collision
    (part : Option (Definition514SingleRoot M Hprev))
    (atom :
      (definition514ComponentPart M Hprev part).data.incidence.CollisionAtom) :
    definition514AssociatedForwardEventTime M Hprev layerWidth ambientLabels
        trajectory ambientReduction part atom.1 =
      (definition514AssociatedForwardCollisionEquiv M Hprev layerWidth
        ambientLabels componentLabels trajectory ambientReduction part atom
        ).time := by
  let restriction := definition514ActualComponentRestriction M Hprev part
  let sourceAtom := restriction.cAtomEquivSelectedSource atom
  rw [definition514AssociatedForwardCollisionEquiv_time]
  change ambientReduction.reduction.events.eventTime
      (definition514ComponentAtomEmbedding M Hprev part atom.1) =
    (ambientReduction.reduction.events.collisionEquiv sourceAtom.1).time
  rw [← ambientReduction.reduction.events.collision_time sourceAtom.1]
  congr 1
  exact (definition514ActualComponentRestriction_atom_source M Hprev part
    atom.1).symm

/-- An ambient labeled associated reduction itself supplies the exact
Definition-5.14 projected collision cover.  Surjectivity of its collision
correspondence selects the unique C-atom, and the canonical atom-family
partition then selects the component. -/
theorem definition514ProjectedCollisionOccurrenceCover_of_ambientAssociated
    : Definition514ProjectedCollisionOccurrenceCover (epsilon := epsilon)
      M Hprev ambientLabels componentLabels trajectory
        (associatedTransportTime M.1.data layerWidth.1) := by
  intro terminal hterminal hcollision
  let ambientEvent : CollisionOccurrenceOn epsilon trajectory
      (associatedTransportTime M.1.data layerWidth.1) :=
    ⟨terminal, hterminal, hcollision⟩
  let ambientAtom :=
    ambientReduction.reduction.events.collisionEquiv.symm ambientEvent
  let entry :=
    (definition514ComponentCollisionAtomFamilyEquiv M Hprev).symm ambientAtom
  let restriction := definition514ActualComponentRestriction M Hprev entry.1
  let sourceAtom := restriction.cAtomEquivSelectedSource entry.2
  have hatomRecover :
      definition514ComponentCollisionAtomFamilyEquiv M Hprev entry =
        ambientAtom := by
    exact (definition514ComponentCollisionAtomFamilyEquiv M Hprev
      ).apply_symm_apply ambientAtom
  have hsourceVal : sourceAtom.1.1 = ambientAtom.1 := by
    calc
      sourceAtom.1.1 =
          definition514ComponentAtomEmbedding M Hprev entry.1 entry.2.1 :=
        definition514ActualComponentRestriction_atom_source M Hprev entry.1
          entry.2.1
      _ = ambientAtom.1 := by
        simpa only [definition514ComponentCollisionAtomFamilyEquiv_apply_val,
          definition514ComponentAtomFamilyEquiv_apply] using
            congrArg Subtype.val hatomRecover
  have hsource : sourceAtom.1 = ambientAtom := Subtype.ext hsourceVal
  let localEvent := definition514AssociatedForwardCollisionEquiv M Hprev
    layerWidth ambientLabels componentLabels trajectory ambientReduction
      entry.1 entry.2
  have htime : localEvent.time = terminal := by
    calc
      localEvent.time =
          (ambientReduction.reduction.events.collisionEquiv sourceAtom.1
            ).time :=
        definition514AssociatedForwardCollisionEquiv_time M Hprev layerWidth
          ambientLabels componentLabels trajectory ambientReduction entry.1
            entry.2
      _ = (ambientReduction.reduction.events.collisionEquiv ambientAtom).time :=
        congrArg (fun atom =>
          (ambientReduction.reduction.events.collisionEquiv atom).time) hsource
      _ = ambientEvent.time := congrArg CollisionOccurrenceOn.time
        (ambientReduction.reduction.events.collisionEquiv.apply_symm_apply
          ambientEvent)
      _ = terminal := rfl
  exact ⟨entry.1, by simpa only [htime] using localEvent.collisionAt⟩

/-! ## Exact local overlap embedding -/

/-- Every bottom port of an ambient O-atom contributes its normalized
particle to the complete overlap pair assigned by the ambient associated
reduction. -/
theorem definition514AssociatedAmbientOverlapBottomPort_mem_pair
    (atom : M.1.data.incidence.OverlapAtom)
    (port : M.1.data.incidence.Port)
    (hport : port ∈ M.1.data.incidence.bottomPortsAt atom.1) :
    ambientLabels
        (M.1.data.incidence.lineOfEdge (M.1.data.incidence.portEdge port)) ∈
      (ambientReduction.reduction.events.overlapEmbedding atom).pair := by
  let edge := M.1.data.incidence.portEdge port
  let segment := M.1.data.incidence.maximalOvSegmentOf edge
  have hincidence : segment.IncidentAtOnSide atom.1 .bottom :=
    ⟨edge, M.1.data.incidence.mem_maximalOvSegmentOf edge,
      RawIncidence.edgeAtAtomOnBottom_portEdge hport⟩
  have htouch := ambientReduction.reduction.overlap_incidence atom segment
    .bottom hincidence
  have hlabel := ambientReduction.matchesLabels edge
  simpa only [segment, hlabel] using htouch.2

/-- The ambient overlap pair is exactly the unordered pair of the two
normalized bottom-port lines. -/
theorem definition514AssociatedAmbientOverlapPair_eq_bottomPorts
    (atom : M.1.data.incidence.OverlapAtom) :
    let ports := M.1.data.incidence.bottomPortPair
      M.1.wellFormed.atomsHaveTwoBottomPorts atom.1
    (ambientReduction.reduction.events.overlapEmbedding atom).pair =
      s(ambientLabels
          (M.1.data.incidence.lineOfEdge
            (M.1.data.incidence.portEdge ports.first)),
        ambientLabels
          (M.1.data.incidence.lineOfEdge
            (M.1.data.incidence.portEdge ports.second))) := by
  intro ports
  have hfirst := definition514AssociatedAmbientOverlapBottomPort_mem_pair M
    layerWidth ambientLabels trajectory ambientReduction atom ports.first
      ports.first_mem
  have hsecond := definition514AssociatedAmbientOverlapBottomPort_mem_pair M
    layerWidth ambientLabels trajectory ambientReduction atom ports.second
      ports.second_mem
  have hne :
      ambientLabels
          (M.1.data.incidence.lineOfEdge
            (M.1.data.incidence.portEdge ports.first)) ≠
        ambientLabels
          (M.1.data.incidence.lineOfEdge
            (M.1.data.incidence.portEdge ports.second)) :=
    ambientLabels.injective.ne
      (RawIncidence.BottomPortPair.lineOfPortEdge_ne
        M.1.wellFormed.linePathWellFormed ports)
  exact sym2_eq_pair_of_distinct_mem hfirst hsecond hne

/-- The complete ambient overlap pair of a retained local O-atom is supported
in the exact projected particle range. -/
theorem definition514AssociatedAmbientOverlapPair_supported
    (part : Option (Definition514SingleRoot M Hprev))
    (atom :
      (definition514ComponentPart M Hprev part).data.incidence.OverlapAtom) :
    let sourceAtom := (definition514ActualComponentRestriction M Hprev part
      ).oAtomEquivSelectedSource atom
    ∀ particle ∈
        (ambientReduction.reduction.events.overlapEmbedding sourceAtom.1).pair,
      particle ∈ Set.range (definition514ComponentIndexEmbedding M Hprev
        ambientLabels part (componentLabels part)) := by
  intro sourceAtom
  let ports := M.1.data.incidence.bottomPortPair
    M.1.wellFormed.atomsHaveTwoBottomPorts sourceAtom.1.1
  let first := M.1.data.incidence.lineOfEdge
    (M.1.data.incidence.portEdge ports.first)
  let second := M.1.data.incidence.lineOfEdge
    (M.1.data.incidence.portEdge ports.second)
  have hatomRange : sourceAtom.1.1 ∈
      Set.range (definition514ComponentAtomEmbedding M Hprev part) :=
    (definition514AmbientAtom_mem_componentRange_iff_retained M Hprev part
      sourceAtom.1.1).mpr sourceAtom.2
  have hfirstAtom : M.1.data.incidence.AtomOnLine sourceAtom.1.1 first := by
    refine ⟨ports.first, ?_, rfl⟩
    exact ((M.1.data.incidence.mem_bottomPortsAt sourceAtom.1.1 ports.first).mp
      ports.first_mem).1
  have hsecondAtom : M.1.data.incidence.AtomOnLine sourceAtom.1.1 second := by
    refine ⟨ports.second, ?_, rfl⟩
    exact ((M.1.data.incidence.mem_bottomPortsAt sourceAtom.1.1 ports.second).mp
      ports.second_mem).1
  have hfirstRange : ambientLabels first ∈ Set.range
      (definition514ComponentIndexEmbedding M Hprev ambientLabels part
        (componentLabels part)) :=
    (definition514AmbientLabel_mem_componentRange_iff M Hprev ambientLabels
      part (componentLabels part) first).mp
        ((definition514AtomRange_iff_incident_lineSupport M Hprev part
          sourceAtom.1.1 first hfirstAtom).mp hatomRange)
  have hsecondRange : ambientLabels second ∈ Set.range
      (definition514ComponentIndexEmbedding M Hprev ambientLabels part
        (componentLabels part)) :=
    (definition514AmbientLabel_mem_componentRange_iff M Hprev ambientLabels
      part (componentLabels part) second).mp
        ((definition514AtomRange_iff_incident_lineSupport M Hprev part
          sourceAtom.1.1 second hsecondAtom).mp hatomRange)
  have hpair := definition514AssociatedAmbientOverlapPair_eq_bottomPorts M
    layerWidth ambientLabels trajectory ambientReduction sourceAtom.1
  change (ambientReduction.reduction.events.overlapEmbedding sourceAtom.1).pair =
    s(ambientLabels first, ambientLabels second) at hpair
  intro particle hparticle
  rw [hpair] at hparticle
  rcases (show particle = ambientLabels first ∨
      particle = ambientLabels second by
        simpa only [Sym2.mem_iff] using hparticle) with h | h
  · simpa only [h] using hfirstRange
  · simpa only [h] using hsecondRange

/-- The common local event time agrees with the selected ambient overlap
occurrence. -/
theorem definition514AssociatedForwardEventTime_overlap
    (part : Option (Definition514SingleRoot M Hprev))
    (atom :
      (definition514ComponentPart M Hprev part).data.incidence.OverlapAtom) :
    definition514AssociatedForwardEventTime M Hprev layerWidth ambientLabels
        trajectory ambientReduction part atom.1 =
      (ambientReduction.reduction.events.overlapEmbedding
        ((definition514ActualComponentRestriction M Hprev part
          ).oAtomEquivSelectedSource atom).1).time := by
  let restriction := definition514ActualComponentRestriction M Hprev part
  let sourceAtom := restriction.oAtomEquivSelectedSource atom
  change ambientReduction.reduction.events.eventTime
      (definition514ComponentAtomEmbedding M Hprev part atom.1) =
    (ambientReduction.reduction.events.overlapEmbedding sourceAtom.1).time
  rw [← ambientReduction.reduction.events.overlap_time sourceAtom.1]
  congr 1
  exact (definition514ActualComponentRestriction_atom_source M Hprev part
    atom.1).symm

/-- The projected overlap occurrence retains the exact ambient time and pulls
back the complete unordered pair through the component particle embedding. -/
def definition514AssociatedForwardOverlapEvent
    (part : Option (Definition514SingleRoot M Hprev))
    (atom :
      (definition514ComponentPart M Hprev part).data.incidence.OverlapAtom) :
    OverlapOccurrenceOn epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        (componentLabels part) trajectory)
      (associatedTransportTime
        (definition514ComponentPart M Hprev part).data layerWidth.1) := by
  let sourceAtom := (definition514ActualComponentRestriction M Hprev part
    ).oAtomEquivSelectedSource atom
  let ambientEvent :=
    ambientReduction.reduction.events.overlapEmbedding sourceAtom.1
  let supported := definition514AssociatedAmbientOverlapPair_supported M Hprev
    layerWidth ambientLabels componentLabels trajectory ambientReduction part
      atom
  let localPair := definition514PullbackComponentPair M Hprev ambientLabels part
    (componentLabels part) ambientEvent.pair supported
  refine ⟨(definition514AssociatedForwardEventTime M Hprev layerWidth
      ambientLabels trajectory ambientReduction part atom.1, localPair), ?_, ?_⟩
  · rw [definition514AssociatedForwardEventTime_overlap M Hprev]
    rw [← definition514Ambient_component_associatedTransportTime_eq M Hprev
      layerWidth.1 part]
    exact ambientEvent.time_mem_window
  · have hoverlap := definition514ProjectedOverlapAtUnorderedPair_pullback
      M Hprev ambientLabels part (componentLabels part) trajectory
        ambientEvent.time ambientEvent.pair supported
          ambientEvent.overlapAtUnorderedPair
    rw [definition514AssociatedForwardEventTime_overlap M Hprev]
    exact hoverlap

@[simp]
theorem definition514AssociatedForwardOverlapEvent_time
    (part : Option (Definition514SingleRoot M Hprev))
    (atom :
      (definition514ComponentPart M Hprev part).data.incidence.OverlapAtom) :
    (definition514AssociatedForwardOverlapEvent M Hprev layerWidth
      ambientLabels componentLabels trajectory ambientReduction part atom
      ).time =
      definition514AssociatedForwardEventTime M Hprev layerWidth ambientLabels
        trajectory ambientReduction part atom.1 :=
  rfl

/-- Mapping the local projected pair forward recovers the complete ambient
pair of the exact selected-source occurrence. -/
@[simp]
theorem definition514AssociatedForwardOverlapEvent_pair_map
    (part : Option (Definition514SingleRoot M Hprev))
    (atom :
      (definition514ComponentPart M Hprev part).data.incidence.OverlapAtom) :
    Sym2.map (definition514ComponentIndexEmbedding M Hprev ambientLabels part
        (componentLabels part))
      (definition514AssociatedForwardOverlapEvent M Hprev layerWidth
        ambientLabels componentLabels trajectory ambientReduction part atom
        ).pair =
      (ambientReduction.reduction.events.overlapEmbedding
        ((definition514ActualComponentRestriction M Hprev part
          ).oAtomEquivSelectedSource atom).1).pair := by
  exact definition514PullbackComponentPair_map M Hprev ambientLabels part
    (componentLabels part) _ _

/-- Exact local O-atom embedding into projected overlap occurrences.  Its
injectivity reconstructs both ambient occurrence coordinates before using the
ambient embedding. -/
def definition514AssociatedForwardOverlapEmbedding
    (part : Option (Definition514SingleRoot M Hprev)) :
    (definition514ComponentPart M Hprev part).data.incidence.OverlapAtom ↪
      OverlapOccurrenceOn epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          (componentLabels part) trajectory)
        (associatedTransportTime
          (definition514ComponentPart M Hprev part).data layerWidth.1) where
  toFun := definition514AssociatedForwardOverlapEvent M Hprev layerWidth
    ambientLabels componentLabels trajectory ambientReduction part
  inj' := by
    intro first second hevents
    let restriction := definition514ActualComponentRestriction M Hprev part
    let sourceFirst := restriction.oAtomEquivSelectedSource first
    let sourceSecond := restriction.oAtomEquivSelectedSource second
    have htimeLocal := congrArg OverlapOccurrenceOn.time hevents
    have hpairLocal := congrArg OverlapOccurrenceOn.pair hevents
    have htime :
        (ambientReduction.reduction.events.overlapEmbedding sourceFirst.1).time =
          (ambientReduction.reduction.events.overlapEmbedding sourceSecond.1
            ).time := by
      calc
        (ambientReduction.reduction.events.overlapEmbedding sourceFirst.1).time =
            definition514AssociatedForwardEventTime M Hprev layerWidth
              ambientLabels trajectory ambientReduction part first.1 :=
          (definition514AssociatedForwardEventTime_overlap M Hprev layerWidth
            ambientLabels trajectory ambientReduction part first).symm
        _ = definition514AssociatedForwardEventTime M Hprev layerWidth
              ambientLabels trajectory ambientReduction part second.1 := by
          simpa only [definition514AssociatedForwardOverlapEvent_time] using
            htimeLocal
        _ =
            (ambientReduction.reduction.events.overlapEmbedding sourceSecond.1
              ).time :=
          definition514AssociatedForwardEventTime_overlap M Hprev layerWidth
            ambientLabels trajectory ambientReduction part second
    have hpair :
        (ambientReduction.reduction.events.overlapEmbedding sourceFirst.1).pair =
          (ambientReduction.reduction.events.overlapEmbedding sourceSecond.1
            ).pair := by
      calc
        (ambientReduction.reduction.events.overlapEmbedding sourceFirst.1).pair =
            Sym2.map (definition514ComponentIndexEmbedding M Hprev
              ambientLabels part (componentLabels part))
              (definition514AssociatedForwardOverlapEvent M Hprev layerWidth
                ambientLabels componentLabels trajectory ambientReduction part
                  first).pair :=
          (definition514AssociatedForwardOverlapEvent_pair_map M Hprev
            layerWidth ambientLabels componentLabels trajectory ambientReduction
              part first).symm
        _ = Sym2.map (definition514ComponentIndexEmbedding M Hprev
              ambientLabels part (componentLabels part))
              (definition514AssociatedForwardOverlapEvent M Hprev layerWidth
                ambientLabels componentLabels trajectory ambientReduction part
                  second).pair :=
          congrArg (Sym2.map (definition514ComponentIndexEmbedding M Hprev
            ambientLabels part (componentLabels part))) hpairLocal
        _ =
            (ambientReduction.reduction.events.overlapEmbedding sourceSecond.1
              ).pair :=
          definition514AssociatedForwardOverlapEvent_pair_map M Hprev
            layerWidth ambientLabels componentLabels trajectory ambientReduction
              part second
    apply restriction.oAtomEquivSelectedSource.injective
    apply Subtype.ext
    apply ambientReduction.reduction.events.overlapEmbedding.injective
    apply Subtype.ext
    exact Prod.ext htime hpair

/-! ## Complete projected atom--event correspondence -/

/-- Complete Definition-3.8(1)--(2) associated event correspondence restricted
to one exact Definition-5.14 component, with the exact shifted horizon. -/
def definition514AssociatedForwardAtomEventCorrespondence
    (part : Option (Definition514SingleRoot M Hprev)) :
    AssociatedAtomEventCorrespondence
      (definition514ComponentPart M Hprev part).data epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        (componentLabels part) trajectory) layerWidth.1 where
  eventTime := definition514AssociatedForwardEventTime M Hprev layerWidth
    ambientLabels trajectory ambientReduction part
  collisionEquiv := definition514AssociatedForwardCollisionEquiv M Hprev
    layerWidth ambientLabels componentLabels trajectory ambientReduction part
  overlapEmbedding := definition514AssociatedForwardOverlapEmbedding M Hprev
    layerWidth ambientLabels componentLabels trajectory ambientReduction part
  collision_time := definition514AssociatedForwardEventTime_collision M Hprev
    layerWidth ambientLabels componentLabels trajectory ambientReduction part
  overlap_time := by
    intro atom
    exact (definition514AssociatedForwardOverlapEvent_time M Hprev layerWidth
      ambientLabels componentLabels trajectory ambientReduction part atom).symm

end

end Boltzmann.HardSphere
