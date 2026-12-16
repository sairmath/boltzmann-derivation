module

public import Boltzmann.HardSphere.BareExtendedFiniteHistoryCollisionWord
public import Boltzmann.Molecule.AssociatedReductionUniformFrontierThirdLineNullity

/-!
# Generic third-contact exclusion for bare finite E histories

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 4.1 and the
complete Proposition 4.5 proof in Appendix A, printed pages 27, 35
and 186--188. The existing initial full-volume set controls every
source-admissible finite actual word. The bare actual-history constructor
represents the incoming configuration at any actual collision without an
associated molecule reduction.

The actual selected contact time is identified with that collision time
by its literal physical inverse-clock chart and the real collision law.
Thus a third particle cannot be at radius epsilon from either active
particle at that same time. ONE initial AE set precedes ALL supplied
E-certificates, collision times, finite-horizon witnesses and label choices.

The sole finiteness input is the actual collision set through the queried
event; no all-time null union, independent history distribution, global
separation, new Alexander input or molecule-reduction existence is assumed.
This is a finite-history event exclusion, not global trajectory existence,
an all-pair separation theorem or a selected-flow integral law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open HardSphere Classical MeasureTheory Set
open scoped NNReal

noncomputable section

/-- Initial word-nullity reaches EVERY actual finite E-event, independently
of molecule-reduction existence. Both active participants are covered. -/
theorem ae_bareExtended_allFiniteEvents_noThirdContact
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ (certificate : ExtendedDynamicsCertificate epsilon initial)
        (time : ℝ≥0) (_regular : RegularTrajectoryOn epsilon certificate.trajectory time)
        (labels : NormalizedLineLabeling M)
        (first second third : M.Line) (normal : Velocity d) (chooseFirst : Bool),
        CollisionAtPair epsilon certificate.trajectory time
          (labels first) (labels second) normal →
        first ≠ third → second ≠ third →
        dist (certificate.trajectory time (labels third)).1
          (certificate.trajectory time (labels (if chooseFirst then first else second))).1 ≠
            epsilon := by
  filter_upwards [ae_definition73PhysicalLineClock_allLabels_words_noThirdLineContact
    (M := M) hd he 0] with initial generic
  intro certificate time regular labels first second third normal chooseFirst collision
    firstThird secondThird contact
  have different : first ≠ second :=
    fun equal => collision.discontinuities.distinct (congrArg labels equal)
  obtain ⟨word, _length, gate, output⟩ :=
    certificate.physicalQuery_collisionWord_of_regularTrajectoryOn labels time regular
  have initialChart : definition73PhysicalLineClockMeasurableEquiv labels 0 initial =
      (fun line => initial (labels line)) := by
    funext line
    change Kinetic.freeTransport (-0) (initial (labels line)) = _
    rw [neg_zero, Kinetic.freeTransport_zero]
  have source : definition73PhysicalLineClockMeasurableEquiv labels 0 initial ∈
      (definition73ActualCollisionWordBranch he word).source := by
    rw [initialChart]
    exact definition73ActualCollisionWordOpenGapGate_subset_source
      he word 0 (time : ℝ) gate
  have outside := generic labels word source first second third chooseFirst
    different firstThird secondThird
  rw [initialChart, output] at outside
  let phases := definition73PhysicalLineClockMeasurableEquiv
    labels (time : ℝ) (certificate.trajectory time)
  have reader (line : M.Line) : certificate.trajectory time (labels line) =
      Kinetic.freeTransport (time : ℝ) (phases line) := by
    change certificate.trajectory time (labels line) =
      Kinetic.freeTransport (time : ℝ)
        (Kinetic.freeTransport (-(time : ℝ)) (certificate.trajectory time (labels line)))
    rw [← Kinetic.freeTransport_add, add_neg_cancel, Kinetic.freeTransport_zero]
  obtain ⟨_domain, selected, _outgoing⟩ :=
    actualCollision_selectedTime_and_twoLineUpdate_rightGerm he certificate.admissible
      labels phases collision reader
  have activeReader : certificate.trajectory time
      (labels (if chooseFirst then first else second)) =
        Kinetic.freeTransport (time : ℝ) (if chooseFirst then phases first else phases second) := by
    cases chooseFirst
    · exact reader second
    · exact reader first
  apply outside
  change dist
      (Kinetic.freeTransport (definition73ActualCollisionContactTime epsilon
        (phases first, phases second)) (phases third)).1
      (Kinetic.freeTransport (definition73ActualCollisionContactTime epsilon
        (phases first, phases second)) (if chooseFirst then phases first else phases second)).1 =
        epsilon
  rw [selected]
  rw [reader third, activeReader] at contact
  exact contact

end

end Boltzmann.Molecule
