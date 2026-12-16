module

public import Boltzmann.Molecule.AssociatedReductionUniformFrontierThirdLineNullity
public import Boltzmann.HardSphere.ExtendedReductionEventThirdLineExclusion

/-!
# A uniform physical exclusion of third contacts at actual E-events

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 4.1,
Remark 4.2 and Appendix A, printed pages 27--28, 35 and 186--188.
For fixed original molecule data, positive diameter and layer width,
ONE ordinary physical initial full-volume set excludes third-particle
contacts with either colliding participant at EVERY represented E-event,
simultaneously for ALL actual normalized reductions and presentations.

The weak chronological schedule is constructed from the actual event
times and original parent order; it is not an extra hypothesis. Genuine
finite-word nullity, the reduction's OWN label/clock chart, the exact
strict-past frontier reader and actual contact-selector equality supply
the result. The exceptional set is chosen before the certificate and all
its real event times, without an uncountable union over those times.

This excludes the specific shared-particle degeneracy in the known
finite-count-only separation counterexample, for actual represented
histories almost everywhere. It neither assumes nor proves that an
arbitrary selected E-history admits such a reduction. Fixed data and tau
precede the AE assertion. Full selected-flow separation, outgoing
endpoint regularity, existence and uniqueness remain separate tasks.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped NNReal

noncomputable section

/-- ONE physical initial full-volume set excludes third contacts at ALL
events of ALL actual normalized E-reductions of the fixed original data.
Chronology, actual labels and the physical event reader are derived. -/
theorem ae_extendedReduction_allEvents_noThirdContact
    (data : MoleculeData) {d : ℕ} (hd : 0 < d) {epsilon : ℝ}
    (he : 0 < epsilon) (tau : ℝ≥0) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (certificate : HardSphere.ExtendedDynamicsCertificate epsilon initial)
        (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (atom : data.incidence.Atom) (third : data.incidence.Line) (chooseFirst : Bool),
        let presentation := presentations atom
        let first := data.incidence.lineOfEdge
          (data.incidence.portEdge presentation.bottomFirst)
        let second := data.incidence.lineOfEdge
          (data.incidence.portEdge presentation.bottomSecond)
        first ≠ third → second ≠ third →
          dist (certificate.trajectory (r.events.eventTime atom)
            (r.lineParticleEquiv third)).1
            (certificate.trajectory (r.events.eventTime atom)
              (r.lineParticleEquiv (if chooseFirst then first else second))).1 ≠ epsilon := by
  filter_upwards [ae_associatedReduction_allFrontiers_noThirdLineContact
    data hd he tau] with initial regular
  intro certificate r presentations atom third chooseFirst
  let times : Definition73RealAtomTimes data.incidence :=
    fun event => (r.events.eventTime event : ℝ)
  have order : ∀ parent child, data.incidence.Parent parent child →
      times child < times parent := by
    intro parent child relation
    exact NNReal.coe_lt_coe.mpr (r.parent_time_order relation)
  obtain ⟨schedule, monotone, _count, _bounded, _cut⟩ :=
    RawIncidence.exists_definition73ChronologicalStrictPastPrefix times order 0
  obtain ⟨index, rfl⟩ := schedule.atomAt.surjective atom
  let presentation := presentations (schedule.atomAt index)
  let first := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst)
  let second := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond)
  dsimp only
  intro firstThird secondThird
  have different : first ≠ second := by
    let pair : data.incidence.BottomPortPair (schedule.atomAt index) :=
      ⟨presentation.bottomFirst, presentation.bottomSecond,
        presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
    exact pair.lineOfPortEdge_ne r.moleculeWellFormed.linePathWellFormed
  have outside := regular certificate.trajectory r certificate.initial
    schedule presentations index.val (Nat.le_of_lt index.isLt)
    first second third chooseFirst different firstThird secondThird
  have physical := certificate.associatedReduction_noThirdContact_at_event_of_frontier
    r schedule presentations monotone index third chooseFirst outside
  exact physical

end

end Boltzmann.Molecule
