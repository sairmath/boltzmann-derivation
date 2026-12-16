module

public import Boltzmann.Molecule.Definition73RawAtomStateKernel

/-!
# Definition 7.3: exact support of one actual regular-contact step

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.5),
printed page 64, and the atom-by-atom construction used in Proposition 7.5.

The already constructed local regular-contact kernel is supported on the
literal strict incoming contact and its original C/O serial output. This
follows from its actual zero-or-Dirac fiber formulas, not from an aggregate
integral identity or an assumed support certificate. All real diameters and
all dimensions are retained; fibers with no strict incoming contact are
zero, so their almost-everywhere support conclusion is vacuous.

The actual all-edge atom-state update inherits this support on its genuine
final input, output, and atom-time readers. A schedule excludes a self-parent
bond, and the existing shared-edge noninterference theorem therefore proves
that this step leaves its own incoming pair unchanged. The outgoing pair
and own time are read back from their actual writes. The resulting literal
contact set is measurable, for later finite-composition support arguments.

No global Delta identification, chronological window, Markov normalization,
physical grazing-null assertion, overlap strictness for arbitrary actual
trajectories, or physical-indicator recursion is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The actual local kernel is almost everywhere at a strict incoming
contact with exactly the original kind's ordered serial output. Zero
fibers are handled by the actual no-contact formula, without positivity
or existence assumptions on the input. -/
theorem ae_definition73PhaseTimeRegularContactKernel_support {d : ℕ}
    (kind : AtomKind) (epsilon : ℝ) (incoming : PhasePoint d × PhasePoint d) :
    ∀ᵐ output ∂definition73PhaseTimeRegularContactKernel d kind (epsilon, incoming),
      output.2 ∈ definition73IncomingTimes
          (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) ∧
        ‖incoming.1.1 - incoming.2.1 + output.2 • (incoming.1.2 - incoming.2.2)‖ = epsilon ∧
          output.1 = definition73SerialOutput kind epsilon (output.2, incoming) := by
  by_cases hcontact : ∃ time ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2),
      ‖incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2)‖ = epsilon
  · obtain ⟨time, htime, hradius⟩ := hcontact
    rw [definition73PhaseTimeRegularContactKernel_eq_dirac kind incoming htime hradius,
      ae_dirac_eq]
    exact ⟨htime, hradius, rfl⟩
  · rw [definition73PhaseTimeRegularContactKernel_eq_zero kind epsilon incoming hcontact,
      ae_zero]
    exact Filter.eventually_bot

namespace RawIncidence.Definition73AtomBranchPresentation

variable {M : RawIncidence} {atom : M.Atom}

/-- The literal strict regular-contact equations read from one complete
all-edge state at this actual atom. This is a defined set, not an assumed
geometry or support package. -/
def definition73RegularContactStateSet {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  {state |
    let incoming := presentation.incomingPhasePair state.1
    state.2 atom ∈ definition73IncomingTimes
        (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) ∧
      ‖incoming.1.1 - incoming.2.1 + state.2 atom • (incoming.1.2 - incoming.2.2)‖ = epsilon ∧
        presentation.outgoingPhasePair state.1 =
          definition73SerialOutput (M.atomKind atom) epsilon (state.2 atom, incoming)}

/-- The actual final-state regular-contact conjunction is measurable:
literal input/time/output readers, strict inner-product inequality, radial
equality, and the actual continuous serial-output function are retained. -/
theorem measurableSet_definition73RegularContactStateSet {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ) :
    MeasurableSet (presentation.definition73RegularContactStateSet (d := d) epsilon) := by
  have hincoming : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d M ↦
        presentation.incomingPhasePair state.1) :=
    presentation.measurable_incomingPhasePair.comp measurable_fst
  have htime : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d M ↦ state.2 atom) :=
    (measurable_pi_apply atom).comp measurable_snd
  have hposition := hincoming.fst.fst.sub hincoming.snd.fst
  have hvelocity := hincoming.fst.snd.sub hincoming.snd.snd
  have hseparation := hposition.add (htime.smul hvelocity)
  have hcoefficient : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d M ↦
        ⟪(presentation.incomingPhasePair state.1).1.2 -
            (presentation.incomingPhasePair state.1).2.2,
          (presentation.incomingPhasePair state.1).1.1 -
            (presentation.incomingPhasePair state.1).2.1 + state.2 atom •
              ((presentation.incomingPhasePair state.1).1.2 -
                (presentation.incomingPhasePair state.1).2.2)⟫_ℝ) :=
    hvelocity.inner hseparation
  have houtgoing : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d M ↦
        presentation.outgoingPhasePair state.1) :=
    presentation.measurable_outgoingPhasePair.comp measurable_fst
  have hserial := (continuous_definition73SerialOutput (M.atomKind atom) epsilon).measurable.comp
    (htime.prodMk hincoming)
  exact (measurableSet_lt hcoefficient measurable_const).inter
    ((measurableSet_eq_fun hseparation.norm measurable_const).inter
      (measurableSet_eq_fun houtgoing hserial))

end RawIncidence.Definition73AtomBranchPresentation

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence}

/-- An actual raw atom-state step preserves its own incoming pair and
almost everywhere satisfies its literal final-state strict contact and
serial-output equations. Self-noninterference comes from the supplied
schedule's strict parent order, not from an extra support assumption. -/
theorem ae_definition73RawAtomStateKernel_self_support {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (atom : M.Atom) (initial : Definition73AllEdgeRealAssociatedVariables d M) :
    ∀ᵐ final ∂(presentations atom).definition73RawAtomStateKernel epsilon initial,
      (presentations atom).incomingPhasePair final.1 =
          (presentations atom).incomingPhasePair initial.1 ∧
        final ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
  have hnotParent : ¬ M.Parent atom atom := by
    intro hparent
    exact (lt_irrefl (schedule.indexOf atom)) (schedule.indexOf_lt_of_parent hparent)
  have hupdate : Measurable (fun output : Definition73LocalPhaseTimeOutput d ↦
      (presentations atom).updateAllEdgePhaseTimeState initial output) :=
    (presentations atom).measurable_updateAllEdgePhaseTimeState.comp
      (measurable_const.prodMk measurable_id)
  have hsupport : MeasurableSet
      {final : Definition73AllEdgeRealAssociatedVariables d M |
        (presentations atom).incomingPhasePair final.1 =
            (presentations atom).incomingPhasePair initial.1 ∧
          final ∈ (presentations atom).definition73RegularContactStateSet epsilon} :=
    (measurableSet_eq_fun
      ((presentations atom).measurable_incomingPhasePair.comp measurable_fst)
      measurable_const).inter
        ((presentations atom).measurableSet_definition73RegularContactStateSet epsilon)
  rw [(presentations atom).definition73RawAtomStateKernel_apply]
  apply (ae_map_iff hupdate.aemeasurable hsupport).mpr
  have hlocal := ae_definition73PhaseTimeRegularContactKernel_support
    (M.atomKind atom) epsilon ((presentations atom).incomingPhasePair initial.1)
  rw [← (presentations atom).definition73RawAtomPhaseTimeKernel_apply epsilon initial] at hlocal
  filter_upwards [hlocal] with output houtput
  have hincoming := RawIncidence.definition73IncomingPhasePair_updateState_of_not_parent
    hpath presentations (writer := atom) (reader := atom) hnotParent initial output
  refine ⟨hincoming, ?_⟩
  simpa only [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet,
    Set.mem_ofPred_eq, hincoming,
    (presentations atom).updateAllEdgePhaseTimeState_time_self,
    (presentations atom).updateAllEdgePhaseTimeState_outgoingPhasePair hpath] using houtput

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
