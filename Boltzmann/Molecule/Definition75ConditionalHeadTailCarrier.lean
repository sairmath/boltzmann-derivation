module

public import Boltzmann.Molecule.Definition75ConditionalKernelCarrier
public import Boltzmann.Molecule.Definition75HeadBoundaryInvariance

/-!
# Proposition 7.5: the complete conditional head/tail output carrier

Locked source: arXiv:2408.07818v3, Proposition 7.5 proof part 3,
printed pages 65--67, especially the integration variables in (7.13)--(7.14).

The existing exact nonbottom phase/real-time chart uses a `Fin 2` function
for the two upper phases. Converting its zero/one coordinates to an ordered
pair gives a measurable equivalence to the head-boundary and target
conditional carrier used by the raw-kernel recursion. Evaluating it on an
actual source state is exactly the joint head and retained-target reader;
the inverse reconstructs all source conditional coordinates.

All bottom ends, including empty ends, remain parameters rather than lost
integration variables. Adding back their literal supplied values through
the existing bottom glue recovers the complete source state. These are
exact carrier identities for either original C/O kind, not a singular
measure/ordinary-volume identification, time restriction, or global Delta
or physical-indicator conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

namespace Definition75SmallestAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestAtomRemovalInput source)

/-- The exact source conditional tuple is measurably equivalent to the
ordered head boundary and the complete actual target conditional tuple. -/
def conditionalHeadTailMeasurableEquiv (d : ℕ) :
    Definition75IntegrationPhaseTimeConfiguration d source.incidence ≃ᵐ
      (ℝ × (PhasePoint d × PhasePoint d)) ×
        Definition75IntegrationPhaseTimeConfiguration d input.deletionTarget.incidence :=
  (input.phaseTimesHeadTailMeasurableEquiv d).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.finTwoArrow :
          (Fin 2 → PhasePoint d) ≃ᵐ PhasePoint d × PhasePoint d))
      (MeasurableEquiv.refl
        (Definition75IntegrationPhaseTimeConfiguration d input.deletionTarget.incidence)))

/-- Only the literal zero/one upper coordinates change representation;
the real head time and the entire target conditional tuple are unchanged. -/
theorem conditionalHeadTailMeasurableEquiv_apply (d : ℕ)
    (phaseTimes : Definition75IntegrationPhaseTimeConfiguration d source.incidence) :
    input.conditionalHeadTailMeasurableEquiv d phaseTimes =
      (((input.phaseTimesHeadTailMeasurableEquiv d phaseTimes).1.1,
        ((input.phaseTimesHeadTailMeasurableEquiv d phaseTimes).1.2 0,
          (input.phaseTimesHeadTailMeasurableEquiv d phaseTimes).1.2 1)),
        (input.phaseTimesHeadTailMeasurableEquiv d phaseTimes).2) :=
  rfl

/-- The full conditional chart, evaluated on a literal source state, is
exactly the head/retained reader used by the singular-kernel recursion. -/
theorem conditionalHeadTailMeasurableEquiv_apply_restrict {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    input.conditionalHeadTailMeasurableEquiv d
        (definition75RestrictIntegrationPhaseTime state) =
      (input.headBoundary state,
        definition75RestrictIntegrationPhaseTime
          (input.retainedAssociatedVariablesTransport state)) := by
  rw [input.conditionalHeadTailMeasurableEquiv_apply]
  apply Prod.ext
  · apply Prod.ext
    · exact input.phaseTimesHeadTailMeasurableEquiv_headTime d
        (definition75RestrictIntegrationPhaseTime state)
    · apply Prod.ext
      · simpa only [input.upperIntegrationEdgeAtSlot_zero,
          definition75RestrictIntegrationPhaseTime, headBoundary] using
          input.phaseTimesHeadTailMeasurableEquiv_upperPhase d
            (definition75RestrictIntegrationPhaseTime state) (0 : Fin 2)
      · simpa only [input.upperIntegrationEdgeAtSlot_one,
          definition75RestrictIntegrationPhaseTime, headBoundary] using
          input.phaseTimesHeadTailMeasurableEquiv_upperPhase d
            (definition75RestrictIntegrationPhaseTime state) (1 : Fin 2)
  · apply Prod.ext
    · funext edge
      change (input.nonBottomPhaseMeasurableEquiv d
          (fun edge ↦ state.1 edge.1)).2 edge =
        input.deletion.upperRepresentativePhaseTransport state.1 edge.1
      exact input.nonBottomPhaseMeasurableEquiv_snd_eq_upperRepresentativePhaseTransport
        d state.1 edge
    · rfl

/-- The joint reader loses no source conditional coordinate: its explicit
inverse returns the literal nonbottom phases and every original atom time. -/
theorem conditionalHeadTailMeasurableEquiv_symm_jointReaders {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    (input.conditionalHeadTailMeasurableEquiv d).symm
        (input.headBoundary state,
          definition75RestrictIntegrationPhaseTime
            (input.retainedAssociatedVariablesTransport state)) =
      definition75RestrictIntegrationPhaseTime state := by
  simpa only [input.conditionalHeadTailMeasurableEquiv_apply_restrict] using
    (input.conditionalHeadTailMeasurableEquiv d).symm_apply_apply
      (definition75RestrictIntegrationPhaseTime state)

/-- The same inverse plus all literal original bottom phases reconstructs
the complete source state, including original empty-end phases. -/
theorem glueBottom_conditionalHeadTailMeasurableEquiv_symm_jointReaders {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    definition75GlueBottomIntegration (definition73BottomEndPhaseRestriction state.1)
        ((input.conditionalHeadTailMeasurableEquiv d).symm
          (input.headBoundary state,
            definition75RestrictIntegrationPhaseTime
              (input.retainedAssociatedVariablesTransport state))) = state := by
  rw [input.conditionalHeadTailMeasurableEquiv_symm_jointReaders]
  exact definition75GlueBottomIntegration_restrict _ state rfl

end Definition75SmallestAtomRemovalInput

end

end Boltzmann.Molecule
