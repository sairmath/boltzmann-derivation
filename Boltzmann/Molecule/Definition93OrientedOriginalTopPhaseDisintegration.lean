module

public import Boltzmann.Molecule.Definition93OrientedOriginalTopComplement

/-!
# The original retained G top is its native phase volume

Locked arXiv:2408.07818v3, Definition 7.3
and Proposition 9.3(1), printed pages 64--65 and 78--79.

The original ALL-fixed boundary contains F.bottom0 and G.topother. Its
fixed-TOP subcarrier contains precisely the latter, as already proved from
literal incidence. Native volume on this subcarrier is therefore exactly
one PhasePoint volume, with no scalar or normalized probability measure.

The existing actual retained-top disintegration retains an arbitrary joint
test of this parameter and the complete original state. The bottom fixed
phase is still integrated here; this does not assert a mixed-fixed fiber
identity, unrestricted Delta, or an ambient-AE restriction to the source.
No atom count, bond, no-empty, source identity or alignment premise is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedOriginalTopPhaseDisintegration

open Classical MeasureTheory ProbabilityTheory
open OrientedOriginalTopComplement RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

/-- The actual original source disintegrates over the literal retained G
top phase with native volume, preserving the SAME arbitrary joint test. -/
theorem lintegral_joint_retained_top_phase_test
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (other : Fin 2)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot other)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : PhasePoint d × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q (state.1 ((presentations G).topEdgeAtSlot other), state)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ phase : PhasePoint d, ∫⁻ state, Q (phase, state)
        ∂retainedFixedTopKernel schedule wellFormed.linePathWellFormed presentations epsilon
          (fun _ : FixedTopEdge data.incidence => phase) ∂volume := by
  have topFixed := (fixed_top_iff data wellFormed F G presentations other fixed_shape
    ((presentations G).topEdgeAtSlot other)).mpr rfl
  let retained : FixedTopEdge data.incidence :=
    ⟨⟨(presentations G).topEdgeAtSlot other, topFixed.1⟩, topFixed.2⟩
  letI : Unique (FixedTopEdge data.incidence) :=
    { default := retained
      uniq := fun edge => by
        apply Subtype.ext
        apply Subtype.ext
        exact fixedTopEdge_val_eq data wellFormed F G presentations other fixed_shape edge }
  have liftedMeasurable : Measurable
      (fun input : FixedTopPhase d data.incidence ×
          Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        Q (input.1 retained, input.2)) :=
    hQ.comp (((measurable_pi_apply retained).comp measurable_fst).prodMk measurable_snd)
  have source := lintegral_joint_retainedFixedTop_test schedule wellFormed.linePathWellFormed
    presentations hd he liftedMeasurable
  have uniqueVolume : MeasurePreserving
      (MeasurableEquiv.funUnique (FixedTopEdge data.incidence) (PhasePoint d))
      (volume : Measure (FixedTopPhase d data.incidence))
      (volume : Measure (PhasePoint d)) :=
    volume_preserving_piUnique (fun _ : FixedTopEdge data.incidence => PhasePoint d)
  change (∫⁻ state, Q (state.1 ((presentations G).topEdgeAtSlot other), state)
    ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) = _ at source
  refine source.trans ?_
  exact MeasurePreserving.lintegral_map_equiv
    (fun fixed : FixedTopPhase d data.incidence => ∫⁻ state, Q (fixed retained, state)
      ∂retainedFixedTopKernel schedule wellFormed.linePathWellFormed presentations epsilon fixed)
    (MeasurableEquiv.funUnique (FixedTopEdge data.incidence) (PhasePoint d)).symm
    (uniqueVolume.symm
      (MeasurableEquiv.funUnique (FixedTopEdge data.incidence) (PhasePoint d)))

end

end Boltzmann.Molecule.OrientedOriginalTopPhaseDisintegration
