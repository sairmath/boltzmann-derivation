module

public import Boltzmann.Molecule.Definition93IncomingOMixedJointBoundary

/-!
# Native original mixed fixed-boundary disintegration of the incoming O source



Locked arXiv:2408.07818v3, Definition7.3(4), printed64--65, and complete
Proposition9.3(1), printed78--79. Regroup the three original top phases
as the original mixed fixed pair and one free phase, using scalar-one
native volume charts. The equality of the O top and bottom coordinate
has already been proved on the actual joint source, not on an arbitrary
ambient fiber. The outer variable remains the ORIGINAL ALL-fixed tuple
F.top0/G.bottom1. Neither fixed flag is changed.

The inner source is the existing full backward raw-state kernel, with
the same signed clocks and full test. Joint measurability is derived
from its actual s-finite kernel. No supplied source law, integrability,
profile measurability, or finite target mass is required. This is an
integrated joint-test identity; it does not assert equality with an
independently defined physical conditional measure at every fixed tuple.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IncomingOMixedNativeFixedDisintegration

open Classical MeasureTheory ProbabilityTheory
open IncomingOMixedTopChart IncomingOMixedFixedPairVolume IncomingOMixedJointBoundary
open RegularJointBackwardAssembly
open scoped ENNReal ProbabilityTheory

noncomputable section

private def regroup {A : Type*} [MeasurableSpace A] :
    (A × (A × A)) ≃ᵐ ((A × A) × A) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl A) MeasurableEquiv.prodComm).trans
    MeasurableEquiv.prodAssoc.symm

private theorem measurePreserving_regroup {A : Type*} [MeasurableSpace A]
    (mu : Measure A) [SigmaFinite mu] :
    MeasurePreserving (regroup : (A × (A × A)) ≃ᵐ ((A × A) × A))
      (mu.prod (mu.prod mu)) ((mu.prod mu).prod mu) := by
  have swap : MeasurePreserving (MeasurableEquiv.prodComm : A × A ≃ᵐ A × A)
      (mu.prod mu) (mu.prod mu) := Measure.measurePreserving_swap
  have associate : MeasurePreserving
      ((MeasurableEquiv.prodAssoc : (A × A) × A ≃ᵐ A × (A × A)).symm)
      (mu.prod (mu.prod mu)) ((mu.prod mu).prod mu) :=
    (measurePreserving_prodAssoc mu mu mu).symm MeasurableEquiv.prodAssoc
  exact associate.comp ((MeasurePreserving.id mu).prod swap)

/-- The actual original mixed ALL-fixed joint source is an integral over
native ALL-fixed volume, one free top phase, and the same backward raw kernel. -/
theorem lintegral_joint_allFixed_test_eq_native_fixed_backward
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind G = .O) (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon)
    {T : Definition73FixedPhaseConfiguration d data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hT : Measurable T) :
    let topChart := originalTopTripleChart data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d
    let fixedChart := fixedPairChart data wellFormed F G presentations fixed_shape d
    (∫⁻ state, T (definition73RestrictFixedPhase d data.incidence state.1, state)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
        ∫⁻ free : PhasePoint d,
          ∫⁻ state, T (fixed, state)
            ∂backwardRegularStateKernel schedule wellFormed.linePathWellFormed
              presentations epsilon
              (topChart.symm ((fixedChart fixed).1, (free, (fixedChart fixed).2)))
          ∂(volume : Measure (PhasePoint d))
        ∂(volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) := by
  let topChart := originalTopTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d
  let fixedChart := fixedPairChart data wellFormed F G presentations fixed_shape d
  let State := Definition73AllEdgeRealAssociatedVariables d data.incidence
  let backward := backwardRegularStateKernel (d := d) schedule
    wellFormed.linePathWellFormed presentations epsilon
  letI : IsSFiniteKernel backward := isSFiniteKernel_backwardRegularStateKernel
    schedule wellFormed.linePathWellFormed presentations epsilon
  let kernel := backward.comap topChart.symm topChart.symm.measurable
  letI : IsSFiniteKernel kernel := by dsimp only [kernel]; infer_instance
  let boundary := fun phases : PhasePoint d × (PhasePoint d × PhasePoint d) =>
    fixedChart.symm (phases.1, phases.2.2)
  have hboundary : Measurable boundary :=
    fixedChart.symm.measurable.comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  let profile : PhasePoint d × (PhasePoint d × PhasePoint d) → ℝ≥0∞ := fun phases =>
    ∫⁻ state, T (boundary phases, state) ∂kernel phases
  have htest : Measurable (fun pair :
      (PhasePoint d × (PhasePoint d × PhasePoint d)) × State =>
      T (boundary pair.1, pair.2)) :=
    hT.comp ((hboundary.comp measurable_fst).prodMk measurable_snd)
  have hprofile : Measurable profile :=
    htest.lintegral_kernel_prod_right' (κ := kernel)
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have source := lintegral_joint_allFixed_test_eq_three_top_backward
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    secondBond fixed_shape noEmpty schedule hO hd he hT
  calc
    _ = ∫⁻ phases, profile phases
        ∂(volume : Measure (PhasePoint d)).prod
          ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := source
    _ = ∫⁻ pair : (PhasePoint d × PhasePoint d) × PhasePoint d,
        profile (regroup.symm pair)
        ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))).prod
          (volume : Measure (PhasePoint d)) :=
      MeasurePreserving.lintegral_map_equiv profile regroup.symm
        ((measurePreserving_regroup (volume : Measure (PhasePoint d))).symm regroup)
    _ = ∫⁻ boundary : PhasePoint d × PhasePoint d,
        ∫⁻ free : PhasePoint d, profile (boundary.1, (free, boundary.2))
          ∂(volume : Measure (PhasePoint d))
        ∂(volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)) :=
      lintegral_prod _ (hprofile.comp regroup.symm.measurable).aemeasurable
    _ = ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
        ∫⁻ free : PhasePoint d,
          profile ((fixedChart fixed).1, (free, (fixedChart fixed).2))
          ∂(volume : Measure (PhasePoint d))
        ∂(volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) :=
      MeasurePreserving.lintegral_map_equiv
        (fun boundary : PhasePoint d × PhasePoint d =>
          ∫⁻ free : PhasePoint d, profile (boundary.1, (free, boundary.2))
            ∂(volume : Measure (PhasePoint d))) fixedChart
        (measurePreserving_fixedPairChart data wellFormed F G presentations fixed_shape d)
    _ = _ := by
      apply lintegral_congr
      intro fixed
      apply lintegral_congr
      intro free
      apply lintegral_congr
      intro state
      change T (fixedChart.symm (fixedChart fixed), state) = T (fixed, state)
      rw [fixedChart.symm_apply_apply]

end

end Boltzmann.Molecule.IncomingOMixedNativeFixedDisintegration
