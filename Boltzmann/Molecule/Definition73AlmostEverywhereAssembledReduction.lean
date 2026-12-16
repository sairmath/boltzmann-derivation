module

public import Boltzmann.Molecule.Definition73ScheduledWholeDomainTieNullity
public import Boltzmann.Molecule.Definition73ScheduledJointSupport
public import Boltzmann.Molecule.Definition73AssembledGeneralAssociatedReduction

/-!
# Almost-everywhere actual associated reduction of whole-domain regular data

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 7.3,
Remark 7.4 and Proposition 7.5, printed pages 27--28 and 64--67.
Restrict the ACTUAL unwindowed regular joint measure on the original
all-edge/real-time carrier to the literal whole real domain D.

Its genuine contact-support theorem supplies every original C/O regular
equation almost everywhere. The proved whole-domain time-tie nullity
supplies actual original time injectivity almost everywhere. Membership
in D is supplied by restriction to the measurable original domain.
These derived facts instantiate the existing complete thirteen-field
AssociatedTopologicalReduction for the explicit inverse-clock assembly.

No regularity, injectivity, phase alignment or almost-everywhere premise
is assumed, and no measurable choice of a reduction is made. This is a
pointwise Nonempty certificate almost everywhere; it does not assert
positive mass or nonemptiness of the restricted measure's support.
All original carriers and end statuses remain. This is not identification
with prescribed governing dynamics, a physical-indicator equality or
the complete source Proposition 7.5. No full-molecule hypothesis is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Classical MeasureTheory ProbabilityTheory Set Boltzmann.HardSphere
open scoped ENNReal NNReal

noncomputable section

variable {data : MoleculeData} {d : ℕ}

/-- Almost every original all-edge state in the actual whole-domain
regular joint measure has the complete existing associated reduction of
its explicit inverse-clock assembled trajectory. All three state
conditions needed by the constructor are proved, not supplied. -/
theorem ae_definition73ScheduledRegularJointMeasure_assembledGeneralAssociatedReduction
    (hWF : data.WellFormed) (hd : 2 ≤ d) (hlowest : 1 ≤ data.layers.bounds.ellLo)
    (schedule : data.incidence.Definition73AtomLinearization)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᵐ state ∂(schedule.definition73ScheduledRegularJointMeasure
        (d := d) presentations epsilon).restrict
          {state | state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau},
      let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
        (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
      Nonempty (AssociatedTopologicalReduction data epsilon
        (hWF.linePathWellFormed.definition73AssembledTrajectory
          labels shifted.1 shifted.2) tau.1) := by
  let joint := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let domain : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
    {state | state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}
  have domainMeasurable : MeasurableSet domain :=
    (measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage measurable_snd
  have dimensionPositive : 0 < d := by omega
  have injectiveAE : ∀ᵐ state ∂joint.restrict domain, Function.Injective state.2 := by
    rw [ae_restrict_iff' domainMeasurable, ae_iff]
    simpa only [domain, Set.mem_ofPred_eq, Classical.not_imp] using
      schedule.definition73ScheduledRegularJointMeasure_wholeDomain_tie_null
        hWF.linePathWellFormed presentations dimensionPositive hepsilon data.layers tau
  have regularAE : ∀ᵐ state ∂joint.restrict domain,
      ∀ atom : data.incidence.Atom,
        state ∈ (presentations atom).definition73RegularContactStateSet epsilon :=
    ae_restrict_of_ae (schedule.ae_definition73ScheduledRegularJointMeasure_contact
      hWF.linePathWellFormed presentations epsilon)
  have domainAE : ∀ᵐ state ∂joint.restrict domain, state ∈ domain :=
    ae_restrict_mem domainMeasurable
  filter_upwards [regularAE, injectiveAE, domainAE]
    with state regular injective inDomain
  exact ⟨hWF.definition73AssembledGeneralAssociatedReduction hd hlowest labels presentations
    tau hepsilon state regular inDomain injective⟩

end

end Boltzmann.Molecule.MoleculeData.WellFormed
