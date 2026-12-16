module

public import Boltzmann.Molecule.Definition93OrientedActualContactSupportWitness
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Actual anchored contact at the original layer-domain clocks

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the original time/contact support used after (9.26).

The SAME original Q is assumed supported in its original literal real
time domain, with the bundled original layers and the unchanged positive
layer width. A nonzero actual anchored G integral then supplies an entire
original time tuple in that domain. Its F time is the actual free clock,
and its G time realizes contact between the actual F.bottom1 phase and
the supplied original G.top1 phase.

For C, the existing strict witness reverses both input velocities and
uses contact time s; the recovered G clock is -s. The exact scalar-vector
identity converts that radius equation to the original velocities at -s.
O keeps the time and velocities unchanged. No rounding, clock-alignment,
second-contact, source identity, AE or measurable-choice premise is added.
The conclusion is a necessary contact witness for this restricted regular
source, not a weak/grazing indicator identity or physical Delta closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedActualOriginalTimeContact

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration CollisionJointReversal
open OrientedActualContactSupportWitness GeneralCutRawStateRecovery
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal

noncomputable section

variable {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
  (F G : data.incidence.Atom) (different : F ≠ G)
  (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (bond : data.incidence.Edge)
  (bondForm : data.incidence.edgeForm bond = .bond)
  (uniqueBond : ∀ edge : data.incidence.Edge,
    data.incidence.edgeForm edge = .bond → edge = bond)
  (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
  (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
  (fixed_shape : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges ↔
      edge = (presentations F).bottomEdgeAtSlot 0 ∨
      edge = (presentations G).topEdgeAtSlot 1)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
  (schedule : data.incidence.Definition73AtomLinearization) (epsilon : ℝ)
  (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
  (freeState : Definition73AllEdgeRealAssociatedVariables d
    (generalCutOutputData data wellFormed {F} true).incidence)
  (tau : PositiveLayerWidth)

local notation "Free" => MoleculeData.incidence
  (generalCutOutputData data wellFormed (Singleton.singleton F) true)
local notation "Fixed" => MoleculeData.incidence
  (generalCutOutputData data wellFormed (Singleton.singleton F) false)
local notation "wholePresentations" => generalCutOriginalBranchPresentationFamily
  wellFormed.linePathWellFormed wellFormed.parentAcyclic (Singleton.singleton F) presentations
local notation "freePresentations" => generalCutOutputBranchPresentationFamily
  data wellFormed (Singleton.singleton F) true (wholePresentations)
local notation "fixedPresentations" => generalCutOutputBranchPresentationFamily
  data wellFormed (Singleton.singleton F) false (wholePresentations)
local notation "freeAtom" =>
  Equiv.symm (generalCutOutputAtomEquiv data wellFormed (Singleton.singleton F) true)
    (Subtype.mk F (by simp))
local notation "fixedSchedule" => generalCutOutputSchedule data wellFormed (Singleton.singleton F) false
  (originalRankWholeCutSchedule data wellFormed (Singleton.singleton F) schedule)
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wellFormed (Singleton.singleton F) false)
local notation "parameters" => generalCutOutputFixedParameters data wellFormed (Singleton.singleton F) d false
  (generalCutFixedPhaseFromFree data wellFormed (Singleton.singleton F) d originalFixed
    (definition73RestrictStarPhase d (Free) (Prod.fst freeState)))
local notation "fixedTop" =>
  (fun edge : FixedTopEdge (Fixed) =>
    (parameters) (Subtype.mk (Subtype.val (Subtype.val edge)) (Subtype.property edge)))
local notation "originalRetained" =>
  (Subtype.mk (RawIncidence.Definition73AtomBranchPresentation.topEdgeAtSlot
      (presentations G) 1) (Iff.mpr (fixed_shape _) (Or.inr rfl)) :
    Definition73FixedEdge data.incidence)
local notation "sharedPair" =>
  ((Prod.fst freeState) (RawIncidence.Definition73AtomBranchPresentation.bottomEdgeAtSlot
      ((freePresentations) (freeAtom)) 1), originalFixed (originalRetained))
local notation "source" => retainedFixedTopKernel (fixedSchedule) (fixedPath)
  (fixedPresentations) epsilon (fixedTop)

include different exhaustive bondForm uniqueBond firstBond secondBond noEmpty

/-- Original Q time-domain support supplies the actual second-contact
time in that SAME original domain; no clock map or contact witness is an
input. Both C and O use their proved original signed G clock. -/
theorem exists_original_time_contact_of_actual_fixed_integral_ne_zero
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q)
    (support : ∀ originalState, Q originalState ≠ 0 →
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (nonzero : (∫⁻ state,
      Q (recoverOriginalCutPair data wellFormed {F} d (freeState, state)) ∂source) ≠ 0) :
    ∃ times : Definition73RealAtomTimes data.incidence,
      times ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      times F = freeState.2 (freeAtom) ∧
      ‖(sharedPair).1.1 - (sharedPair).2.1 +
        times G • ((sharedPair).1.2 - (sharedPair).2.2)‖ = epsilon := by
  obtain ⟨time, _strict, radius, originalNonzero, firstTime, secondTime⟩ :=
    exists_original_contact_witness_of_actual_fixed_integral_ne_zero
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule epsilon originalFixed freeState hQ nonzero
  refine ⟨_, support _ originalNonzero, firstTime, ?_⟩
  rw [secondTime]
  cases kind_eq : data.incidence.atomKind G with
  | C =>
    have radiusC :
        ‖(sharedPair).1.1 - (sharedPair).2.1 +
          time • (-(sharedPair).1.2 - -(sharedPair).2.2)‖ = epsilon := by
      simpa only [kind_eq, reversePair] using radius
    have reversed : time • (-(sharedPair).1.2 - -(sharedPair).2.2) =
        (-time) • ((sharedPair).1.2 - (sharedPair).2.2) := by
      module
    simpa only [kind_eq, reversed] using radiusC
  | O =>
    simpa only [kind_eq] using radius

end

end Boltzmann.Molecule.OrientedActualOriginalTimeContact
