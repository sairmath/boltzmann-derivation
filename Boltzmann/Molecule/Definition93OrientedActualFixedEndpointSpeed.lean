module

public import Boltzmann.Molecule.Definition93OrientedActualContactSupportWitness
public import Boltzmann.Molecule.Definition93OrientedRecoveredUpdatedBoundary

/-!
# Endpoint speed bounds on a nonzero actual anchored G profile

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the all-edge velocity support preceding (9.22).

ONE nonzero original-Q witness from the actual anchored G integral gives
both endpoint bounds: the actual free bottom0 velocity and the supplied
original fixed G.top1 velocity. The former is read from its independently
inherited original edge, the latter from the SAME actual G seed/update.
No time-domain, (9.22), contact-witness or bound on the profile is supplied.

The first endpoint remains the actual free-state coordinate. It is NOT
silently identified with the original supplied F fixed parameter at every
raw free state. The G endpoint is its literal supplied inherited parameter.
No reader-image, source law, AE or new-copy agreement is used. This result
does not assert that the kernel itself vanishes outside Q's support or
identify an original mixed-fixed fiber or physical collision indicator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedActualFixedEndpointSpeed

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration CollisionJointReversal ActualFullOneAtomSource
open OrientedActualContactSupportWitness OrientedRecoveredInheritedBoundary
open OrientedRecoveredUpdatedBoundary OrientedTwoAtomCutCarriers OrientedTwoAtomFixedEnds
open GeneralCutRawStateRecovery GeneralCutRecoveredOutputCoordinates
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputVolume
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
  (R : ℝ)

local notation "Free" => MoleculeData.incidence
  (generalCutOutputData data wellFormed (Singleton.singleton F) true)
local notation "Fixed" => MoleculeData.incidence
  (generalCutOutputData data wellFormed (Singleton.singleton F) false)
local notation "RawFixed" => Definition73AllEdgeRealAssociatedVariables d (Fixed)
local notation "Pair" => PhasePoint d × PhasePoint d
local notation "wholePresentations" => generalCutOriginalBranchPresentationFamily
  wellFormed.linePathWellFormed wellFormed.parentAcyclic (Singleton.singleton F) presentations
local notation "freePresentations" => generalCutOutputBranchPresentationFamily
  data wellFormed (Singleton.singleton F) true (wholePresentations)
local notation "fixedPresentations" => generalCutOutputBranchPresentationFamily
  data wellFormed (Singleton.singleton F) false (wholePresentations)
local notation "freeAtom" =>
  Equiv.symm (generalCutOutputAtomEquiv data wellFormed (Singleton.singleton F) true)
    (Subtype.mk F (by simp))
local notation "freePresentation" => (freePresentations) (freeAtom)
local notation "fixedSchedule" => generalCutOutputSchedule data wellFormed (Singleton.singleton F) false
  (originalRankWholeCutSchedule data wellFormed (Singleton.singleton F) schedule)
local notation "one" => actual_output_atomCount data wellFormed F G different exhaustive false
local notation "fixedAtom" => RawIncidence.Definition73AtomLinearization.atomAt
  (fixedSchedule) (Fin.cast (Eq.symm (one)) (0 : Fin 1))
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wellFormed (Singleton.singleton F) false)
local notation "fixedShape" => actual_output_bottom_shape data wellFormed F G exhaustive
  noEmpty false (fixedAtom) ((fixedPresentations) (fixedAtom))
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
      (freePresentation) 1), originalFixed (originalRetained))
local notation "kindG" => data.incidence.atomKind G
local notation "source" => retainedFixedTopKernel (fixedSchedule) (fixedPath)
  (fixedPresentations) epsilon (fixedTop)
local notation "rawReader" =>
  (fun output : ℝ × Pair =>
    RawIncidence.Definition73AtomBranchPresentation.updateAllEdgePhaseTimeState
      ((fixedPresentations) (fixedAtom))
      (definition73BottomSeed
        (MeasurableEquiv.symm (bottomPairChart d (fixedPath) ((fixedPresentations) (fixedAtom))
          (fixedShape)) (Prod.snd output)))
      ((sharedPair), Prod.fst output))

include different exhaustive bondForm uniqueBond firstBond secondBond noEmpty

/-- Original all-edge speed support controls both actual endpoints when
the SAME actual anchored G profile is nonzero, without any time support. -/
theorem endpoint_speeds_of_actual_fixed_integral_ne_zero
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q)
    (support : ∀ originalState, Q originalState ≠ 0 →
      ∀ edge : data.incidence.Edge, ‖(originalState.1 edge).2‖ ≤ R)
    (nonzero : (∫⁻ state,
      Q (recoverOriginalCutPair data wellFormed {F} d (freeState, state)) ∂source) ≠ 0) :
    ‖(freeState.1 ((freePresentation).bottomEdgeAtSlot 0)).2‖ ≤ R ∧
      ‖(originalFixed (originalRetained)).2‖ ≤ R := by
  obtain ⟨time, _strict, _radius, originalNonzero, _firstTime, _secondTime⟩ :=
    exists_original_contact_witness_of_actual_fixed_integral_ne_zero
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule epsilon originalFixed freeState hQ nonzero
  let output : ℝ × Pair := match (generalizing := false) kindG with
    | .C => (-time, reversePair
        (definition73SerialOutput .C epsilon (time, reversePair (sharedPair))))
    | .O => (time, definition73SerialOutput .O epsilon (time, sharedPair))
  let fixedState : RawFixed := (rawReader) output
  let recovered := recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState)
  change Q recovered ≠ 0 at originalNonzero
  have speeds := support recovered originalNonzero
  have firstRead : recovered.1 ((presentations F).bottomEdgeAtSlot 0) =
      freeState.1 ((freePresentation).bottomEdgeAtSlot 0) :=
    recoverOriginalCutPair_free_bottom_zero data wellFormed F presentations
      ((fixed_shape _).mpr (Or.inl rfl)) (freeAtom) (freeState, fixedState)
  have lastRead : recovered.1 ((presentations G).topEdgeAtSlot 1) =
      originalFixed (originalRetained) :=
    recoverOriginalCutPair_fixed_top_one_update data wellFormed F G exhaustive presentations
      ((fixed_shape _).mpr (Or.inr rfl)) (fixedAtom) freeState
      (definition73BottomSeed
        ((bottomPairChart d (fixedPath) ((fixedPresentations) (fixedAtom))
          (fixedShape)).symm output.2)) (sharedPair, output.1)
  have firstSpeed := speeds ((presentations F).bottomEdgeAtSlot 0)
  rw [firstRead] at firstSpeed
  have lastSpeed := speeds ((presentations G).topEdgeAtSlot 1)
  rw [lastRead] at lastSpeed
  exact ⟨firstSpeed, lastSpeed⟩

end

end Boltzmann.Molecule.OrientedActualFixedEndpointSpeed
