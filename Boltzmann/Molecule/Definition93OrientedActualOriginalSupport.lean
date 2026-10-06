module

public import Boltzmann.Molecule.Definition93OrientedActualContactSupportWitness
public import Boltzmann.Molecule.Definition93OrientedRecoveredUpdatedBoundary
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Original Q support gives the actual free-source contact support

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the original support in (9.22) and after (9.26).

ONE explicit C983 witness with the SAME original Q nonzero supplies all
conclusions simultaneously: both actual free incoming velocity bounds,
the complete original time-domain tuple, the literal endpoint/time
alternative (9.22), and the second contact at that tuple's original G
clock. Different existential witnesses are never combined.

The first velocity uses the independently inherited original F.bottom0.
The second uses the proved actual free bottom1 star and its exact original
star label, so the original all-edge velocity bound applies literally.
The other endpoint is the inherited original G.top1, read after the actual
G update as the supplied original fixed phase. C reverses the contact
time and both velocities together; O leaves them unchanged.

No source identity, clock map, contact-support, AE or new-copy agreement
premise is introduced. This transfers explicit original Q support to the
constructed restricted regular source, not to a physical weak/grazing
indicator, unrestricted Delta or an unidentified original mixed fiber.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedActualOriginalSupport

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
  (tau : PositiveLayerWidth) (upsilon R : ℝ)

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

/-- All actual incoming gain-support clauses follow from ONE nonzero
original Q witness, retaining the original layers and both fixed endpoints. -/
theorem actual_free_support_of_original_support
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(originalState.1 edge).2‖ ≤ R) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      (epsilon ^ (1 - upsilon) ≤
          max ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).1 -
              (originalState.1 ((presentations G).topEdgeAtSlot 1)).1‖
            ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).2 -
              (originalState.1 ((presentations G).topEdgeAtSlot 1)).2‖ ∨
        epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G|))
    (nonzero : (∫⁻ state,
      Q (recoverOriginalCutPair data wellFormed {F} d (freeState, state)) ∂source) ≠ 0) :
    let z₁ := freeState.1 ((freePresentation).bottomEdgeAtSlot 0)
    let z₂ := freeState.1 ((freePresentation).bottomEdgeAtSlot 1)
    let z₇ := originalFixed (originalRetained)
    ‖z₁.2‖ ≤ R ∧ ‖z₂.2‖ ≤ R ∧
      ∃ times : Definition73RealAtomTimes data.incidence,
        times ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
        times F = freeState.2 (freeAtom) ∧
        (epsilon ^ (1 - upsilon) ≤ max ‖z₁.1 - z₇.1‖ ‖z₁.2 - z₇.2‖ ∨
          epsilon ^ upsilon ≤ |times F - times G|) ∧
        ‖z₂.1 - z₇.1 + times G • (z₂.2 - z₇.2)‖ = epsilon := by
  obtain ⟨time, _strict, radius, originalNonzero, firstTime, secondTime⟩ :=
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
  change recovered.2 F = freeState.2 (freeAtom) at firstTime
  change recovered.2 G = (match kindG with | .C => -time | .O => time) at secondTime
  obtain ⟨speeds, domain, alternative⟩ := support recovered originalNonzero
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
  have bottomStar : (freePresentation).bottomEdgeAtSlot 1 ∈ (Free).starEdges := by
    by_contra absent
    have fixed := ((Free).not_mem_starEdges_iff_mem_fixedEndEdges _).mp absent
    have same := (free_output_fixed_iff_bottom_zero data wellFormed F G different
      presentations 1 fixed_shape (freeAtom) ((freePresentation).bottomEdgeAtSlot 1)).mp fixed
    have slots : (1 : Fin 2) = 0 := (freePresentation).bottomEdgeAtSlot_injective
      (generalCutOutputData_wellFormed data wellFormed {F} true).linePathWellFormed same
    exact (by decide : (1 : Fin 2) ≠ 0) slots
  let freeStar : Definition73StarEdge (Free) :=
    ⟨(freePresentation).bottomEdgeAtSlot 1, bottomStar⟩
  let originalStar := generalCutOutputOriginalStarSumEquiv data wellFormed {F}
    (Sum.inl freeStar)
  have secondRead : recovered.1 originalStar.val =
      freeState.1 ((freePresentation).bottomEdgeAtSlot 1) :=
    recoverOriginalCutPair_free_star data wellFormed {F} (freeState, fixedState) freeStar
  have firstSpeed := speeds ((presentations F).bottomEdgeAtSlot 0)
  rw [firstRead] at firstSpeed
  have secondSpeed := speeds originalStar.val
  rw [secondRead] at secondSpeed
  rw [firstRead, lastRead] at alternative
  refine ⟨firstSpeed, secondSpeed, recovered.2, domain, firstTime, alternative, ?_⟩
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

end Boltzmann.Molecule.OrientedActualOriginalSupport
