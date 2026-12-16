module

public import Boltzmann.Molecule.AllODeletionLocalClockCoordinates
public import Boltzmann.Molecule.Definition73AllODeletionPrescribedCandidate
public import Boltzmann.Molecule.Definition73AllODeletionAssembledTrajectory
public import Boltzmann.Molecule.PrescribedReductionIsoTransport

/-!
# The actual all-O candidate on the original particle carrier

Locked source: arXiv:2408.07818v3, Definitions 3.10--3.11, the COMPLETE
Definition 3.17 and Footnote 6, Definition 3.22 and Remark 3.24, and
Definition 7.3, printed pages 28--30, 32--33 and 64--65.

Apply the existing complete all-O assembly theorem to the ORIGINAL mixed
state after its simultaneous inverse phase/time clock change. The proved
coordinate square identifies its target with the SAME local target state
used by the actual positive candidate. The only particle map is the genuine
finite-count cast of the SUPPLIED deletion and its existing transported
normalized labels; every original particle, including empty lines, remains.

The literal incoming-history continuation commutes with this exact particle
pullback on the closed history AND on the entire free future. The complete
existing prescribed-reduction transport, with the IDENTITY molecule-data
isomorphism, therefore carries the SAME candidate to the original mixed
local-clock assembly's continuation. Its data and every event time are
unchanged; no alternative candidate or abstract existence witness is chosen.

No source C-kind, fullness, lowest-layer-one, target geometry, trajectory
alignment or oracle-acceptance premise is added. A negative real clock origin
is interpreted only through the actual shifted state. The conclusion is
about incoming-history free continuation, not the original unrestricted
future, and does not resolve the zero-layer first band or governing oracle.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion

open Boltzmann.HardSphere Classical
open scoped NNReal

noncomputable section

variable {source target : MoleculeData} {d : ℕ}
    (deletion : AllODeletion source target)
    (labels : NormalizedLineLabeling source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau)
    (hinjective : Function.Injective state.2) (query : ℝ≥0)

local notation "Origin" =>
  (((LayerBounds.ellLo (LayerData.bounds (MoleculeData.layers source)) : ℝ) - 1) *
    ((Subtype.val tau : ℝ≥0) : ℝ))
local notation "SourceShifted" => MeasurableEquiv.symm
  (definition73AllEdgeClockOriginMeasurableEquiv Origin) state
local notation "TargetShifted" => MeasurableEquiv.symm
  (definition73AllEdgeClockOriginMeasurableEquiv Origin)
    (AllODeletion.definition73RealAssociatedStateTransport deletion state)
local notation "TargetLabels" => AllODeletion.transportNormalizedLineLabeling deletion labels
local notation "SourceTrajectory" =>
  RawIncidence.LinePathWellFormed.definition73AssembledTrajectory
    (MoleculeData.WellFormed.linePathWellFormed (AllODeletion.source_wellFormed deletion))
    labels (Prod.fst SourceShifted) (Prod.snd SourceShifted)
local notation "TargetTrajectory" =>
  RawIncidence.LinePathWellFormed.definition73AssembledTrajectory
    (MoleculeData.WellFormed.linePathWellFormed (AllODeletion.target_wellFormed deletion))
    TargetLabels (Prod.fst TargetShifted) (Prod.snd TargetShifted)
local notation "SourceContinuation" =>
  historyFreeContinuation (restrictTrajectory SourceTrajectory query)
local notation "TargetContinuation" =>
  historyFreeContinuation (restrictTrajectory TargetTrajectory query)

include hregular hD in
/-- Both actual local-clock assemblies agree on every original physical
particle at every nonnegative time, with the exact supplied-deletion count
cast. Regularity and order of the shifted source are derived. -/
theorem definition73LocalClockAssembledTrajectory_eq :
    (fun time particle =>
      TargetTrajectory time (finCongr deletion.lineCount_eq particle)) = SourceTrajectory := by
  have shiftedRegular : ∀ atom, SourceShifted ∈
      (presentations atom).definition73RegularContactStateSet epsilon := by
    intro atom
    apply ((presentations atom).definition73RegularContactStateSet_clockOrigin_iff
      epsilon Origin SourceShifted).mp
    simpa only [MeasurableEquiv.apply_symm_apply] using hregular atom
  have shiftedOrder : ∀ parent child, source.incidence.Parent parent child →
      (SourceShifted).2 child < (SourceShifted).2 parent := by
    intro parent child related
    change state.2 child - Origin < state.2 parent - Origin
    exact sub_lt_sub_right (hD.2 parent child related) Origin
  have assembly := deletion.definition73AssembledTrajectory_eq labels presentations epsilon
    SourceShifted shiftedRegular shiftedOrder
  rw [deletion.definition73RealAssociatedStateTransport_clockOrigin_symm Origin state] at assembly
  exact assembly

include hregular hD in
/-- The literal closed-history and free-future branches both commute with
the SAME physical particle pullback. No future-trajectory equality is assumed. -/
theorem definition73LocalClockHistoryFreeContinuation_eq :
    (fun time particle =>
      TargetContinuation time (finCongr deletion.lineCount_eq particle)) = SourceContinuation := by
  have assembly := definition73LocalClockAssembledTrajectory_eq
    deletion labels presentations tau state hregular hD
  funext time particle
  by_cases before : time ≤ query
  · simpa only [historyFreeContinuation, restrictTrajectory, dite_eq_left before] using
      congrFun (congrFun assembly time) particle
  · simpa only [historyFreeContinuation, restrictTrajectory, dite_eq_right before] using
      congrArg (fun phase => Kinetic.freeTransport ((time : ℝ) - (query : ℝ)) phase)
        (congrFun (congrFun assembly query) particle)

variable (hd : 2 ≤ d) (prescribedEll : ℕ) (positive : 1 ≤ prescribedEll)
    (band : InPrescribedLayerBand prescribedEll tau.1 query)

local notation "TargetCandidate" => definition73LocalClockPrescribedCandidate
  deletion labels presentations tau hepsilon state hregular hD hinjective query
    hd prescribedEll positive band

/-- The SAME concrete candidate now reduces the original mixed assembly's
incoming continuation on ORIGINAL particle indices. All fields are carried
by genuine trajectory conjugacy and the identity molecule-data isomorphism. -/
def definition73OriginalParticlePrescribedCandidate :
    PrescribedCMoleculeReductionCandidate epsilon SourceContinuation tau.1 query := by
  let actual := definition73LocalClockPrescribedCandidate deletion labels presentations tau hepsilon
    state hregular hD hinjective query hd prescribedEll positive band
  have conjugate : TrajectoryConjugate TargetContinuation SourceContinuation
      (finCongr deletion.lineCount_eq).symm := by
    intro time particle
    have reader := congrFun (congrFun
      (definition73LocalClockHistoryFreeContinuation_eq deletion labels presentations tau
        state hregular hD query) time) ((finCongr deletion.lineCount_eq).symm particle)
    simpa only [Equiv.apply_symm_apply] using reader
  exact
    { data := actual.data
      isCMolecule := actual.isCMolecule
      reduction := actual.reduction.isoTransport (MoleculeDataIso.refl actual.data) conjugate }

/-- Particle transport preserves the entire actual candidate molecule,
including all five raw carriers, layers, end statuses and initial links. -/
theorem definition73OriginalParticlePrescribedCandidate_data :
    (definition73OriginalParticlePrescribedCandidate deletion labels presentations tau hepsilon
      state hregular hD hinjective query hd prescribedEll positive band).data =
        (TargetCandidate).data := rfl

/-- Every literal atom keeps the SAME candidate event time. Together with
the target candidate's original-C-atom reader, this preserves its exact
original absolute clock minus the source origin, not merely event counts. -/
theorem definition73OriginalParticlePrescribedCandidate_eventTime
    (atom : (TargetCandidate).data.incidence.Atom) :
    (definition73OriginalParticlePrescribedCandidate deletion labels presentations tau hepsilon
      state hregular hD hinjective query hd prescribedEll positive band).reduction.events.eventTime atom =
        (TargetCandidate).reduction.events.eventTime atom := rfl

end

end Boltzmann.Molecule.AllODeletion
