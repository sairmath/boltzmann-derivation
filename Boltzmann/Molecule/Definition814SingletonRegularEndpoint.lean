module

public import Boltzmann.Molecule.Definition814EndpointVectorCopyChain
public import Boltzmann.Molecule.Definition814EndpointRegularPinnedChain
public import Boltzmann.Molecule.Definition73SharedBondStateUpdate

/-!
# The actual singleton-lowest endpoint and its regular pinned-chain measure

The pivot is the genuine original incoming bond, and the output slot is
derived from its actual TOP port in the original branch presentation.
The source construction extends the original regular-contact kernel by
the independent pinned residual fiber and then retains the full literal
all-edge/atom-time update. Both ordered local output phases and their
time remain explicit, as does every original bond coordinate.

The exact graph and joint-test identities retain the original radial-time
measure and one incoming flux. The all-edge update is a reader-state
update, not a proof of fixed-fiber preservation or global shared-coordinate
assembly. The C anchor is the actual scattered top output, never identified
with an external raw bottom phase. No unrestricted Delta identity is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.SingletonRegularEndpoint

open Classical MeasureTheory EndpointVectorCopyChain EndpointRegularPinnedChain
open scoped ENNReal

noncomputable section

variable {M : RawIncidence}
variable (hpath : M.LinePathWellFormed) (segment : M.OvSegment)
  (nonempty : segment.bondsInSegment.Nonempty) (first : M.Atom) (rest : List M.Atom)
  (order : segment.atomsLowToHigh = first :: rest)
  (presentation : M.Definition73AtomBranchPresentation first) (d n : ℕ)
  (lengthEq : (bondEdgesHighToLow segment).length = n + 1)

local notation "pivot" => singletonFirstIncomingBond hpath segment nonempty first rest order
local notation "slot" => singletonEndpointAnchorSlot hpath segment nonempty first rest order presentation
local notation "Output" => ℝ × (PhasePoint d × PhasePoint d)
local notation "Bonds" => OriginalBond segment → PhasePoint d
local notation "State" => Definition73AllEdgeRealAssociatedVariables d M

/-- Keep the literal full all-edge state and every atom clock, updating
only the original endpoint's two top edges and its own actual time. -/
def singletonEndpointUpdate (source : State) (output : Output) : State :=
  presentation.updateAllEdgePhaseTimeState source (output.2, output.1)

theorem measurable_singletonEndpointUpdate (source : State) :
    Measurable (singletonEndpointUpdate first presentation d source) :=
  presentation.measurable_updateAllEdgePhaseTimeState.comp
    (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))

/-- The updated phase at the same raw ORIGINAL anchor bond is exactly the
actual outgoing branch derived from its top-port identity. -/
theorem singletonEndpointUpdate_anchor (source : State) (output : Output) :
    (singletonEndpointUpdate first presentation d source output).1 (pivot).val.val =
      definition73PhasePairAtSlot output.2 slot := by
  exact singletonEndpointAnchorSlot_update_phase
    hpath segment nonempty first rest order presentation source.1 output.2

/-- This graph retains BOTH output phases, their actual time, the full
source reader update and all original bonds rooted at that raw-edge read. -/
def singletonEndpointGraph (source : State) (output : Output) : Output × (State × Bonds) :=
  (output, (singletonEndpointUpdate first presentation d source output,
    fun _ => (singletonEndpointUpdate first presentation d source output).1 (pivot).val.val))

theorem measurable_singletonEndpointGraph (source : State) :
    Measurable (singletonEndpointGraph hpath segment nonempty first rest order presentation d source) :=
  measurable_id.prodMk ((measurable_singletonEndpointUpdate first presentation d source).prodMk
    (measurable_pi_lambda _ fun _ =>
      (measurable_pi_apply (pivot).val.val).comp
        (measurable_singletonEndpointUpdate first presentation d source).fst))

/-- Start from the actual original regular-contact/pinned-fiber measure,
with its proved geometric pivot and slot, and retain the full updated
source reader. This is not defined as the graph measure proved below. -/
def singletonRegularEndpointMeasure (epsilon : ℝ) (source : State) :
    Measure (Output × (State × Bonds)) :=
  (regularEndpointPinnedChainKernel segment d n lengthEq pivot slot (M.atomKind first)
    (epsilon, presentation.incomingPhasePair source.1)).map
    (fun pair => (pair.1, (singletonEndpointUpdate first presentation d source pair.1, pair.2)))

/-- Exact equality to the graph of the genuine endpoint update. Its proof
uses the actual original raw anchor read, not a supplied branch match. -/
theorem singletonRegularEndpointMeasure_eq_map (epsilon : ℝ) (source : State) :
    singletonRegularEndpointMeasure hpath segment nonempty first rest order presentation d n lengthEq
      epsilon source =
      (definition73RegularContactKernel d (M.atomKind first)
        (epsilon, presentation.incomingPhasePair source.1)).map
        (singletonEndpointGraph hpath segment nonempty first rest order presentation d source) := by
  have liftMeasurable : Measurable (fun pair : Output × Bonds =>
      (pair.1, (singletonEndpointUpdate first presentation d source pair.1, pair.2))) :=
    measurable_fst.prodMk
      (((measurable_singletonEndpointUpdate first presentation d source).comp measurable_fst).prodMk
        measurable_snd)
  have copyMeasurable : Measurable (fun output : Output =>
      (output, fun _ : OriginalBond segment => definition73PhasePairAtSlot output.2 slot)) := by
    apply measurable_id.prodMk
    apply measurable_pi_lambda
    intro _
    unfold definition73PhasePairAtSlot
    split_ifs <;> fun_prop
  rw [singletonRegularEndpointMeasure, regularEndpointPinnedChainKernel_eq_map,
    Measure.map_map liftMeasurable copyMeasurable]
  apply congrArg (fun f => (definition73RegularContactKernel d (M.atomKind first)
    (epsilon, presentation.incomingPhasePair source.1)).map f)
  funext output
  dsimp only [Function.comp_apply, singletonEndpointGraph]
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  funext _
  exact (singletonEndpointUpdate_anchor hpath segment nonempty first rest order presentation d
    source output).symm

/-- The SAME joint test retains time, both endpoint outputs, the literal
full-state update and every original bond. The radial measure and incoming
flux appear exactly once, for every real epsilon and dimension. -/
theorem lintegral_singletonRegularEndpointMeasure_radial
    (epsilon : ℝ) (source : State)
    (Q : Output × (State × Bonds) → ℝ≥0∞) (hQ : Measurable Q) :
    let incoming := presentation.incomingPhasePair source.1
    (∫⁻ joint, Q joint
      ∂singletonRegularEndpointMeasure hpath segment nonempty first rest order presentation d n lengthEq
        epsilon source) =
      ∫⁻ time, definition73IncomingFlux epsilon (time, incoming) *
        Q (singletonEndpointGraph hpath segment nonempty first rest order presentation d source
          (time, definition73SerialOutput (M.atomKind first) epsilon (time, incoming)))
        ∂definition73RadialTimeMeasure
          (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) epsilon := by
  dsimp only
  have testMeasurable : Measurable (fun output : Output =>
      Q (singletonEndpointGraph hpath segment nonempty first rest order presentation d source
        output)) :=
    hQ.comp (measurable_singletonEndpointGraph
      hpath segment nonempty first rest order presentation d source)
  rw [singletonRegularEndpointMeasure_eq_map,
    lintegral_map hQ (measurable_singletonEndpointGraph
      hpath segment nonempty first rest order presentation d source),
    lintegral_definition73RegularContactKernel (M.atomKind first) epsilon
      (presentation.incomingPhasePair source.1) testMeasurable]
  apply lintegral_congr
  intro time
  exact lintegral_definition73FluxVectorKernel (M.atomKind first) epsilon
    (time, presentation.incomingPhasePair source.1) _

/-- At a genuine incoming event, arbitrary literal time windows and the
same joint test evaluate at that time. No endpoint is silently removed and
no measurability of this final test/window is required after normalization. -/
theorem setLIntegral_singletonRegularEndpointMeasure
    (source : State) {epsilon time : ℝ}
    (incomingAt : time ∈ definition73IncomingTimes
      ((presentation.incomingPhasePair source.1).1.1 - (presentation.incomingPhasePair source.1).2.1)
      ((presentation.incomingPhasePair source.1).1.2 - (presentation.incomingPhasePair source.1).2.2))
    (contact : ‖(presentation.incomingPhasePair source.1).1.1 -
      (presentation.incomingPhasePair source.1).2.1 + time •
      ((presentation.incomingPhasePair source.1).1.2 - (presentation.incomingPhasePair source.1).2.2)‖ = epsilon)
    (window : Set ℝ) (Q : Output × (State × Bonds) → ℝ≥0∞) :
    (∫⁻ joint in (fun joint => joint.1.1) ⁻¹' window, Q joint
      ∂singletonRegularEndpointMeasure hpath segment nonempty first rest order presentation d n lengthEq
        epsilon source) =
      window.indicator (fun actualTime =>
        Q (singletonEndpointGraph hpath segment nonempty first rest order presentation d source
          (actualTime, definition73SerialOutput (M.atomKind first) epsilon
            (actualTime, presentation.incomingPhasePair source.1)))) time := by
  letI : Fintype (OriginalBond segment) := Fintype.ofFinite _
  letI : MeasurableSingletonClass (OriginalBond segment → PhasePoint d) := inferInstance
  letI : Fintype M.Edge := Fintype.ofFinite _
  letI : Fintype M.Atom := Fintype.ofFinite _
  letI : MeasurableSingletonClass State := inferInstance
  rw [singletonRegularEndpointMeasure_eq_map,
    definition73RegularContactKernel_eq_dirac (M.atomKind first)
      (presentation.incomingPhasePair source.1) incomingAt contact,
    Measure.map_dirac' (measurable_singletonEndpointGraph
      hpath segment nonempty first rest order presentation d source)]
  rw [setLIntegral_dirac Q ((fun joint => joint.1.1) ⁻¹' window)]
  by_cases member : time ∈ window <;> simp [singletonEndpointGraph, member]

end
end Boltzmann.Molecule.RawIncidence.OvSegment.SingletonRegularEndpoint
