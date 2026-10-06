module

public import Boltzmann.Molecule.ActualFixedChildNormalizedProfile
public import Boltzmann.Molecule.ActualOrderedLiteralIntegral

/-!
# Actual fixed-child composition realizes the literal joint distribution

The independently normalized F / XF / XX ordered pairing converges on
compact joint tests to the existing positive realization. Its auxiliary
free-child cut may be empty: the proved source comparison identifies the
SAME original nonfull joint measure, without a new representation axiom.

At a full ROOT this gives a joint endpoint with the literal Q_M 1_P
functional. The event equality is the existing exact source-measure law,
not a consequence of testing a discontinuous indicator in a weak limit.
All original fixed coordinates, signed clocks, labels, initial links,
printed-minus input and epsilon factors remain unchanged. Neither output
fullness, every-fixed convergence nor a general P8.18 sequence is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedChildLiteralConsumer

open Classical MeasureTheory Filter Set
open ActualFixedChildJointSource ActualFixedChildNormalizedProfile
open ActualBothChildClassAllocation OriginalUnionStarSource
open ActualOrderedDistributionRealization NonfullFixedCoordinateTransfer
open NonfullJointRadonCharacterization
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open scoped Topology ENNReal CompactlySupported

noncomputable section

variable {d : ℕ}
variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "Joint" => Definition73RealAssociatedVariables d data.incidence ×
  Definition73FixedPhaseConfiguration d data.incidence

/-- The literal three-factor ordered pairing, with an arbitrary SAME joint
test on original star/time and ALL-fixed coordinates. Its positive-scale
value is defined from actual output profiles, not the limiting measure. -/
def fixedChildOrderedProfilePairing
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (childSelection : Finset
      (MoleculeData.incidence (generalCutOutputData data wf selection false)).Atom)
    (epsilon : ℝ)
    (vectorProfiles : data.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : data.incidence.Atom → ℝ → ℝ)
    (Q : Joint → ℝ) (scale : ℝ) : ℝ :=
  let second := originalChildSelection data wf selection false childSelection
  let H := OriginalInput data wf selection childSelection d
  let state := fun input : H =>
    (allEdgeReader wf.linePathWellFormed selection second d input.1.2 input.1.1, input.2)
  let scaledVectors := fun atom branch point => ENNReal.ofReal
    (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfiles atom branch (scale • point))
  let scaledRadial := fun atom radius => ENNReal.ofReal
    (scale * radialProfiles atom (scale * radius))
  ActualFixedChildJointPairing.orderedIntegral data wf selection childSelection d
    (fun input : H =>
      (normalizedFixedChildOutputProduct data wf selection presentations childSelection epsilon
        scaledVectors scaledRadial (state input)).toReal *
      Q (nonfullFixedCoordinateMeasurableEquiv (state input)))

variable (schedule : data.incidence.Definition73AtomLinearization)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (childSelection : Finset
    (MoleculeData.incidence (generalCutOutputData data wf selection false)).Atom)
  (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
  (vectorProfiles : data.incidence.Atom → Bool → PhasePoint d → ℝ)
  (radialProfiles : data.incidence.Atom → ℝ → ℝ)
  (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
  (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
  (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
  (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
  (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
  (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1)

local notation "Ordered" => orderedDistributionMeasure data wf selection schedule presentations
  (∅ : Finset (RawIncidence.Atom (MoleculeData.incidence (generalCutOutputData data wf selection true))))
  hd hepsilon vectorProfiles radialProfiles vectorNonnegative radialNonnegative
  vectorCompact radialCompact vectorMass radialMass

/-- Genuine compact-test realization of the fixed-child composition in
the SAME already constructed positive joint measure. No target convergence
or singular source identity is supplied as a premise. -/
theorem tendsto_fixedChildPairing_realization (Q : C_c(Joint, ℝ)) :
    Tendsto (fixedChildOrderedProfilePairing data wf selection presentations childSelection
      epsilon vectorProfiles radialProfiles Q) atTop (𝓝 (∫ input, Q input ∂Ordered)) := by
  rw [orderedDistributionMeasure_eq_original]
  have result :=
    finite_and_tendsto_fixedChildNormalizedProfile_regularSource
      data wf selection schedule presentations childSelection hd hepsilon
      (fun state => Q (nonfullFixedCoordinateMeasurableEquiv state))
      (Q.continuous.comp continuous_nonfullFixedCoordinateMeasurableEquiv)
      (hasCompactSupport_nonfullFixedCoordinatePullback Q.hasCompactSupport)
      vectorProfiles radialProfiles vectorNonnegative radialNonnegative
      vectorCompact radialCompact vectorMass radialMass
  have limit := result.2.2
  change Tendsto (fixedChildOrderedProfilePairing data wf selection presentations childSelection
    epsilon vectorProfiles radialProfiles Q) atTop
      (𝓝 (∫ input : Joint,
        Q (nonfullFixedCoordinateMeasurableEquiv
          ((nonfullFixedCoordinateMeasurableEquiv (d := d) («M» := data.incidence)).symm input))
        ∂ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) •
          nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon)) at limit
  simpa only [MeasurableEquiv.apply_symm_apply] using limit

variable (hfull : data.IsFull) (lowest : 1 ≤ data.layers.bounds.ellLo)
  (labels : NormalizedLineLabeling data.incidence)
  (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
  (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)

local notation "literalQ" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks)
local notation "positiveQ" => (fun input => ENNReal.ofReal (literalQ input))

/-- The actual fixed-child compact realization and original literal Q_M 1_P
use one positive measure. The second conclusion follows from the exact
measurable-event source identity, not from indicator-profile convergence.
Only the original ROOT is full; both children retain their actual ends. -/
theorem fixedChild_realization_and_literal_indicator
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (hevent : MeasurableSet event) :
    (∀ Q : C_c(Joint, ℝ),
      Tendsto (fixedChildOrderedProfilePairing data wf selection presentations childSelection
        epsilon vectorProfiles radialProfiles Q) atTop (𝓝 (∫ input, Q input ∂Ordered))) ∧
    schedule.definition73FullRegularAssociatedLIntegral hfull wf.linePathWellFormed
      presentations epsilon (event.indicator positiveQ) =
      ∫⁻ joint, event.indicator positiveQ joint.1 ∂Ordered := by
  constructor
  · intro Q
    exact tendsto_fixedChildPairing_realization data wf selection schedule presentations
      childSelection hd hepsilon vectorProfiles radialProfiles vectorNonnegative radialNonnegative
      vectorCompact radialCompact vectorMass radialMass Q
  · exact ActualOrderedLiteralIntegral.fullRegularAssociatedLIntegral_literal_indicator_eq_ordered
      data wf selection schedule presentations
      (∅ : Finset (MoleculeData.incidence (generalCutOutputData data wf selection true)).Atom)
      hd hepsilon vectorProfiles radialProfiles vectorNonnegative radialNonnegative
      vectorCompact radialCompact vectorMass radialMass hfull lowest labels tau fA initialLinks
      event hevent

end

end Boltzmann.Molecule.ActualFixedChildLiteralConsumer
