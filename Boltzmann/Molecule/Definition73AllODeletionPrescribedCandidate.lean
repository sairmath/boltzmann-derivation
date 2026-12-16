module

public import Boltzmann.Molecule.AllODeletionLocalClockCoordinates
public import Boltzmann.Molecule.Definition73OriginalTargetPrefixPrescribedReduction
public import Boltzmann.Molecule.Definition73ODeletionTimeDomain
public import Boltzmann.Molecule.Definition73LocalClockRebaseDomain

/-!
# A genuine positive candidate from an original mixed C/O state

Locked source: arXiv:2408.07818v3, Definitions 3.10--3.11, the COMPLETE
Definition 3.17 and Footnote 6, Definition 3.22 and Remark 3.24, and
Definition 7.3, printed pages 28--30, 32--33 and 64--65.

Follow the SUPPLIED all-O deletion, preserving its actual target and label
transport. Original regularity, whole D and clock injectivity derive those
properties on the genuine transported target state. Rebase that SAME target
incidence to lowest layer one and apply the simultaneous inverse clock
change with the ORIGINAL source origin `(real ellLo - 1) * tau`.

The existing complete positive prescribed-word construction now gives an
actual candidate, with its complete reduction and the original tau/query.
Each event reads its SAME retained ORIGINAL C-atom's absolute time minus
that literal real origin. No source C-kind, fullness, lowest-layer-one,
target regularity, geometry, reduction or oracle acceptance is supplied.

The displayed trajectory uses the actual TARGET particle carrier and the
existing transported normalized labels. Transport to the original particle
carrier and its mixed assembled trajectory is a separate exact bridge, not
an alignment premise here. Negative origins are valid as local-state
coordinates, not as an asserted translation of the nonnegative time axis.
The zero-layer first band and prescribed-oracle acceptance remain outside.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion

open Boltzmann.HardSphere Classical
open scoped NNReal

noncomputable section

private def rebasedPositiveCandidate
    {data : MoleculeData} {d : ℕ}
    (hWF : data.WellFormed) (hC : data.IsCMolecule)
    (localLabels : NormalizedLineLabeling data.incidence)
    (localPresentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (localState : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (localRegular : ∀ atom,
      localState ∈ (localPresentations atom).definition73RegularContactStateSet epsilon)
    (localD : localState.2 ∈
      definition73RealAssociatedTimeDomain data.definition73LocalClockRebase.layers tau)
    (localInjective : Function.Injective localState.2) (query : ℝ≥0)
    (hd : 2 ≤ d) (ell : ℕ) (positive : 1 ≤ ell)
    (band : InPrescribedLayerBand ell tau.1 query) :
    PrescribedCMoleculeReductionCandidate epsilon
      (historyFreeContinuation (restrictTrajectory
        (hWF.linePathWellFormed.definition73AssembledTrajectory
          localLabels localState.1 localState.2) query)) tau.1 query :=
  MoleculeData.WellFormed.definition73OriginalTargetPrefixPrescribedCandidate
    (target := data.definition73LocalClockRebase) (d := d) (epsilon := epsilon)
    (data.definition73LocalClockRebase_wellFormed hWF) hC rfl localLabels
    localPresentations tau hepsilon localState localRegular localD localInjective
    query hd ell positive band

private def rebasedAtomEquiv
    {data : MoleculeData} {d : ℕ}
    (hWF : data.WellFormed) (hC : data.IsCMolecule)
    (localLabels : NormalizedLineLabeling data.incidence)
    (localPresentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (localState : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (localRegular : ∀ atom,
      localState ∈ (localPresentations atom).definition73RegularContactStateSet epsilon)
    (localD : localState.2 ∈
      definition73RealAssociatedTimeDomain data.definition73LocalClockRebase.layers tau)
    (localInjective : Function.Injective localState.2) (query : ℝ≥0) :
    let regular := hWF.linePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
      localLabels localPresentations hepsilon localState localRegular localD.2 localInjective query
    (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).Atom ≃
      {atom : data.incidence.Atom // localState.2 atom < (query : ℝ)} :=
  MoleculeData.WellFormed.definition73OriginalTargetPrefixAtomEquiv
    (target := data.definition73LocalClockRebase) (d := d) (epsilon := epsilon)
    (data.definition73LocalClockRebase_wellFormed hWF) hC rfl localLabels
    localPresentations tau hepsilon localState localRegular localD localInjective query

private theorem rebasedCandidate_eventTime
    {data : MoleculeData} {d : ℕ}
    (hWF : data.WellFormed) (hC : data.IsCMolecule)
    (localLabels : NormalizedLineLabeling data.incidence)
    (localPresentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (localState : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (localRegular : ∀ atom,
      localState ∈ (localPresentations atom).definition73RegularContactStateSet epsilon)
    (localD : localState.2 ∈
      definition73RealAssociatedTimeDomain data.definition73LocalClockRebase.layers tau)
    (localInjective : Function.Injective localState.2) (query : ℝ≥0)
    (hd : 2 ≤ d) (ell : ℕ) (positive : 1 ≤ ell)
    (band : InPrescribedLayerBand ell tau.1 query)
    (atom : (physicalCollisionWordRawIncidence
      (hWF.linePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
        localLabels localPresentations hepsilon localState localRegular localD.2 localInjective
        query).strictPastCollisionOrderedPairs).Atom) :
    ((rebasedPositiveCandidate hWF hC localLabels localPresentations tau hepsilon
      localState localRegular localD localInjective query hd ell positive band).reduction.events.eventTime
        atom : ℝ) =
      localState.2 ((rebasedAtomEquiv hWF hC localLabels localPresentations tau hepsilon
        localState localRegular localD localInjective query) atom).1 := by
  have eventTime :=
    MoleculeData.WellFormed.definition73OriginalTargetPrefixPrescribedReduction_eventTime
      (data.definition73LocalClockRebase_wellFormed hWF) hC rfl localLabels localPresentations
      tau hepsilon localState localRegular localD localInjective query hd ell positive band atom
  have clock := MoleculeData.WellFormed.definition73OriginalTargetPrefixAtomEquiv_time
    (data.definition73LocalClockRebase_wellFormed hWF) hC rfl localLabels localPresentations
    tau hepsilon localState localRegular localD localInjective query atom
  exact (congrArg (fun time : ℝ≥0 => (time : ℝ)) eventTime).trans clock.symm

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
local notation "TargetState" =>
  AllODeletion.definition73RealAssociatedStateTransport (d := d) deletion state
local notation "Shifted" => MeasurableEquiv.symm
  (definition73AllEdgeClockOriginMeasurableEquiv
    (M := MoleculeData.incidence target) (d := d) Origin) TargetState
local notation "TargetLabels" => AllODeletion.transportNormalizedLineLabeling deletion labels
local notation "TargetPresentations" =>
  MoleculeData.WellFormed.definition73AtomBranchPresentationFamily (data := target)
    (AllODeletion.target_wellFormed deletion)
local notation "Rebased" => MoleculeData.definition73LocalClockRebase target
local notation "RebasedWF" => MoleculeData.definition73LocalClockRebase_wellFormed target
  (AllODeletion.target_wellFormed deletion)

include hregular in
private theorem shiftedTargetRegular :
    ∀ atom, Shifted ∈ (TargetPresentations atom).definition73RegularContactStateSet epsilon := by
  intro atom
  have targetRegular := deletion.all_mem_regularContactStateSet_definition73RealAssociatedStateTransport
    presentations epsilon state hregular TargetPresentations atom
  apply ((TargetPresentations atom).definition73RegularContactStateSet_clockOrigin_iff
    epsilon Origin Shifted).mp
  simpa only [MeasurableEquiv.apply_symm_apply] using targetRegular

include hD in
private theorem shiftedTargetDomain :
    (Shifted).2 ∈ definition73RealAssociatedTimeDomain (Rebased).layers tau := by
  have targetD := deletion.definition73RealAssociatedStateTransport_mem_realAssociatedTimeDomain
    tau state hD
  have localD := (definition73AllEdgeClockOrigin_symm_mem_localClockRebaseDomain_iff
    target tau TargetState).mpr targetD
  have sameOrigin : (((target.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)) = Origin := by
    exact deletion.definition73LocalClockOrigin_eq (tau.1 : ℝ)
  rw [sameOrigin] at localD
  exact localD

include hinjective in
private theorem shiftedTargetInjective : Function.Injective (Prod.snd Shifted) := by
  intro first second equal
  apply deletion.injective_definition73RealAssociatedStateTransport_times state hinjective
  change (TargetState).2 first - Origin = (TargetState).2 second - Origin at equal
  exact sub_left_injective equal

local notation "Regular" =>
  RawIncidence.LinePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
    (M := MoleculeData.incidence target) (d := d) (epsilon := epsilon)
    (MoleculeData.WellFormed.linePathWellFormed (data := Rebased) RebasedWF) TargetLabels TargetPresentations
    hepsilon Shifted (shiftedTargetRegular (source := source) (target := target) (d := d)
      (epsilon := epsilon) deletion presentations tau state hregular)
    (And.right (shiftedTargetDomain (source := source) (target := target) (d := d) deletion tau state hD))
    (shiftedTargetInjective (source := source) (target := target) (d := d) deletion tau state hinjective) query
local notation "WordRaw" => physicalCollisionWordRawIncidence
  (RegularTrajectoryOn.strictPastCollisionOrderedPairs Regular)
local notation "AtomEquiv" =>
  rebasedAtomEquiv (data := target) (d := d) (epsilon := epsilon)
    (AllODeletion.target_wellFormed deletion) (AllODeletion.target_isCMolecule deletion)
    TargetLabels TargetPresentations tau
    hepsilon Shifted (shiftedTargetRegular (source := source) (target := target) (d := d)
      (epsilon := epsilon) deletion presentations tau state hregular)
    (shiftedTargetDomain (source := source) (target := target) (d := d) deletion tau state hD)
    (shiftedTargetInjective (source := source) (target := target) (d := d) deletion tau state hinjective) query

/-- The actual positive candidate on the supplied deletion target's local
assembly, with every target analytic premise derived from the original
mixed state and the exact source-coordinate clock origin. -/
def definition73LocalClockPrescribedCandidate
    (hd : 2 ≤ d) (prescribedEll : ℕ) (positive : 1 ≤ prescribedEll)
    (band : InPrescribedLayerBand prescribedEll tau.1 query) :
    PrescribedCMoleculeReductionCandidate epsilon
      (historyFreeContinuation (restrictTrajectory
        (deletion.target_wellFormed.linePathWellFormed.definition73AssembledTrajectory
          TargetLabels (Shifted).1 (Shifted).2) query)) tau.1 query :=
  rebasedPositiveCandidate (data := target) (d := d) (epsilon := epsilon)
    deletion.target_wellFormed deletion.target_isCMolecule
    TargetLabels TargetPresentations tau hepsilon Shifted
    (shiftedTargetRegular (source := source) (target := target) (d := d)
      (epsilon := epsilon) deletion presentations tau state hregular)
    (shiftedTargetDomain (source := source) (target := target) (d := d) deletion tau state hD)
    (shiftedTargetInjective (source := source) (target := target) (d := d) deletion tau state hinjective) query hd prescribedEll positive band

/-- The represented event time is the original retained C-atom's exact
absolute clock minus the SOURCE origin. Both decoders are the existing
literal chronological and supplied-deletion equivalences. -/
theorem definition73LocalClockPrescribedCandidate_eventTime
    (hd : 2 ≤ d) (prescribedEll : ℕ) (positive : 1 ≤ prescribedEll)
    (band : InPrescribedLayerBand prescribedEll tau.1 query) (atom : (WordRaw).Atom) :
    (((definition73LocalClockPrescribedCandidate deletion labels presentations tau hepsilon
        state hregular hD hinjective query hd prescribedEll positive band).reduction.events.eventTime
          atom) : ℝ) =
      state.2 (deletion.cAtomEquiv.symm
        ⟨((AtomEquiv) atom).1, deletion.target_isCMolecule ((AtomEquiv) atom).1⟩).1 - Origin := by
  have localReader := rebasedCandidate_eventTime (data := target) (d := d) (epsilon := epsilon)
    deletion.target_wellFormed deletion.target_isCMolecule TargetLabels TargetPresentations
    tau hepsilon Shifted
    (shiftedTargetRegular (source := source) (target := target) (d := d)
      (epsilon := epsilon) deletion presentations tau state hregular)
    (shiftedTargetDomain (source := source) (target := target) (d := d) deletion tau state hD)
    (shiftedTargetInjective (source := source) (target := target) (d := d) deletion tau state hinjective)
    query hd prescribedEll positive band atom
  have originalClock := deletion.definition73RealAssociatedStateTransport_clockOrigin_symm_atomTime
    Origin state ((AtomEquiv) atom).1
  exact localReader.trans originalClock

end

end Boltzmann.Molecule.AllODeletion
