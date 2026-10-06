module

public import Boltzmann.Molecule.Cutting.Section15FirstBadWordCuttingData
public import Boltzmann.Molecule.Section15RootPaddingTimeActual
public import Boltzmann.Molecule.Section15RootPaddingRank

/-!
# Original nonempty first-bad component with its physical labels

Source: arXiv:2408.07818v3, (5.96)--(5.97), printed pages 59--60.
At a selected genuine event, the existing after-event midpoint gives the
same actual including-event prefix. The component is labeled by its
original physical particles and contains the selected original event.
This file identifies its full molecule data with the existing cutting
component; no equal-cardinality surrogate or extra collision is chosen.

The local horizon is bounded by the original one-layer width. This is
structural preparation for root padding, not a physical E certificate
for spectators and not a temporal splice or equation-(3.20) claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false

noncomputable section

namespace Boltzmann.Molecule
open Classical ComponentRestrictionConstruction
open scoped NNReal

/-- The component of an event's first actual particle contains that SAME
event, witnessed through its original bottom port and component decoder. -/
theorem section15WordComponent_nonempty_of_event
    {N : ℕ} (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
    (eventTime : Fin word.length → ℝ≥0)
    (bounded : ∀ event, eventTime event ≤ (ell : ℝ≥0) * tau.1)
    (chronological : StrictMono eventTime) (event : Fin word.length) :
    Nonempty (section15WordComponentData word ell ellPositive tau eventTime bounded
      chronological (word.get event).1.1).incidence.Atom := by
  let source := physicalCollisionWordMoleculeData word ell ellPositive tau eventTime bounded
  let wf := physicalCollisionWordMoleculeData_wellFormed word ell ellPositive tau
    eventTime bounded chronological
  let line := physicalCollisionWordLineEquivIdentity word (word.get event).1.1
  let owner := source.incidence.moleculeComponentOfLine wf.lineEndWellFormed line
  let port := physicalCollisionWordPortEquivIdentity word (event, false, .bottom)
  have belongs : source.incidence.moleculeComponentOfEdge (source.incidence.portEdge port) = owner := by
    exact source.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
      wf.linePathWellFormed line (source.incidence.portEdge port)
      (physicalCollisionWordRawIncidence_port_owner word event false .bottom)
  let atom : ComponentRestrictionAtom source {owner} :=
    ⟨source.incidence.portAtom port, by
      rw [source.mem_atomsInMoleculeComponents_iff]
      refine ⟨source.incidence.portEdge port, source.incidence.portSide port, ?_, ?_⟩
      · exact Finset.mem_singleton.mpr belongs
      · exact (source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, rfl, rfl⟩⟩
  exact ⟨(canonicalComponentRestrictionRealization wf {owner}).atomEquiv atom⟩

end Boltzmann.Molecule

namespace Boltzmann.HardSphere.RegularTrajectoryOn
open Classical Boltzmann.Molecule
open scoped NNReal

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
  (regular : RegularTrajectoryOn epsilon gamma query)
  (tau : PositiveLayerWidth) (localBound : query ≤ tau.1)
  (index : Fin regular.strictPastCollisionCount)

local notation "early" => regular.section15AfterEventRegular index
local notation "earlyBound" => show regular.section15AfterEventQuery index ≤ ((1 : ℕ) : ℝ≥0) * tau.1 from
  by simpa only [Nat.cast_one, one_mul] using (regular.section15AfterEventQuery_lt_query index).le.trans localBound
local notation "times" => fun event : Fin (early).strictPastCollisionOrderedPairs.length =>
  (early).strictPastCollisionTime (Fin.cast (early).strictPastCollisionOrderedPairs_length event)

/-- The exact first-bad component with the original one-based particle
labels, read through the actual component restriction. -/
def section15FirstBadRootComponent : LabeledMolecule :=
  section15WordComponentLabeledMolecule (early).strictPastCollisionOrderedPairs 1 le_rfl tau
    (times) ((early).section15RootPaddingEventTime_bound 1 tau earlyBound)
    (early).section15RootPaddingEventTime_strictMono (regular.strictPastCollisionOrderedPair index).1.1

/-- Complete data equality, not merely equality of particle or rank counts. -/
theorem section15FirstBadRootComponent_data :
    (regular.section15FirstBadRootComponent tau localBound index).data =
      regular.section15FirstBadWordCuttingData 1 le_rfl tau
        (by simpa only [Nat.cast_one, one_mul] using localBound) index := rfl

/-- The original complete component cannot invent an initial link. -/
theorem section15FirstBadRootComponent_noLinks :
    (regular.section15FirstBadRootComponent tau localBound index).data.incidence.linkCount = 0 :=
  section15WordComponentLabeledMolecule_noLinks _ _ _ _ _ _ _ _

/-- The selected genuine event remains an atom of this same component. -/
theorem section15FirstBadRootComponent_nonempty :
    Nonempty (regular.section15FirstBadRootComponent tau localBound index).data.incidence.Atom := by
  let lastEvent : Fin (early).strictPastCollisionOrderedPairs.length :=
    ⟨index.val, by rw [(early).strictPastCollisionOrderedPairs_length,
      regular.section15AfterEventQuery_count index]; omega⟩
  have pair : (early).strictPastCollisionOrderedPairs.get lastEvent =
      regular.strictPastCollisionOrderedPair index := by
    simp only [List.get_eq_getElem]
    change (early).strictPastCollisionOrderedPairs[index.val]'lastEvent.isLt = _
    simp only [regular.section15AfterEventQuery_word index, List.getElem_take]
    exact (regular.strictPastCollisionOrderedPairs_get
      ⟨index.val, by rw [regular.strictPastCollisionOrderedPairs_length]; exact index.isLt⟩).trans
      (congrArg regular.strictPastCollisionOrderedPair (Fin.ext rfl))
  have actual := section15WordComponent_nonempty_of_event (early).strictPastCollisionOrderedPairs
    1 le_rfl tau (times) ((early).section15RootPaddingEventTime_bound 1 tau earlyBound)
    (early).section15RootPaddingEventTime_strictMono lastEvent
  rw [pair] at actual
  exact actual

end Boltzmann.HardSphere.RegularTrajectoryOn

end
