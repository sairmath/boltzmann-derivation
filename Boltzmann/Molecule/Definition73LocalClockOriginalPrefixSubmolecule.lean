module

public import Boltzmann.Molecule.Definition73OriginalTargetPrefixSubmolecule
public import Boltzmann.Molecule.Definition73LocalClockRebaseDomain

/-!
# Original-ambient strict-prefix realization in its genuine local clock

Locked source: Definitions 3.17 / Footnote 6, 3.22, and 8.1(3), together
with Definition 7.3(3) and Remark 7.4(1), arXiv:2408.07818v3.
An explicit SAME-incidence layer rebase puts the supplied molecule at
lowest layer one. The WHOLE original domain is transported by the actual
simultaneous inverse phase/time clock change. We then construct the actual
word's incidence certificate using the already proved exact prefix maps,
and restore the ORIGINAL ambient molecule through all three induced-form
constructors. No original atom, edge, port, line or link is renamed.

The selected original atoms have original time - origin < query, equivalently
original time < query + origin. Original fullness stays explicit. Initial
links and target empty lines remain outside this existing incidence-only
certificate, not erased to assert a RawIncidenceIso. The literal original
clock and locally shifted clipped layer are read on the same selected atom.
No prescribed-oracle acceptance, zero-layer semantics, terminal-germ
invariance or identification of minus and plus density readings is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Boltzmann.HardSphere Classical
open scoped NNReal

noncomputable section

/-- Restore only the original ambient index, retaining all literal maps.
The induced-form predicate is transported by its actual three constructors. -/
private def restoreOriginalAmbient
    {ambient actual : MoleculeData} {selected : AtomSubmolecule ambient}
    (hWF : ambient.WellFormed)
    (realization : AtomSubmoleculeRealization ambient.definition73LocalClockRebase actual selected) :
    AtomSubmoleculeRealization ambient actual selected where
  ambientWellFormed := hWF
  targetWellFormed := realization.targetWellFormed
  atomEquiv := realization.atomEquiv
  edgeEquiv := realization.edgeEquiv
  portEquiv := realization.portEquiv
  lineSource := realization.lineSource
  atomKind_map := realization.atomKind_map
  edgeForm_map := by
    intro edge
    suffices ∀ form, AtomSubmoleculeInducedEdgeForm ambient.definition73LocalClockRebase
        selected edge.1 form → AtomSubmoleculeInducedEdgeForm ambient selected edge.1 form from
      this _ (realization.edgeForm_map edge)
    intro form induced
    cases induced with
    | internalBond internal => exact .internalBond internal
    | crossingBond crossing => exact .crossingBond crossing
    | inheritedEnd notBond meets => exact .inheritedEnd notBond meets
  portEdge_map := realization.portEdge_map
  portAtom_map := realization.portAtom_map
  portSide_map := realization.portSide_map
  lineOfEdge_map := realization.lineOfEdge_map
  serialAt_map_iff := realization.serialAt_map_iff

variable {target : MoleculeData} {d : ℕ}
    (hWF : target.WellFormed) (hC : target.IsCMolecule)
    (labels : NormalizedLineLabeling target.incidence)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau)
    (hinjective : Function.Injective state.2) (query : ℝ≥0)

local notation "Origin" =>
  (((LayerBounds.ellLo (LayerData.bounds (MoleculeData.layers target)) : ℝ) - 1) *
    ((Subtype.val tau : ℝ≥0) : ℝ))
local notation "Shifted" => MeasurableEquiv.symm
  (definition73AllEdgeClockOriginMeasurableEquiv Origin) state
local notation "Rebased" => MoleculeData.definition73LocalClockRebase target
local notation "Selected" => Finset.univ.filter
  (fun atom : target.incidence.Atom => Prod.snd state atom - Origin < (query : ℝ))
local notation "Regular" =>
  RawIncidence.LinePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_clockOrigin_symm
    (MoleculeData.WellFormed.linePathWellFormed hWF) labels presentations hepsilon state hregular
      (And.right hD) hinjective Origin query

include hregular in
private theorem shiftedRegular :
    ∀ atom, Shifted ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
  intro atom
  apply ((presentations atom).definition73RegularContactStateSet_clockOrigin_iff
    epsilon Origin Shifted).mp
  simpa only [MeasurableEquiv.apply_symm_apply] using hregular atom

include hinjective in
private theorem shiftedInjective : Function.Injective (Prod.snd Shifted) := by
  intro first second equal
  apply hinjective
  change state.2 first - Origin = state.2 second - Origin at equal
  exact sub_left_injective equal

/-- Construct the genuine original-ambient incidence certificate for the
actual inverse-clock word, with no lowest-layer-one assumption. -/
def definition73LocalClockOriginalPrefixSubmoleculeRealization
    (hfull : target.IsFull) (prescribedEll : ℕ) (positive : 1 ≤ prescribedEll) :
    AtomSubmoleculeRealization target
      ((Regular).strictPastCollisionWordPrescribedMoleculeData prescribedEll positive tau)
      Selected := by
  exact restoreOriginalAmbient hWF
    (definition73OriginalTargetPrefixSubmoleculeRealization
      (target.definition73LocalClockRebase_wellFormed hWF) hC rfl labels presentations tau
      hepsilon Shifted (shiftedRegular presentations tau state hregular)
      ((definition73AllEdgeClockOrigin_symm_mem_localClockRebaseDomain_iff target tau state).mpr hD)
      (shiftedInjective tau state hinjective) query hfull prescribedEll positive)

/-- Read the original absolute event time at the SAME selected original
atom; the word clock is the actual local clock, not a coerced absolute one. -/
theorem definition73LocalClockOriginalPrefixSubmoleculeRealization_time
    (hfull : target.IsFull) (prescribedEll : ℕ) (positive : 1 ≤ prescribedEll)
    (atom : RetainedSubmoleculeAtom target Selected) :
    state.2 atom.1 =
      ((Regular).strictPastCollisionWordAtomTime
        ((definition73LocalClockOriginalPrefixSubmoleculeRealization hWF hC labels
          presentations tau hepsilon state hregular hD hinjective query hfull prescribedEll
            positive).atomEquiv atom) : ℝ) + Origin := by
  let localWF := target.definition73LocalClockRebase_wellFormed hWF
  have localD :=
    (definition73AllEdgeClockOrigin_symm_mem_localClockRebaseDomain_iff target tau state).mpr hD
  let localRegular := shiftedRegular presentations tau state hregular
  let localInjective := shiftedInjective tau state hinjective
  let realization := definition73OriginalTargetPrefixSubmoleculeRealization
    localWF hC rfl labels presentations tau hepsilon Shifted localRegular localD localInjective
      query hfull prescribedEll positive
  have clock := definition73OriginalTargetPrefixAtomEquiv_time localWF hC rfl labels
    presentations tau hepsilon Shifted localRegular localD localInjective query
      (realization.atomEquiv atom)
  rw [definition73OriginalTargetPrefixSubmoleculeRealization_atom localWF hC rfl labels
    presentations tau hepsilon Shifted localRegular localD localInjective query hfull
      prescribedEll positive] at clock
  change state.2 atom.1 - Origin = _ at clock
  exact sub_eq_iff_eq_add.mp clock

/-- The actual local candidate layer clips the SAME original physical
layer only after its explicit local-clock index translation. -/
theorem definition73LocalClockOriginalPrefixSubmoleculeRealization_clippedLayer
    (hfull : target.IsFull) (prescribedEll : ℕ) (positive : 1 ≤ prescribedEll)
    (band : InPrescribedLayerBand prescribedEll tau.1 query)
    (atom : RetainedSubmoleculeAtom target Selected) :
    (((Regular).strictPastCollisionWordPrescribedMoleculeData prescribedEll positive tau).layers.atomLayer
      ((definition73LocalClockOriginalPrefixSubmoleculeRealization hWF hC labels presentations
        tau hepsilon state hregular hD hinjective query hfull prescribedEll positive).atomEquiv atom)).1 =
      min prescribedEll ((target.layers.atomLayer atom.1).1 - target.layers.bounds.ellLo + 1) := by
  let localWF := target.definition73LocalClockRebase_wellFormed hWF
  have localD :=
    (definition73AllEdgeClockOrigin_symm_mem_localClockRebaseDomain_iff target tau state).mpr hD
  let localRegular := shiftedRegular presentations tau state hregular
  let localInjective := shiftedInjective tau state hinjective
  let realization := definition73OriginalTargetPrefixSubmoleculeRealization
    localWF hC rfl labels presentations tau hepsilon Shifted localRegular localD localInjective
      query hfull prescribedEll positive
  have layer := definition73OriginalTargetPrefixAtomEquiv_clippedLayer localWF hC rfl labels
    presentations tau hepsilon Shifted localRegular localD localInjective query prescribedEll positive
      band (realization.atomEquiv atom)
  rw [definition73OriginalTargetPrefixSubmoleculeRealization_atom localWF hC rfl labels
    presentations tau hepsilon Shifted localRegular localD localInjective query hfull
      prescribedEll positive] at layer
  exact layer

end

end Boltzmann.Molecule.MoleculeData.WellFormed
