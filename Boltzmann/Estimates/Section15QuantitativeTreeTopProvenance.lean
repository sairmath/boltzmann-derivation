module

public import Boltzmann.Estimates.Section15QuantitativeTreeTopEmbedding
public import Boltzmann.Molecule.Section15RootPaddingTimeActual
public import Boltzmann.Molecule.Cutting.Section15BadPrefixAfterEvent
public import Boltzmann.Molecule.Section15ComponentQualification
public import Boltzmann.Molecule.Section15NativeAtomComponent

/-!
# Section 15 trees: the same-E core provenance of the top (tree file 4c)

Source: arXiv:2408.07818v3, the first-bad component of (5.96)--(5.97)
(printed pages 59--60: the selected collision component of the actual event
word, placed in one layer with genuine empty root spectators) and printed
page 178 ("first cut `Mℓ` as free, then cut it using Proposition 15.1").

FRONT's `originalExtendedTopProvenance` records, for the one-layer top
representative `Mtop` of a class, an original extended-dynamics certificate,
a regular history, a first-bad index, and an isomorphism of the actual root
padding of the first-bad core (`section15ActualRootPadding` of the
after-event history, at width one layer, output layer `ℓ`) with `Mtop`.  The
top-piece readback identifies the temporal top-layer cut of the class with
`Mtop` (`TopPieceReadback`).  This module unpads and reads back:

* the first-bad core embeds in its padding (`section15RootPaddingEmbedding`:
  the spectators carry no atom and no port), the padding is `Mtop`, and
  `Mtop` is the temporal top cut of the class, so the core embeds in that
  cut; its edges all carry ports (one native component with atoms, no empty
  end), hence it is a top embedding and matches `N₂` of the class
  (`TopEmbedding.ofLayerCut`, `TopEmbedding.toMatch`);
* the core lives in the single layer `1` of its word and `N₂` in the top
  layer `ℓ_hi` of the class, so every atom layer shifts by `ℓ_hi − 1`.

The result is `TopCoreProvenance` for the class (`topCoreProvenance_of_padding`):
the same certificate, the after-event history and its genuine noncollision
query, the actual component of the bad particle, the core match and the
layer shift.  Only atoms, ports, edges, kinds, forms and sides are matched;
no particle-line or initial-link correspondence is asserted or derived.

Nonclaims: the readback isomorphism and FRONT's padding isomorphism are
inputs here; nothing about Proposition 15.1 or 6.3 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTree

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- **The top-piece readback**: the temporal cut of the top layer of the class
(with its empty root lines) is isomorphic, as molecule data, to the one-layer
top representative `Mtop`. -/
def TopPieceReadback (source : InitialGainMolecule) (Mtop : LabeledMolecule) : Prop :=
  Nonempty (MoleculeDataIso (LayerCutTop.cut source.molecule.data source.molecule.wellFormed)
    Mtop.data)

/-- In the branch `Γ < ρ(Mℓ)` the top layer has an atom: the recollision number
of the empty atom set is `0`. -/
theorem topAtoms_nonempty_of_large {Gamma : ℕ} {source : InitialGainMolecule}
    (large : TopRecollisionLarge Gamma source) :
    (TopMolecule.topAtoms source.molecule.data).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hzero : source.molecule.data.incidence.recollisionNumber
      source.molecule.wellFormed.bondOrientation
      (source.molecule.data.layers.atomsAt source.molecule.data.layers.bounds.top) = 0 := by
    change source.molecule.data.incidence.recollisionNumber
      source.molecule.wellFormed.bondOrientation (TopMolecule.topAtoms source.molecule.data) = 0
    rw [hempty]
    simp [RawIncidence.recollisionNumber, RawIncidence.bondNumberWithin,
      RawIncidence.bondsWithin, RawIncidence.toy_bondComponentNumber_empty]
  have hlt : (Gamma : ℤ) < _ := large
  rw [hzero] at hlt
  omega

section Provenance

variable {d N : ℕ} {epsilon : ℝ} {current : Boltzmann.Configuration d N}
  (certificate : ExtendedDynamicsCertificate epsilon current) {query : ℝ≥0}
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
  (tau : PositiveLayerWidth) (localBound : query ≤ tau.1)
  (index : Fin regular.strictPastCollisionCount)

include localBound in
/-- The after-event query lies in the first layer of width `τ`. -/
theorem afterEventBound :
    regular.section15AfterEventQuery index ≤ ((1 : ℕ) : ℝ≥0) * tau.1 := by
  simpa only [Nat.cast_one, one_mul] using
    (regular.section15AfterEventQuery_lt_query index).le.trans localBound

/-- **The labeled first-bad core**: the actual complete component of the bad
particle in the after-event event word, in its single layer. -/
abbrev firstBadCore : LabeledMolecule :=
  section15WordComponentLabeledMolecule
    (regular.section15AfterEventRegular index).strictPastCollisionOrderedPairs 1 le_rfl tau
    (fun event => (regular.section15AfterEventRegular index).strictPastCollisionTime
      (Fin.cast (regular.section15AfterEventRegular index).strictPastCollisionOrderedPairs_length
        event))
    ((regular.section15AfterEventRegular index).section15RootPaddingEventTime_bound 1 tau
      (afterEventBound certificate regular tau localBound index))
    (regular.section15AfterEventRegular index).section15RootPaddingEventTime_strictMono
    (regular.strictPastCollisionOrderedPair index).1.1

theorem firstBadCore_noLinks :
    (firstBadCore certificate regular tau localBound index).data.incidence.linkCount = 0 :=
  section15WordComponentLabeledMolecule_noLinks _ _ _ _ _ _ _ _

/-- **The core provenance from the padded first-bad core and the top-piece
readback.** -/
theorem topCoreProvenance_of_padding {source : InitialGainMolecule} (outputLayer s : ℕ)
    (Mtop : LabeledMolecule)
    (padding : LabeledMoleculeIso
      ((regular.section15AfterEventRegular index).section15ActualRootPadding 1 le_rfl tau
        (afterEventBound certificate regular tau localBound index)
        (regular.strictPastCollisionOrderedPair index).1.1 outputLayer s) Mtop)
    (readback : MoleculeDataIso (LayerCutTop.cut source.molecule.data source.molecule.wellFormed)
      Mtop.data)
    (lowest : 1 ≤ source.molecule.data.layers.bounds.ellLo)
    (hT : (TopMolecule.topAtoms source.molecule.data).Nonempty) :
    Nonempty (TopCoreProvenance source d epsilon) := by
  -- the core inside the class top cut
  let core := firstBadCore certificate regular tau localBound index
  let μ : IncidenceEmbedding core.data.incidence
      (LayerCutTop.cut source.molecule.data source.molecule.wellFormed).incidence :=
    ((section15RootPaddingEmbedding core outputLayer (paperParticleLabelSet s)
      (firstBadCore_noLinks certificate regular tau localBound index)).transIso
        padding.dataIso.incidenceIso).transIso readback.symm.incidenceIso
  -- the core has an atom, one component, hence no empty end
  have hatom : Nonempty core.data.incidence.Atom := by
    obtain ⟨x, hx⟩ := hT
    exact ⟨μ.atomEquiv.symm ((LayerCutTop.atomDecode source.molecule.data
      source.molecule.wellFormed).symm ⟨x, hx⟩)⟩
  obtain ⟨atom⟩ := hatom
  have hnoEmpty : core.data.incidence.emptyEndEdges = ∅ :=
    core.data.incidence.section15_native_connected_no_empty core.wellFormed.linePathWellFormed
      core.wellFormed.atomsHaveTwoBottomPorts (ComponentRestrictionConstruction.section15Component_singleton_native _ _) atom
  let E : TopEmbedding core.data.incidence source.molecule.data :=
    TopEmbedding.ofLayerCut source.molecule.wellFormed μ
      (exists_port_of_noEmpty core.wellFormed.linePathWellFormed hnoEmpty)
  have hhi : 1 ≤ source.molecule.data.layers.bounds.ellHi :=
    lowest.trans source.molecule.data.layers.bounds.nonempty
  refine ⟨{
    N := N
    initial := current
    certificate := certificate
    query := regular.section15AfterEventQuery index
    regular := regular.section15AfterEventRegular index
    ell := 1
    ellPositive := le_rfl
    tau := tau
    queryBound := afterEventBound certificate regular tau localBound index
    noTerminal := regular.section15AfterEventQuery_noCollision index
    component := RawIncidence.moleculeComponentOfLine _
      (MoleculeData.WellFormed.lineEndWellFormed
        ((regular.section15AfterEventRegular index).strictPastCollisionWordMoleculeData_wellFormed
          1 le_rfl tau (afterEventBound certificate regular tau localBound index)))
      (physicalCollisionWordLineEquivIdentity
        (regular.section15AfterEventRegular index).strictPastCollisionOrderedPairs
        (regular.strictPastCollisionOrderedPair index).1.1)
    coreMatch := E.toMatch source.molecule.wellFormed
    layerShift := source.molecule.data.layers.bounds.ellHi - 1
    atomLayer_shift := ?_ }⟩
  intro a
  have htop : (E.atomEquiv a).1 ∈ TopMolecule.topAtoms source.molecule.data := (E.atomEquiv a).2
  have hlayer := (TopMolecule.mem_top_iff source.molecule.data.layers _).mp htop
  have hcore := Finset.mem_Icc.mp (core.data.layers.atomLayer a).2
  change 1 ≤ _ ∧ _ ≤ 1 at hcore
  change (source.molecule.data.layers.atomLayer (TopMolecule.atomEquiv source.molecule.data
    source.molecule.wellFormed ((E.toMatch source.molecule.wellFormed).atomEquiv a)).1).1 =
      (core.data.layers.atomLayer a).1 + (source.molecule.data.layers.bounds.ellHi - 1)
  rw [TopEmbedding.toMatch_atomEquiv, hlayer]
  omega

end Provenance

end
end Boltzmann.Estimates.Section15QuantitativeTree
