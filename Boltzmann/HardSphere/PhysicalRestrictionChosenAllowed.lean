module

public import Boltzmann.HardSphere.PhysicalRestrictionSelection
public import Boltzmann.Combinatorics.RootedPenroseCarrierChosenRegime

/-!
# Actual chosen forbidden regimes and AL-prime for physical restrictions

Locked source: COMPLETE Definition 5.7 and Proposition 5.10, printed
pages 41--47. The local physical data, its selection range and its chosen
selectionForestRegime already exist independently of the generic induced
data. Both regimes below are the actual independently chosen regimes, not
a target regime replaced by the transported source as a definition.

The SAME physical CarrierIso and actual physical SelectionForest equivalence
are used throughout. Actual regime uniqueness proves agreement after the
literal forest-value map. In particular no generic SelectionForest subtype
with a different finite-set decidable-equality implementation is substituted
for the actual physical subtype. AL-prime membership is compared through
the existing forbidden and discarded sets, preserving both original raw
edges of each possible pair. All instance attributes in this file are local.

The ambient local E is arbitrary. The canonical consumer adds no alignment,
closure, regularity, order or root-coverage premise; 2 <= Lambda is the
existing requirement of the chosen-regime construction. These results
compare the SAME restricted problem in two presentations. They do not
restrict the full original algorithm's output, assert general Case-2
deletion locality, or prove physical factor/multiplier/operator naturality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

@[reducible] private def physicalChosenComponentFintype (M : LabeledMolecule) :
    Fintype M.data.incidence.MoleculeComponent := Fintype.ofFinite _

@[reducible] private def physicalChosenPossibleOverlapFintype (M : LabeledMolecule) :
    Fintype (Definition510LabeledPossibleOverlap M) := Fintype.ofFinite _

@[reducible] private def physicalChosenExternalRootLineFintype
    (M : LabeledMolecule) (s : ℕ) :
    Fintype (Definition510ExternalRootLine M s) := Fintype.ofFinite _

@[reducible] private def physicalChosenComponentDecidableEq (M : LabeledMolecule) :
    DecidableEq M.data.incidence.MoleculeComponent := Classical.decEq _

attribute [local instance] physicalChosenComponentFintype
  physicalChosenPossibleOverlapFintype physicalChosenExternalRootLineFintype
  physicalChosenComponentDecidableEq

variable {N ell s : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
    {target : LabeledMolecule}
    {selected : Finset base.1.data.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization base.1.data target.data selected)
    (labels : ∀ line, target.labels (restriction.lineEquiv line) =
      definition510BaseLineLabeling base line.1)

/-- The two actual chosen regimes agree by uniqueness for the SAME mapped
forest; no agreement of their independently chosen range witnesses is assumed. -/
theorem definition510RestrictionPhysicalSelectionForestRegime_eq_map
    (s_le_N : s ≤ N) (Lambda : ℕ)
    (E : Finset (Definition510LabeledPossibleOverlap target)) (two_le : 2 ≤ Lambda)
    (F : letI := definition510LabeledPossibleOverlapLinearOrder target
      letI := definition510ExternalRootLineLinearOrder target s
      (definition510LabeledRootedTruncatedPenroseData target s).SelectionForest Lambda E) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    let localData := definition510LabeledRootedTruncatedPenroseData target s
    let inducedData := (definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected
    let iso := definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
    let mappedF := definition510RestrictionPhysicalSelectionForestEquiv restriction labels
      s_le_N Lambda E F
    inducedData.selectionForestRegime Lambda (iso.mapEdges E) two_le mappedF =
      iso.mapForbiddenRegime (localData.selectionForestRegime Lambda E two_le F) := by
  letI := definition510LabeledPossibleOverlapLinearOrder target
  letI := definition510ExternalRootLineLinearOrder target s
  let localData := definition510LabeledRootedTruncatedPenroseData target s
  let inducedData := (definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected
  let iso := definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
  let mappedF := definition510RestrictionPhysicalSelectionForestEquiv restriction labels
    s_le_N Lambda E F
  exact inducedData.forbiddenRegime_unique
    (inducedData.selectionForestRegime Lambda (iso.mapEdges E) two_le mappedF)
    (iso.mapForbiddenRegime (localData.selectionForestRegime Lambda E two_le F))

/-- The independently recomputed forbidden sets at the actual physical
forest and its actual induced image have the exact same pair map. -/
theorem definition510RestrictionPhysicalChosenForbidden_eq_map
    (s_le_N : s ≤ N) (Lambda : ℕ)
    (E : Finset (Definition510LabeledPossibleOverlap target)) (two_le : 2 ≤ Lambda)
    (F : letI := definition510LabeledPossibleOverlapLinearOrder target
      letI := definition510ExternalRootLineLinearOrder target s
      (definition510LabeledRootedTruncatedPenroseData target s).SelectionForest Lambda E) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    let localData := definition510LabeledRootedTruncatedPenroseData target s
    let inducedData := (definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected
    let iso := definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
    let mappedF := definition510RestrictionPhysicalSelectionForestEquiv restriction labels
      s_le_N Lambda E F
    inducedData.forbiddenSet (iso.mapEdges E)
        (inducedData.selectionForestRegime Lambda (iso.mapEdges E) two_le mappedF) =
      iso.mapEdges (localData.forbiddenSet E
        (localData.selectionForestRegime Lambda E two_le F)) := by
  letI := definition510LabeledPossibleOverlapLinearOrder target
  letI := definition510ExternalRootLineLinearOrder target s
  dsimp only
  rw [definition510RestrictionPhysicalSelectionForestRegime_eq_map
    restriction labels s_le_N Lambda E two_le F]
  exact RootedTruncatedPenroseData.CarrierIso.forbiddenSet_eq_map
    (source := definition510LabeledRootedTruncatedPenroseData target s)
    (target := (definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected)
    (definition510RestrictionPhysicalCarrierIso restriction labels s_le_N) E
    ((definition510LabeledRootedTruncatedPenroseData target s
      ).selectionForestRegime Lambda E two_le F)

/-- Actual AL-prime membership uses the independently chosen target regime
and actual discarded-internal edges, at the literal decoded physical pair. -/
theorem definition510RestrictionPhysicalChosenAllowedPrime_mem_iff
    (s_le_N : s ≤ N) (Lambda : ℕ)
    (E : Finset (Definition510LabeledPossibleOverlap target)) (two_le : 2 ≤ Lambda)
    (F : letI := definition510LabeledPossibleOverlapLinearOrder target
      letI := definition510ExternalRootLineLinearOrder target s
      (definition510LabeledRootedTruncatedPenroseData target s).SelectionForest Lambda E)
    (overlap : Definition510LabeledPossibleOverlap target) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    let localData := definition510LabeledRootedTruncatedPenroseData target s
    let inducedData := (definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected
    let iso := definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
    let mappedF := definition510RestrictionPhysicalSelectionForestEquiv restriction labels
      s_le_N Lambda E F
    definition510RestrictionPossibleOverlapEquivInduced restriction labels overlap ∈
        penroseAllowedPrime (iso.mapEdges E) mappedF.1
          (inducedData.forbiddenSet (iso.mapEdges E)
            (inducedData.selectionForestRegime Lambda (iso.mapEdges E) two_le mappedF))
          (inducedData.discardedInternalEdges (iso.mapEdges E) mappedF.1) ↔
      overlap ∈ penroseAllowedPrime E F.1
        (localData.forbiddenSet E (localData.selectionForestRegime Lambda E two_le F))
        (localData.discardedInternalEdges E F.1) := by
  letI := definition510LabeledPossibleOverlapLinearOrder target
  letI := definition510ExternalRootLineLinearOrder target s
  let localData := definition510LabeledRootedTruncatedPenroseData target s
  let inducedData := (definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected
  let iso := definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
  let mappedF := definition510RestrictionPhysicalSelectionForestEquiv restriction labels
    s_le_N Lambda E F
  change iso.edgeOrderIso overlap ∈
      penroseAllowedPrime (iso.mapEdges E) (iso.mapEdges F.1)
        (inducedData.forbiddenSet (iso.mapEdges E)
          (inducedData.selectionForestRegime Lambda (iso.mapEdges E) two_le mappedF))
        (inducedData.discardedInternalEdges (iso.mapEdges E) (iso.mapEdges F.1)) ↔
    overlap ∈ penroseAllowedPrime E F.1
      (localData.forbiddenSet E (localData.selectionForestRegime Lambda E two_le F))
      (localData.discardedInternalEdges E F.1)
  have forbidden : inducedData.forbiddenSet (iso.mapEdges E)
      (inducedData.selectionForestRegime Lambda (iso.mapEdges E) two_le mappedF) =
      iso.mapEdges (localData.forbiddenSet E
        (localData.selectionForestRegime Lambda E two_le F)) :=
    definition510RestrictionPhysicalChosenForbidden_eq_map restriction labels
      s_le_N Lambda E two_le F
  have discarded : inducedData.discardedInternalEdges (iso.mapEdges E) (iso.mapEdges F.1) =
      iso.mapEdges (localData.discardedInternalEdges E F.1) :=
    iso.discardedInternalEdges_eq_map E F.1
  rw [forbidden, discarded]
  simp only [penroseAllowedPrime, penroseAllowedSet, Finset.mem_sdiff,
    Finset.mem_union, iso.mem_mapEdges_iff]

/-- The entire actual AL-prime carrier is mapped by the original two-raw-edge
decoder; membership in the target is not defined by this image. -/
theorem definition510RestrictionPhysicalChosenAllowedPrime_eq_map
    (s_le_N : s ≤ N) (Lambda : ℕ)
    (E : Finset (Definition510LabeledPossibleOverlap target)) (two_le : 2 ≤ Lambda)
    (F : letI := definition510LabeledPossibleOverlapLinearOrder target
      letI := definition510ExternalRootLineLinearOrder target s
      (definition510LabeledRootedTruncatedPenroseData target s).SelectionForest Lambda E) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    let localData := definition510LabeledRootedTruncatedPenroseData target s
    let inducedData := (definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected
    let iso := definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
    let mappedF := definition510RestrictionPhysicalSelectionForestEquiv restriction labels
      s_le_N Lambda E F
    penroseAllowedPrime (iso.mapEdges E) mappedF.1
        (inducedData.forbiddenSet (iso.mapEdges E)
          (inducedData.selectionForestRegime Lambda (iso.mapEdges E) two_le mappedF))
        (inducedData.discardedInternalEdges (iso.mapEdges E) mappedF.1) =
      (penroseAllowedPrime E F.1
        (localData.forbiddenSet E (localData.selectionForestRegime Lambda E two_le F))
        (localData.discardedInternalEdges E F.1)).map
          (definition510RestrictionPossibleOverlapEquivInduced restriction labels
            ).toEmbedding := by
  letI := definition510LabeledPossibleOverlapLinearOrder target
  letI := definition510ExternalRootLineLinearOrder target s
  let localData := definition510LabeledRootedTruncatedPenroseData target s
  let inducedData := (definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected
  let iso := definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
  let mappedF := definition510RestrictionPhysicalSelectionForestEquiv restriction labels
    s_le_N Lambda E F
  change penroseAllowedPrime (iso.mapEdges E) mappedF.1
      (inducedData.forbiddenSet (iso.mapEdges E)
        (inducedData.selectionForestRegime Lambda (iso.mapEdges E) two_le mappedF))
      (inducedData.discardedInternalEdges (iso.mapEdges E) mappedF.1) =
    iso.mapEdges (penroseAllowedPrime E F.1
      (localData.forbiddenSet E (localData.selectionForestRegime Lambda E two_le F))
      (localData.discardedInternalEdges E F.1))
  apply Finset.ext
  intro edge
  obtain ⟨overlap, rfl⟩ := iso.edgeOrderIso.surjective edge
  constructor
  · intro member
    exact Finset.mem_map.mpr ⟨overlap,
      (definition510RestrictionPhysicalChosenAllowedPrime_mem_iff restriction labels
        s_le_N Lambda E two_le F overlap).mp member, rfl⟩
  · intro member
    obtain ⟨original, originalMember, same⟩ := Finset.mem_map.mp member
    have samePair : original = overlap := iso.edgeOrderIso.injective same
    subst original
    exact (definition510RestrictionPhysicalChosenAllowedPrime_mem_iff restriction labels
      s_le_N Lambda E two_le F overlap).mpr originalMember

/-- The canonical physical restriction has exact independently chosen
AL-prime transport with no extra premise beyond the existing capacity bound. -/
theorem definition510CanonicalRestrictionPhysicalChosenAllowedPrime_eq_map
    {N ell s : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (selected : Finset base.1.data.incidence.MoleculeComponent)
    (Lambda : ℕ) (two_le : 2 ≤ Lambda) :
    let localM := ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
      (definition510BaseLabeledMolecule base) selected
    letI : Fintype localM.data.incidence.MoleculeComponent := Fintype.ofFinite _
    letI : Fintype (Definition510LabeledPossibleOverlap localM) := Fintype.ofFinite _
    letI : Fintype (Definition510ExternalRootLine localM s) := Fintype.ofFinite _
    letI : DecidableEq localM.data.incidence.MoleculeComponent := Classical.decEq _
    letI := definition510LabeledPossibleOverlapLinearOrder localM
    letI := definition510ExternalRootLineLinearOrder localM s
    let localData := definition510LabeledRootedTruncatedPenroseData localM s
    let inducedData := (definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected
    let iso := definition510CanonicalRestrictionPhysicalCarrierIso base s_le_N selected
    ∀ (E : Finset (Definition510LabeledPossibleOverlap localM))
      (F : localData.SelectionForest Lambda E),
      let mappedF := definition510CanonicalRestrictionPhysicalSelectionForestEquiv
        base s_le_N selected Lambda E F
      penroseAllowedPrime (iso.mapEdges E) mappedF.1
          (inducedData.forbiddenSet (iso.mapEdges E)
            (inducedData.selectionForestRegime Lambda (iso.mapEdges E) two_le mappedF))
          (inducedData.discardedInternalEdges (iso.mapEdges E) mappedF.1) =
        iso.mapEdges (penroseAllowedPrime E F.1
          (localData.forbiddenSet E (localData.selectionForestRegime Lambda E two_le F))
          (localData.discardedInternalEdges E F.1)) := by
  let localM := ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
    (definition510BaseLabeledMolecule base) selected
  letI : Fintype localM.data.incidence.MoleculeComponent := Fintype.ofFinite _
  letI : Fintype (Definition510LabeledPossibleOverlap localM) := Fintype.ofFinite _
  letI : Fintype (Definition510ExternalRootLine localM s) := Fintype.ofFinite _
  letI : DecidableEq localM.data.incidence.MoleculeComponent := Classical.decEq _
  letI := definition510LabeledPossibleOverlapLinearOrder localM
  letI := definition510ExternalRootLineLinearOrder localM s
  let h := ComponentRestrictionConstruction.canonicalRestrictionWellFormed
    (definition510BaseLabeledMolecule base).wellFormed selected
  let realization := ComponentRestrictionConstruction.realizationOfWellFormed
    (definition510BaseLabeledMolecule base).wellFormed selected h
  exact fun (E : Finset (Definition510LabeledPossibleOverlap localM))
      (F : (definition510LabeledRootedTruncatedPenroseData localM s
        ).SelectionForest Lambda E) =>
    definition510RestrictionPhysicalChosenAllowedPrime_eq_map (N := N) (ell := ell) (s := s)
      (base := base) (target := localM) (selected := selected) realization
      (fun line => ComponentRestrictionConstruction.componentRestrictionLabeling_naming
        (definition510BaseLabeledMolecule base) selected line) s_le_N Lambda E two_le F

end

end Boltzmann.HardSphere
