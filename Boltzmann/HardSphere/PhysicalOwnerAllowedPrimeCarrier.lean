module

public import Boltzmann.HardSphere.PhysicalRetainedOwnerRegion
public import Boltzmann.HardSphere.PhysicalRestrictionOriginalAllowed

/-!
# Recomputed physical AL-prime for an exact retained owner region

The molecule below is the canonical restriction of the ORIGINAL base
C-molecule to the exact retained owner region. It is not the retained
O-joined Definition-5.14 component itself. The region excludes discarded
rootless components, including those carrying the neutral `none` tag.

Its actual physical local selection forest is constructed from the original
forest using proved original-F closure and the linked boundary's regularity.
The actual independently chosen local forbidden regime defines its AL-prime.
The physical all-pair decoder identifies that set exactly with the ORIGINAL
AL-prime owner fiber. Both original raw edges and their orientation survive;
external roots remain the surviving original physical labels in `[s]`.

The existing physical split link is an explicit input, not constructed from
a bare equation-(5.29) boundary. Its factor-locality field is unused. No
local dynamics, equation-(5.29) boundary, factor equality, deletion square,
or operator factorization is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics
open Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

@[reducible] private def ownerAllowedComponentFintype (M : LabeledMolecule) :
    Fintype M.data.incidence.MoleculeComponent := Fintype.ofFinite _

@[reducible] private def ownerAllowedPossibleOverlapFintype (M : LabeledMolecule) :
    Fintype (Definition510LabeledPossibleOverlap M) := Fintype.ofFinite _

@[reducible] private def ownerAllowedExternalRootFintype (M : LabeledMolecule) (s : ℕ) :
    Fintype (Definition510ExternalRootLine M s) := Fintype.ofFinite _

@[reducible] private def ownerAllowedComponentDecidableEq (M : LabeledMolecule) :
    DecidableEq M.data.incidence.MoleculeComponent := Classical.decEq _

attribute [local instance] ownerAllowedComponentFintype ownerAllowedPossibleOverlapFintype
  ownerAllowedExternalRootFintype ownerAllowedComponentDecidableEq

namespace Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

variable {N ell s d : ℕ} {parameters : Definition57Parameters}
  {s_le_N : s ≤ N} {epsilon : ℝ} {tau : PositiveLayerWidth}
  {split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N}
  {regular : Definition57PhysicalExactIsFRepresentative parameters ell s
    split.realization.retainedWithExternalRoots}
  (link : Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink
    (d := d) split regular epsilon tau)
  (Hprev : Finset ℕ)
  (part : Option (Definition514SingleRoot link.realization.retainedExactFAtRoot Hprev))

local notation "Base" => definition510Equation525PhysicalUnderlyingBase (Sigma.fst split.source)
local notation "Forest" => Sigma.fst (Sigma.snd split.source)
local notation "Region" => link.retainedOwnerBaseRegion Hprev part
local notation "OriginalAllowed" =>
  definition510PenroseAllowedPrime Base s_le_N parameters.Lambda split.two_le_Lambda Forest
local notation "OriginalIndex" =>
  Definition510AllowedPrimeIndex Base s_le_N parameters.Lambda split.two_le_Lambda Forest

/-- Canonical physical C-molecule on the exact original base region, with
the inherited labels, not a compressed labeling of the retained slot. -/
abbrev physicalOwnerBaseMolecule : LabeledMolecule :=
  canonicalComponentRestrictionLabeledMolecule (definition510BaseLabeledMolecule Base) Region

private def physicalOwnerBaseRestriction :
    ComponentRestrictionRealization (Base).1.data
      (link.physicalOwnerBaseMolecule Hprev part).data Region :=
  canonicalComponentRestrictionRealization (definition510BaseLabeledMolecule Base).wellFormed
    Region

private theorem physicalOwnerBaseRestriction_labels
    (line : ComponentRestrictionLine (Base).1.data
      (Base).1.wellFormed.lineEndWellFormed Region) :
    (link.physicalOwnerBaseMolecule Hprev part).labels
        ((link.physicalOwnerBaseRestriction Hprev part).lineEquiv line) =
      definition510BaseLineLabeling Base line.1 :=
  componentRestrictionLabeling_naming (definition510BaseLabeledMolecule Base) Region line

/-- The actual local forest is constructed, not supplied as an additional
selection-range or alignment hypothesis. -/
def physicalOwnerSelectionForest :
    letI : Fintype (link.physicalOwnerBaseMolecule Hprev part).data.incidence.MoleculeComponent :=
      Fintype.ofFinite _
    letI : Fintype (Definition510LabeledPossibleOverlap
      (link.physicalOwnerBaseMolecule Hprev part)) := Fintype.ofFinite _
    letI : Fintype (Definition510ExternalRootLine
      (link.physicalOwnerBaseMolecule Hprev part) s) := Fintype.ofFinite _
    letI : DecidableEq (link.physicalOwnerBaseMolecule Hprev part).data.incidence.MoleculeComponent :=
      Classical.decEq _
    letI := definition510LabeledPossibleOverlapLinearOrder
      (link.physicalOwnerBaseMolecule Hprev part)
    letI := definition510ExternalRootLineLinearOrder
      (link.physicalOwnerBaseMolecule Hprev part) s
    (definition510LabeledRootedTruncatedPenroseData
      (link.physicalOwnerBaseMolecule Hprev part) s).SelectionForest
        parameters.Lambda Finset.univ := by
  letI : Fintype (link.physicalOwnerBaseMolecule Hprev part).data.incidence.MoleculeComponent :=
    Fintype.ofFinite _
  letI : Fintype (Definition510LabeledPossibleOverlap
    (link.physicalOwnerBaseMolecule Hprev part)) := Fintype.ofFinite _
  letI : Fintype (Definition510ExternalRootLine
    (link.physicalOwnerBaseMolecule Hprev part) s) := Fintype.ofFinite _
  letI : DecidableEq (link.physicalOwnerBaseMolecule Hprev part).data.incidence.MoleculeComponent :=
    Classical.decEq _
  letI := definition510LabeledPossibleOverlapLinearOrder
    (link.physicalOwnerBaseMolecule Hprev part)
  letI := definition510ExternalRootLineLinearOrder
    (link.physicalOwnerBaseMolecule Hprev part) s
  exact definition510RestrictionPhysicalInducedSelectionForest
    (base := Base) (target := link.physicalOwnerBaseMolecule Hprev part)
    (selected := Region) (link.physicalOwnerBaseRestriction Hprev part)
    (link.physicalOwnerBaseRestriction_labels Hprev part) s_le_N parameters.Lambda
    split.two_le_Lambda Forest (link.retainedOwnerBaseRegion_closed Hprev part)
    link.realization.regular

/-- The physical local AL-prime uses its own actual selected-forest regime. -/
def physicalOwnerAllowedPrime :
    Finset (Definition510LabeledPossibleOverlap (link.physicalOwnerBaseMolecule Hprev part)) := by
  letI : Fintype (link.physicalOwnerBaseMolecule Hprev part).data.incidence.MoleculeComponent :=
    Fintype.ofFinite _
  letI : Fintype (Definition510LabeledPossibleOverlap
    (link.physicalOwnerBaseMolecule Hprev part)) := Fintype.ofFinite _
  letI : Fintype (Definition510ExternalRootLine
    (link.physicalOwnerBaseMolecule Hprev part) s) := Fintype.ofFinite _
  letI : DecidableEq (link.physicalOwnerBaseMolecule Hprev part).data.incidence.MoleculeComponent :=
    Classical.decEq _
  letI := definition510LabeledPossibleOverlapLinearOrder
    (link.physicalOwnerBaseMolecule Hprev part)
  letI := definition510ExternalRootLineLinearOrder
    (link.physicalOwnerBaseMolecule Hprev part) s
  let data := definition510LabeledRootedTruncatedPenroseData
    (link.physicalOwnerBaseMolecule Hprev part) s
  let localF := link.physicalOwnerSelectionForest Hprev part
  exact penroseAllowedPrime Finset.univ localF.1
    (data.forbiddenSet Finset.univ
      (data.selectionForestRegime parameters.Lambda Finset.univ split.two_le_Lambda localF))
    (data.discardedInternalEdges Finset.univ localF.1)

/-- Decode every physical possible pair to its exact original pair. The
internal-endpoint certificate is forgotten, but neither raw edge is changed. -/
def physicalOwnerPairEmbedding :
    Definition510LabeledPossibleOverlap (link.physicalOwnerBaseMolecule Hprev part) ↪
      Definition510PossibleOverlap Base :=
  (definition510RestrictionPossibleOverlapEquivInduced
    (base := Base) (target := link.physicalOwnerBaseMolecule Hprev part)
    (selected := Region) (link.physicalOwnerBaseRestriction Hprev part)
    (link.physicalOwnerBaseRestriction_labels Hprev part)).toEmbedding.trans
      (Function.Embedding.subtype fun overlap : Definition510PossibleOverlap Base =>
        ∀ component ∈ (definition510PossibleOverlapGraph Base).endpoints overlap,
          component ∈ Region)

/-- Both oriented raw edges are the actual canonical restriction decoders. -/
theorem physicalOwnerPairEmbedding_raw_pair
    (overlap : Definition510LabeledPossibleOverlap
      (link.physicalOwnerBaseMolecule Hprev part)) :
    (link.physicalOwnerPairEmbedding Hprev part overlap).1.1 =
      (((canonicalComponentRestrictionRealization
          (definition510BaseLabeledMolecule Base).wellFormed Region).edgeEquiv.symm
            overlap.1.1.1).1,
        ((canonicalComponentRestrictionRealization
          (definition510BaseLabeledMolecule Base).wellFormed Region).edgeEquiv.symm
            overlap.1.1.2).1) := rfl

/-- Recomputed physical local AL-prime maps onto EXACTLY the original
AL-prime owner fiber, with no local forest or forbidden-set premise. -/
theorem physicalOwnerAllowedPrime_map :
    (link.physicalOwnerAllowedPrime Hprev part).map
        (link.physicalOwnerPairEmbedding Hprev part) =
      ((Finset.univ : Finset OriginalIndex).filter fun index =>
        link.realization.allowedPrimeComponentPart Hprev index = part).map
          (Function.Embedding.subtype fun overlap : Definition510PossibleOverlap Base =>
            overlap ∈ OriginalAllowed) := by
  classical
  have physical := definition510RestrictionPhysicalInducedAllowedPrime_map
    (base := Base) (target := link.physicalOwnerBaseMolecule Hprev part)
    (selected := Region) (link.physicalOwnerBaseRestriction Hprev part)
    (link.physicalOwnerBaseRestriction_labels Hprev part) s_le_N parameters.Lambda
    split.two_le_Lambda Forest (link.retainedOwnerBaseRegion_closed Hprev part)
    link.realization.regular
  calc
    (link.physicalOwnerAllowedPrime Hprev part).map
        (link.physicalOwnerPairEmbedding Hprev part) =
        (OriginalAllowed).filter (fun overlap =>
          ∀ component ∈ (definition510PossibleOverlapGraph Base).endpoints overlap,
            component ∈ Region) := physical
    _ = _ := by
      ext overlap
      constructor
      · intro member
        obtain ⟨allowed, internal⟩ := Finset.mem_filter.mp member
        let index : OriginalIndex := ⟨overlap, allowed⟩
        have owner : link.realization.allowedPrimeComponentPart Hprev index = part :=
          (link.allowedPrime_internal_retainedOwnerBaseRegion_iff Hprev part index).mp internal
        exact Finset.mem_map.mpr ⟨index, Finset.mem_filter.mpr ⟨Finset.mem_univ _, owner⟩, rfl⟩
      · intro member
        obtain ⟨index, indexMember, indexEqual⟩ := Finset.mem_map.mp member
        have owner := (Finset.mem_filter.mp indexMember).2
        have internal :=
          (link.allowedPrime_internal_retainedOwnerBaseRegion_iff Hprev part index).mpr owner
        change index.1 = overlap at indexEqual
        rw [← indexEqual]
        exact Finset.mem_filter.mpr ⟨index.2, internal⟩

/-- Exact element-level membership: the original owner-fiber witness has
the literal decoded pair, not merely the same component endpoints. -/
theorem mem_physicalOwnerAllowedPrime_iff
    (overlap : Definition510LabeledPossibleOverlap
      (link.physicalOwnerBaseMolecule Hprev part)) :
    overlap ∈ link.physicalOwnerAllowedPrime Hprev part ↔
      ∃ index : OriginalIndex,
        link.realization.allowedPrimeComponentPart Hprev index = part ∧
          index.1 = link.physicalOwnerPairEmbedding Hprev part overlap := by
  classical
  constructor
  · intro member
    have mapped : link.physicalOwnerPairEmbedding Hprev part overlap ∈
        (link.physicalOwnerAllowedPrime Hprev part).map
          (link.physicalOwnerPairEmbedding Hprev part) :=
      Finset.mem_map.mpr ⟨overlap, member, rfl⟩
    rw [link.physicalOwnerAllowedPrime_map Hprev part] at mapped
    obtain ⟨index, indexMember, indexEqual⟩ := Finset.mem_map.mp mapped
    exact ⟨index, (Finset.mem_filter.mp indexMember).2, indexEqual⟩
  · rintro ⟨index, owner, indexEqual⟩
    have mapped : link.physicalOwnerPairEmbedding Hprev part overlap ∈
        ((Finset.univ : Finset OriginalIndex).filter fun index =>
          link.realization.allowedPrimeComponentPart Hprev index = part).map
            (Function.Embedding.subtype fun overlap : Definition510PossibleOverlap Base =>
              overlap ∈ OriginalAllowed) :=
      Finset.mem_map.mpr
        ⟨index, Finset.mem_filter.mpr ⟨Finset.mem_univ _, owner⟩, indexEqual⟩
    rw [← link.physicalOwnerAllowedPrime_map Hprev part] at mapped
    obtain ⟨localPair, localMember, pairEqual⟩ := Finset.mem_map.mp mapped
    have equal := (link.physicalOwnerPairEmbedding Hprev part).injective pairEqual
    exact equal ▸ localMember

end Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

end

end Boltzmann.HardSphere
