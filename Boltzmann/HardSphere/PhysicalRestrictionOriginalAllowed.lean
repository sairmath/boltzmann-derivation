module

public import Boltzmann.HardSphere.PhysicalRestrictionChosenAllowed
public import Boltzmann.HardSphere.PhysicalRestrictionInducedForest

/-!
# Recomputed physical local AL-prime is original internal AL-prime

Locked source: COMPLETE Definition 5.7 / Proposition 5.10, printed pages
41--47. The original forest belongs to the original full-base selection
range. Under its explicit Case-1 smallness and closure of the retained
region for ORIGINAL forest connectivity, the local physical forest is the
already CONSTRUCTED actual range member, not an additional input premise.

Its own independently chosen selectionForestRegime defines the physical
local AL-prime set. Actual physical carrier transport, equality of the
complete ambient pair sets, exact forest-value transport, and proved regime
uniqueness identify that set with the existing induced Case-1 carrier.
The proved component-closed locality theorem then gives precisely the
original actual AL-prime filtered to internal edges. The composed map
retains both original raw-edge identities and their physical orientation.

The same capacity and sparse surviving external-root labels are retained.
Empty and rootless retained regions are allowed. No general Case-2 deletion
locality, local dynamical factor equality, multiplier or operator identity
is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

/-- Equal literal ambient and forest sets allow any two actual regime
witnesses to be compared, without casting selected-forest range subtypes. -/
private theorem physicalOriginalAllowedPrime_congr
    {Cluster Edge Root : Type*}
    [Fintype Cluster] [Fintype Edge] [Fintype Root]
    [DecidableEq Cluster] [DecidableEq Edge]
    [LinearOrder Edge] [LinearOrder Root]
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {firstE secondE firstF secondF : Finset Edge}
    (ambientEqual : firstE = secondE) (forestEqual : firstF = secondF)
    (first : RootedTruncatedPenroseData.ForbiddenRegime data Lambda firstF)
    (second : RootedTruncatedPenroseData.ForbiddenRegime data Lambda secondF) :
    penroseAllowedPrime firstE firstF (data.forbiddenSet firstE first)
        (data.discardedInternalEdges firstE firstF) =
      penroseAllowedPrime secondE secondF (data.forbiddenSet secondE second)
        (data.discardedInternalEdges secondE secondF) := by
  subst secondE
  subst secondF
  rw [data.forbiddenRegime_unique first second]

@[reducible] private def originalAllowedComponentFintype (M : LabeledMolecule) :
    Fintype M.data.incidence.MoleculeComponent := Fintype.ofFinite _

@[reducible] private def originalAllowedPossibleOverlapFintype (M : LabeledMolecule) :
    Fintype (Definition510LabeledPossibleOverlap M) := Fintype.ofFinite _

@[reducible] private def originalAllowedExternalRootFintype (M : LabeledMolecule) (s : ℕ) :
    Fintype (Definition510ExternalRootLine M s) := Fintype.ofFinite _

@[reducible] private def originalAllowedComponentDecidableEq (M : LabeledMolecule) :
    DecidableEq M.data.incidence.MoleculeComponent := Classical.decEq _

attribute [local instance] originalAllowedComponentFintype
  originalAllowedPossibleOverlapFintype originalAllowedExternalRootFintype
  originalAllowedComponentDecidableEq

variable {N ell s : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
    {target : LabeledMolecule}
    {selected : Finset base.1.data.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization base.1.data target.data selected)
    (labels : ∀ line, target.labels (restriction.lineEquiv line) =
      definition510BaseLineLabeling base line.1)

/-- The ACTUAL AL-prime of the CONSTRUCTED physical local forest decodes
to exactly the internal part of the original full-base ACTUAL AL-prime.
Both forbidden regimes are the existing independently chosen regimes. -/
theorem definition510RestrictionPhysicalInducedAllowedPrime_map
    (s_le_N : s ≤ N) (Lambda : ℕ) (two_le : 2 ≤ Lambda)
    (F : Definition510SelectionForest base s_le_N Lambda)
    (closed : ∀ {first second : Definition510BaseCluster base}, first ∈ selected →
      (definition510RootedTruncatedPenroseData base s_le_N).SameComponentAt
        F.1 first second → second ∈ selected)
    (small : (definition510RootedTruncatedPenroseData base s_le_N
      ).AllRootComponentsSmall Lambda F.1) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    let localData := definition510LabeledRootedTruncatedPenroseData target s
    let localF := definition510RestrictionPhysicalInducedSelectionForest restriction labels
      s_le_N Lambda two_le F closed small
    (penroseAllowedPrime Finset.univ localF.1
        (localData.forbiddenSet Finset.univ
          (localData.selectionForestRegime Lambda Finset.univ two_le localF))
        (localData.discardedInternalEdges Finset.univ localF.1)).map
        ((definition510RestrictionPossibleOverlapEquivInduced restriction labels
          ).toEmbedding.trans
          (Function.Embedding.subtype fun overlap : Definition510PossibleOverlap base =>
            ∀ component ∈ (definition510PossibleOverlapGraph base).endpoints overlap,
              component ∈ selected)) =
      (definition510PenroseAllowedPrime base s_le_N Lambda two_le F).filter
        (fun overlap => ∀ component ∈ (definition510PossibleOverlapGraph base
          ).endpoints overlap, component ∈ selected) := by
  letI := definition510LabeledPossibleOverlapLinearOrder target
  letI := definition510ExternalRootLineLinearOrder target s
  let original := definition510RootedTruncatedPenroseData base s_le_N
  let localData := definition510LabeledRootedTruncatedPenroseData target s
  let inducedData := original.inducedOn selected
  let iso := definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
  let localF := definition510RestrictionPhysicalInducedSelectionForest restriction labels
    s_le_N Lambda two_le F closed small
  let mappedF := definition510RestrictionPhysicalSelectionForestEquiv restriction labels
    s_le_N Lambda Finset.univ localF
  let internalE := original.inducedEdges selected (definition510PossibleOverlapSet base)
  let internalF := original.inducedEdges selected F.1
  let localAllowed := penroseAllowedPrime Finset.univ localF.1
    (localData.forbiddenSet Finset.univ
      (localData.selectionForestRegime Lambda Finset.univ two_le localF))
    (localData.discardedInternalEdges Finset.univ localF.1)
  let mappedAllowed := penroseAllowedPrime (iso.mapEdges Finset.univ) mappedF.1
    (inducedData.forbiddenSet (iso.mapEdges Finset.univ)
      (inducedData.selectionForestRegime Lambda (iso.mapEdges Finset.univ) two_le mappedF))
    (inducedData.discardedInternalEdges (iso.mapEdges Finset.univ) mappedF.1)
  let internalSmall := original.allRootComponentsSmall_inducedOn selected F.1 closed small
  let internalAllowed := penroseAllowedPrime internalE internalF
    (inducedData.forbiddenSet internalE (.case1 internalSmall))
    (inducedData.discardedInternalEdges internalE internalF)
  let decode := (definition510RestrictionPossibleOverlapEquivInduced restriction labels
    ).toEmbedding
  let forget := Function.Embedding.subtype fun overlap : Definition510PossibleOverlap base =>
    ∀ component ∈ (definition510PossibleOverlapGraph base).endpoints overlap,
      component ∈ selected
  have ambientEqual : iso.mapEdges Finset.univ = internalE :=
    definition510RestrictionPhysical_map_univ restriction labels s_le_N
  have forestEqual : mappedF.1 = internalF :=
    definition510RestrictionPhysicalInducedSelectionForest_map_val restriction labels
      s_le_N Lambda two_le F closed small
  have physicalMap : mappedAllowed = localAllowed.map decode :=
    definition510RestrictionPhysicalChosenAllowedPrime_eq_map restriction labels s_le_N
      Lambda Finset.univ two_le localF
  have sameAllowed : mappedAllowed = internalAllowed :=
    physicalOriginalAllowedPrime_congr inducedData ambientEqual forestEqual
      (inducedData.selectionForestRegime Lambda (iso.mapEdges Finset.univ) two_le mappedF)
      (.case1 internalSmall)
  have originalCase1 : definition510PenroseAllowedPrime base s_le_N Lambda two_le F =
      penroseAllowedPrime (definition510PossibleOverlapSet base) F.1
        (original.forbiddenSet (definition510PossibleOverlapSet base) (.case1 small))
        (original.discardedInternalEdges (definition510PossibleOverlapSet base) F.1) := by
    unfold definition510PenroseAllowedPrime definition510DiscardedInternalOverlapSet
    rw [definition510SelectionForestRegime_eq_case1 base s_le_N Lambda two_le F small]
  change localAllowed.map (decode.trans forget) = _
  calc
    localAllowed.map (decode.trans forget) = (localAllowed.map decode).map forget :=
      (Finset.map_map decode forget localAllowed).symm
    _ = mappedAllowed.map forget := congrArg (fun edges => edges.map forget) physicalMap.symm
    _ = internalAllowed.map forget := congrArg (fun edges => edges.map forget) sameAllowed
    _ = (penroseAllowedPrime (definition510PossibleOverlapSet base) F.1
          (original.forbiddenSet (definition510PossibleOverlapSet base) (.case1 small))
          (original.discardedInternalEdges (definition510PossibleOverlapSet base) F.1)).filter
          (fun overlap => ∀ component ∈ (definition510PossibleOverlapGraph base
            ).endpoints overlap, component ∈ selected) :=
      original.penroseAllowedPrime_case1_inducedOn_map selected F.1 closed
        (definition510PossibleOverlapSet base) small
    _ = (definition510PenroseAllowedPrime base s_le_N Lambda two_le F).filter
          (fun overlap => ∀ component ∈ (definition510PossibleOverlapGraph base
            ).endpoints overlap, component ∈ selected) := by
      rw [originalCase1]

end

end Boltzmann.HardSphere
