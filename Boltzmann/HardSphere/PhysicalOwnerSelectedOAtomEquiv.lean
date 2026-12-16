module

public import Boltzmann.HardSphere.PhysicalOwnerAllowedPrimeCarrier
public import Boltzmann.HardSphere.SelectedOAtomOwnerRegion

/-!
# Actual owner O-atoms and the independently computed physical local forest

The existing physical split/retained link supplies the original selected
forest and its exact retained owner region. Its canonical restricted BASE
C-molecule is distinct from the actual retained O-joined owner molecule.
The physical local forest is the already constructed selection-range
member on that base restriction; it is not defined as an O-atom image.

The exact forest-set reader restricts the actual ALL-pair equivalence to
this independently computed local forest and the ORIGINAL internal selected
edge fiber. Composing with the proved actual owner O-atom equivalence gives
the required bijection. The original possible overlap and both oriented raw
edges are read literally through the two genuine component restrictions.

The supplied link remains explicit. No atom/edge-alignment premise, new
selection-range witness, root compression, deletion-commutation theorem,
source-edge lift, local retained-boundary constructor, or dynamical/operator
identity is introduced here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics
open Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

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
local notation "Data" => definition510RootedTruncatedPenroseData Base s_le_N
local notation "Forest" => Sigma.fst (Sigma.snd split.source)
local notation "Region" => link.retainedOwnerBaseRegion Hprev part
local notation "PhysicalBase" => link.physicalOwnerBaseMolecule Hprev part
local notation "LocalF" => link.physicalOwnerSelectionForest Hprev part
local notation "OwnerM" => definition514ActualComponentOneLayerMolecule
  link.realization.retainedExactFAtRoot Hprev part
local notation "OwnerRestriction" => definition514ActualComponentRestriction
  link.realization.retainedExactFAtRoot Hprev part

private def ownerSelectedPairEquivInternal :
    Definition510LabeledPossibleOverlap PhysicalBase ≃
      {edge : Definition510PossibleOverlap Base //
        ∀ cluster ∈ (Data).clusterGraph.endpoints edge, cluster ∈ Region} :=
  definition510RestrictionPossibleOverlapEquivInduced
    (base := Base) (target := PhysicalBase) (selected := Region)
    (canonicalComponentRestrictionRealization
      (definition510BaseLabeledMolecule Base).wellFormed Region)
    (fun line => componentRestrictionLabeling_naming
      (definition510BaseLabeledMolecule Base) Region line)

/-- The ALREADY CONSTRUCTED physical local forest selects exactly those
literal decoded original edges that belong to the original selected forest.
Internal-region membership is already certified by the actual pair map. -/
theorem mem_physicalOwnerSelectionForest_iff_original
    (edge : Definition510LabeledPossibleOverlap PhysicalBase) :
    edge ∈ (LocalF).1 ↔
      link.physicalOwnerPairEmbedding Hprev part edge ∈ (Forest).1 := by
  classical
  let pairEquiv := ownerSelectedPairEquivInternal link Hprev part
  have mapped : (LocalF).1.map pairEquiv.toEmbedding =
      (Data).inducedEdges Region (Forest).1 := by
    exact definition510RestrictionPhysicalInducedSelectionForest_map_val
      (base := Base) (target := PhysicalBase) (selected := Region)
      (canonicalComponentRestrictionRealization
        (definition510BaseLabeledMolecule Base).wellFormed Region)
      (fun line => componentRestrictionLabeling_naming
        (definition510BaseLabeledMolecule Base) Region line)
      s_le_N parameters.Lambda split.two_le_Lambda Forest
      (link.retainedOwnerBaseRegion_closed Hprev part) link.realization.regular
  have memberMap : pairEquiv edge ∈ (LocalF).1.map pairEquiv.toEmbedding ↔
      edge ∈ (LocalF).1 := Finset.mem_map' pairEquiv.toEmbedding
  rw [mapped, (Data).mem_inducedEdges_iff] at memberMap
  exact memberMap.symm

private def ownerSelectedIndexEquivInternal :
    {edge : Definition510LabeledPossibleOverlap PhysicalBase // edge ∈ (LocalF).1} ≃
      {edge : {edge : Definition510PossibleOverlap Base // edge ∈ (Forest).1} //
        ∀ cluster ∈ (Data).clusterGraph.endpoints edge.1, cluster ∈ Region} where
  toFun edge :=
    ⟨⟨link.physicalOwnerPairEmbedding Hprev part edge.1,
      (link.mem_physicalOwnerSelectionForest_iff_original Hprev part edge.1).mp edge.2⟩,
      (ownerSelectedPairEquivInternal link Hprev part edge.1).2⟩
  invFun edge := by
    let pairEquiv := ownerSelectedPairEquivInternal link Hprev part
    let original : {edge : Definition510PossibleOverlap Base //
        ∀ cluster ∈ (Data).clusterGraph.endpoints edge, cluster ∈ Region} :=
      ⟨edge.1.1, edge.2⟩
    refine ⟨pairEquiv.symm original, ?_⟩
    apply (link.mem_physicalOwnerSelectionForest_iff_original Hprev part
      (pairEquiv.symm original)).mpr
    have reader : link.physicalOwnerPairEmbedding Hprev part (pairEquiv.symm original) =
        edge.1.1 := congrArg Subtype.val (pairEquiv.apply_symm_apply original)
    rw [reader]
    exact edge.1.2
  left_inv edge := by
    apply Subtype.ext
    change (ownerSelectedPairEquivInternal link Hprev part).symm
      (ownerSelectedPairEquivInternal link Hprev part edge.1) = edge.1
    exact (ownerSelectedPairEquivInternal link Hprev part).symm_apply_apply edge.1
  right_inv edge := by
    apply Subtype.ext
    apply Subtype.ext
    change link.physicalOwnerPairEmbedding Hprev part
      ((ownerSelectedPairEquivInternal link Hprev part).symm ⟨edge.1.1, edge.2⟩) = edge.1.1
    exact congrArg Subtype.val
      ((ownerSelectedPairEquivInternal link Hprev part).apply_symm_apply ⟨edge.1.1, edge.2⟩)

/-- The actual retained owner molecule's O-atoms are equivalent to the
independently computed physical local selected-forest edge carrier on its
canonical restricted BASE C-molecule. No selected-edge coverage is assumed. -/
def physicalOwnerSelectedOAtomEquiv :
    (OwnerM).molecule.data.incidence.OAtom ≃
      {edge : Definition510LabeledPossibleOverlap PhysicalBase // edge ∈ (LocalF).1} :=
  (link.retainedOwnerOAtomEquivSelectedInternal Hprev part).trans
    (ownerSelectedIndexEquivInternal link Hprev part).symm

/-- Reading the selected physical edge through the literal pair embedding
returns the SAME original selected overlap of the SAME decoded original
O-atom. This retains the full ordered raw-edge identity, not only endpoints. -/
theorem physicalOwnerSelectedOAtomEquiv_decode
    (atom : (OwnerM).molecule.data.incidence.OAtom) :
    link.physicalOwnerPairEmbedding Hprev part
        (link.physicalOwnerSelectedOAtomEquiv Hprev part atom).1 =
      (link.realization.selectedOAtomEquiv
        ((OwnerRestriction).oAtomEquivSelectedSource atom).1).1 := by
  have reader := congrArg
    (fun edge : {edge : {edge : Definition510PossibleOverlap Base // edge ∈ (Forest).1} //
      ∀ cluster ∈ (Data).clusterGraph.endpoints edge.1, cluster ∈ Region} => edge.1.1)
    ((ownerSelectedIndexEquivInternal link Hprev part).apply_symm_apply
      (link.retainedOwnerOAtomEquivSelectedInternal Hprev part atom))
  change link.physicalOwnerPairEmbedding Hprev part
      (link.physicalOwnerSelectedOAtomEquiv Hprev part atom).1 =
    (link.retainedOwnerOAtomEquivSelectedInternal Hprev part atom).1.1 at reader
  exact reader.trans (congrArg Subtype.val
    (link.retainedOwnerOAtomEquivSelectedInternal_apply Hprev part atom))

/-- Both ordered raw edges of the selected PHYSICAL base pair decode
through its actual canonical restriction to the original O-atom's selected
pair. No endpoint swap or serial-position surrogate is introduced. -/
theorem physicalOwnerSelectedOAtomEquiv_raw_pair
    (atom : (OwnerM).molecule.data.incidence.OAtom) :
    (((canonicalComponentRestrictionRealization
        (definition510BaseLabeledMolecule Base).wellFormed Region).edgeEquiv.symm
          (link.physicalOwnerSelectedOAtomEquiv Hprev part atom).1.1.1.1).1,
      ((canonicalComponentRestrictionRealization
        (definition510BaseLabeledMolecule Base).wellFormed Region).edgeEquiv.symm
          (link.physicalOwnerSelectedOAtomEquiv Hprev part atom).1.1.1.2).1) =
      ((link.realization.selectedOAtomEquiv
          ((OwnerRestriction).oAtomEquivSelectedSource atom).1).1.firstEdge,
        (link.realization.selectedOAtomEquiv
          ((OwnerRestriction).oAtomEquivSelectedSource atom).1).1.secondEdge) := by
  exact (link.physicalOwnerPairEmbedding_raw_pair Hprev part
    (link.physicalOwnerSelectedOAtomEquiv Hprev part atom).1).symm.trans
      (congrArg (fun overlap : Definition510PossibleOverlap Base => overlap.1.1)
        (link.physicalOwnerSelectedOAtomEquiv_decode Hprev part atom))

end Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

end

end Boltzmann.HardSphere
