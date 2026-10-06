module

public import Boltzmann.HardSphere.PhysicalOwnerAllowedPrimeCarrier
public import Boltzmann.Combinatorics.RootedPenroseCarrierLeaders

/-!
# Regularity of the actual sparse physical owner forest

The physical owner forest is the already CONSTRUCTED selection-range member
on the canonical restriction of the ORIGINAL base C-molecule. Its region is
the rooted component union intersected with the requested owner region, not
the whole region tagged `none`. The SAME actual physical carrier isomorphism
maps its forest value to the original forest's internal edge set.

Original F-connectivity closure preserves each surviving root's complete
component, and the original regularity bound therefore proves the local
bound with the SAME capacity. The physical root carrier consists of lines
with inherited original labels in `[s]`; roots are not compressed or replaced
by the intrinsic roots of the base C-molecule. No extra closure, coverage,
selection-range, or smallness premise is introduced.

This supplies one genuine combinatorial field for a future sparse local
equation-(5.29) interface. It neither identifies the restricted base with its
O-joined retained component nor constructs local associated transport,
semantic restriction closure, or a complete local retained boundary. The
existing physical split/retained link remains an explicit input.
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

/-- Every surviving ORIGINAL physical root has a local selected component
strictly below the unchanged capacity. This is derived for the actual local
forest, not an additional regularity assumption on it. -/
theorem physicalOwnerSelectionForest_regular :
    letI : Fintype (PhysicalBase).data.incidence.MoleculeComponent := Fintype.ofFinite _
    letI : Fintype (Definition510LabeledPossibleOverlap PhysicalBase) := Fintype.ofFinite _
    letI : Fintype (Definition510ExternalRootLine PhysicalBase s) := Fintype.ofFinite _
    letI : DecidableEq (PhysicalBase).data.incidence.MoleculeComponent := Classical.decEq _
    letI := definition510LabeledPossibleOverlapLinearOrder PhysicalBase
    letI := definition510ExternalRootLineLinearOrder PhysicalBase s
    (definition510LabeledRootedTruncatedPenroseData PhysicalBase s
      ).AllRootComponentsSmall parameters.Lambda (LocalF).1 := by
  letI : Fintype (PhysicalBase).data.incidence.MoleculeComponent := Fintype.ofFinite _
  letI : Fintype (Definition510LabeledPossibleOverlap PhysicalBase) := Fintype.ofFinite _
  letI : Fintype (Definition510ExternalRootLine PhysicalBase s) := Fintype.ofFinite _
  letI : DecidableEq (PhysicalBase).data.incidence.MoleculeComponent := Classical.decEq _
  letI := definition510LabeledPossibleOverlapLinearOrder PhysicalBase
  letI := definition510ExternalRootLineLinearOrder PhysicalBase s
  let restriction := canonicalComponentRestrictionRealization
    (definition510BaseLabeledMolecule Base).wellFormed Region
  let labels := fun line => componentRestrictionLabeling_naming
    (definition510BaseLabeledMolecule Base) Region line
  let iso := definition510RestrictionPhysicalCarrierIso
    (base := Base) (target := PhysicalBase) (selected := Region)
    restriction labels s_le_N
  have mapped : iso.mapEdges (LocalF).1 = (Data).inducedEdges Region (Forest).1 :=
    definition510RestrictionPhysicalInducedSelectionForest_map_val
      (base := Base) (target := PhysicalBase) (selected := Region)
      restriction labels s_le_N parameters.Lambda split.two_le_Lambda Forest
      (link.retainedOwnerBaseRegion_closed Hprev part) link.realization.regular
  apply (iso.allRootComponentsSmall_iff parameters.Lambda (LocalF).1).mp
  rw [mapped]
  exact (Data).allRootComponentsSmall_inducedOn Region (Forest).1
    (link.retainedOwnerBaseRegion_closed Hprev part) link.realization.regular

end Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

end

end Boltzmann.HardSphere
