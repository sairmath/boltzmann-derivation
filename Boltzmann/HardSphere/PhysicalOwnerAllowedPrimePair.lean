module

public import Boltzmann.HardSphere.PhysicalOwnerAllowedPrimeIndexEquiv
public import Boltzmann.HardSphere.Definition529ActualComponentAllowedPrimeFactor
public import Boltzmann.HardSphere.PhysicalOwnerSourceDeletedEdge

/-!
# Actual retained potential pairs of physical owner-local AL-prime indices

The index is the independently computed physical AL-prime of the canonical
restriction of the ORIGINAL base C-molecule. Its proved index equivalence
supplies an original AL-prime index and the exact equality of its actual
owner with the FIXED requested component slot.

That equality transports the already constructed actual potential pair
onto precisely the fixed actual component and its SAME stored canonical
carrier-boundary reconstruction family. Both source-edge equations then
follow through the literal sparse-base decoder: the retained segment is
decoded, the supplied original sourceDeletedEdge is unchanged, and the
original index retains both canonically oriented raw edges.

Only the canonical BASE restriction decoder is used injectively. No
injectivity of sourceDeletedEdge, serial-edge identity with a creation
trace, independently supplied local pair, interaction context, local flow,
or complete local equation-(5.29) boundary is assumed or constructed.
The existing full physical split/retained-boundary link remains explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

private def actualAllowedPairAtFixedOwner
    {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (Hprev : Finset ℕ)
    (original : Definition510AllowedPrimeIndex base s_le_N Lambda two_le_Lambda F)
    (part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (owner : realization.allowedPrimeComponentPart Hprev original = part) :
    Definition510RetainedPotentialPairRealization
      (definition514ActualComponentOneLayerMolecule realization.retainedExactFAtRoot Hprev part)
      (realization.retainedActualComponentCarrierBoundary Hprev part).clusters := by
  subst part
  exact realization.retainedActualComponentAllowedPrimePair Hprev original

private theorem actualAllowedPairAtFixedOwner_sourceEdges
    {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (Hprev : Finset ℕ)
    (original : Definition510AllowedPrimeIndex base s_le_N Lambda two_le_Lambda F)
    (part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (owner : realization.allowedPrimeComponentPart Hprev original = part) :
    realization.sourceDeletedEdge
        ((definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part
          ).cSkeletonEdgeEquivSelectedSource
          (actualAllowedPairAtFixedOwner realization Hprev original part owner).first.2.1).1 =
        original.1.firstEdge ∧
      realization.sourceDeletedEdge
        ((definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part
          ).cSkeletonEdgeEquivSelectedSource
          (actualAllowedPairAtFixedOwner realization Hprev original part owner).second.2.1).1 =
        original.1.secondEdge := by
  subst part
  exact realization.retainedActualComponentAllowedPrimePair_sourceEdges Hprev original

private theorem actualAllowedPairAtFixedOwner_sigma_eq
    {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (Hprev : Finset ℕ)
    (original : Definition510AllowedPrimeIndex base s_le_N Lambda two_le_Lambda F)
    (part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (owner : realization.allowedPrimeComponentPart Hprev original = part) :
    (⟨part, actualAllowedPairAtFixedOwner realization Hprev original part owner⟩ :
      Σ ownerPart : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
        Definition510RetainedPotentialPairRealization
          (definition514ActualComponentOneLayerMolecule
            realization.retainedExactFAtRoot Hprev ownerPart)
          (realization.retainedActualComponentCarrierBoundary Hprev ownerPart).clusters) =
      ⟨realization.allowedPrimeComponentPart Hprev original,
        realization.retainedActualComponentAllowedPrimePair Hprev original⟩ := by
  subst part
  rfl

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
local notation "Region" => link.retainedOwnerBaseRegion Hprev part
local notation "LocalM" => definition514ActualComponentOneLayerMolecule
  link.realization.retainedExactFAtRoot Hprev part
local notation "Boundary" => link.realization.retainedActualComponentCarrierBoundary Hprev part
local notation "BaseRestriction" => canonicalComponentRestrictionRealization
  (LabeledMolecule.wellFormed (definition510BaseLabeledMolecule Base)) Region
local notation "LocalIndex" =>
  {pair : Definition510LabeledPossibleOverlap (link.physicalOwnerBaseMolecule Hprev part) //
    pair ∈ link.physicalOwnerAllowedPrime Hprev part}

/-- The actual potential pair of an independently computed physical local
AL-prime index, on the FIXED actual retained component and its same cluster
reconstructions. The exact owner equality comes from the proved index
equivalence, not an additional alignment or local-pair premise. -/
def physicalOwnerAllowedPrimePair (index : LocalIndex) :
    Definition510RetainedPotentialPairRealization LocalM (Boundary).clusters :=
  actualAllowedPairAtFixedOwner link.realization Hprev
    (link.physicalOwnerAllowedPrimeIndexEquiv Hprev part index).1 part
    (link.physicalOwnerAllowedPrimeIndexEquiv Hprev part index).2

/-- Exact WHOLE-pair transport, including its owner slot and canonical
cluster reconstruction family. This dependent equality retains all
potential-pair data and can transport a genuine interaction context;
it is not inferred from the possibly noninjective source-edge map. -/
theorem physicalOwnerAllowedPrimePair_sigma_eq (index : LocalIndex) :
    (⟨part, link.physicalOwnerAllowedPrimePair Hprev part index⟩ :
      Σ ownerPart : Option
          (Definition514SingleRoot link.realization.retainedExactFAtRoot Hprev),
        Definition510RetainedPotentialPairRealization
          (definition514ActualComponentOneLayerMolecule
            link.realization.retainedExactFAtRoot Hprev ownerPart)
          (link.realization.retainedActualComponentCarrierBoundary Hprev ownerPart).clusters) =
      ⟨link.realization.allowedPrimeComponentPart Hprev
          (link.physicalOwnerAllowedPrimeIndexEquiv Hprev part index).1,
        link.realization.retainedActualComponentAllowedPrimePair Hprev
          (link.physicalOwnerAllowedPrimeIndexEquiv Hprev part index).1⟩ := by
  exact actualAllowedPairAtFixedOwner_sigma_eq link.realization Hprev
    (link.physicalOwnerAllowedPrimeIndexEquiv Hprev part index).1 part
    (link.physicalOwnerAllowedPrimeIndexEquiv Hprev part index).2

/-- The FIRST actual retained endpoint has exactly the first physical local
base raw edge of the independently computed AL-prime index. -/
theorem physicalOwnerAllowedPrimePair_first_source (index : LocalIndex) :
    link.physicalOwnerSourceDeletedEdge Hprev part
        (link.physicalOwnerAllowedPrimePair Hprev part index).first.2.1 =
      index.1.1.1.1 := by
  let original := link.physicalOwnerAllowedPrimeIndexEquiv Hprev part index
  have source := (actualAllowedPairAtFixedOwner_sourceEdges link.realization Hprev
    original.1 part original.2).1
  have pairReader := (congrArg
    (fun overlap : Definition510PossibleOverlap Base => overlap.1.1)
    (link.physicalOwnerAllowedPrimeIndexEquiv_pair Hprev part index)).trans
      (link.physicalOwnerPairEmbedding_raw_pair Hprev part index.1)
  have firstReader := congrArg Prod.fst pairReader
  apply (BaseRestriction).edgeEquiv.symm.injective
  apply Subtype.ext
  exact (link.physicalOwnerSourceDeletedEdge_decode Hprev part
    (link.physicalOwnerAllowedPrimePair Hprev part index).first.2.1).trans
      (source.trans firstReader)

/-- The SECOND endpoint retains its own exact physical local raw edge.
No unordered swap, line-only edge substitute, or source-map injectivity
is used in either source equation. -/
theorem physicalOwnerAllowedPrimePair_second_source (index : LocalIndex) :
    link.physicalOwnerSourceDeletedEdge Hprev part
        (link.physicalOwnerAllowedPrimePair Hprev part index).second.2.1 =
      index.1.1.1.2 := by
  let original := link.physicalOwnerAllowedPrimeIndexEquiv Hprev part index
  have source := (actualAllowedPairAtFixedOwner_sourceEdges link.realization Hprev
    original.1 part original.2).2
  have pairReader := (congrArg
    (fun overlap : Definition510PossibleOverlap Base => overlap.1.1)
    (link.physicalOwnerAllowedPrimeIndexEquiv_pair Hprev part index)).trans
      (link.physicalOwnerPairEmbedding_raw_pair Hprev part index.1)
  have secondReader := congrArg Prod.snd pairReader
  apply (BaseRestriction).edgeEquiv.symm.injective
  apply Subtype.ext
  exact (link.physicalOwnerSourceDeletedEdge_decode Hprev part
    (link.physicalOwnerAllowedPrimePair Hprev part index).second.2.1).trans
      (source.trans secondReader)

end Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

end

end Boltzmann.HardSphere
