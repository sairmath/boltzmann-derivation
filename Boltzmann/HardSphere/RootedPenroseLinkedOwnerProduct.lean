module

public import Boltzmann.HardSphere.RootedPenroseLinkedAllowedOwner
public import Boltzmann.Combinatorics.RootedPenroseOwnerAllowedEquiv
public import Boltzmann.Combinatorics.RootedPenroseInducedProduct
public import Boltzmann.HardSphere.Definition529AllowedPrimeOwnerProduct

/-!
# Recomputed local AL-prime products for actual linked component owners

Locked source: COMPLETE Definition 5.7 and Proposition 5.10, printed
pages 41--47, especially (5.22), (5.29); Definition 5.14 / Remark 5.15 on
page 49; and Proposition 5.16 proof part 2, pages 51--52 (Figure 10), for
the actual owner partition.
The input is the EXISTING full regular physical split/retained-boundary
link. We do not construct this link or assume any additional alignment.

Both original endpoints have the proved actual Definition-5.14 owner.
Consequently the AL-prime recomputed on the full union of ORIGINAL
components assigned to one owner is equivalent to precisely that owner's
original physical AL-prime fiber. The decoder retains the literal possible
overlap, including its ordered edge identities. The local selection-range
inhabitant is constructed, and its selected forbidden regime is normalized
using proved regular smallness; neither is an additional hypothesis.

The resulting products use the SAME original ambient factors. This is not
an identification of induced generic edges/orders with an independently
reconstructed physical molecule, nor a local physical factor-naturality or
full operator theorem. In particular no serial-edge-position adapter,
full-boundary existence, Case-2 restriction, or analytic estimate is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics Classical
open scoped BigOperators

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

-- These local notations expand to the original split data, not new carriers.
local notation "Base" => definition510Equation525PhysicalUnderlyingBase (Sigma.fst split.source)
local notation "Data" => definition510RootedTruncatedPenroseData Base s_le_N
local notation "Possible" => definition510PossibleOverlapSet Base
local notation "Forest" => Sigma.fst (Sigma.snd split.source)
local notation "Owner" => link.graphComponentOwner Hprev
local notation "OwnerPart" =>
  Option (Definition514SingleRoot link.realization.retainedExactFAtRoot Hprev)

/-- Internal membership in the complete-component owner region is EXACTLY
the stored actual owner, using the two independently proved endpoint readers. -/
theorem allowedPrime_internal_ownedComponentRegion_iff
    (part : OwnerPart)
    (index : Definition510AllowedPrimeIndex Base s_le_N parameters.Lambda
      split.two_le_Lambda Forest) :
    (∀ cluster ∈ (Data).clusterGraph.endpoints index.1,
      cluster ∈ (Data).ownedComponentRegion (Forest).1 Owner part) ↔
      link.realization.allowedPrimeComponentPart Hprev index = part := by
  classical
  change (∀ cluster ∈ Sym2.mk
    ((Base).1.data.incidence.moleculeComponentOfEdge index.1.firstEdge)
    ((Base).1.data.incidence.moleculeComponentOfEdge index.1.secondEdge),
      cluster ∈ (Data).ownedComponentRegion (Forest).1 Owner part) ↔ _
  constructor
  · intro internal
    have first := ((Data).mem_ownedComponentRegion_iff (Forest).1 Owner part _).mp
      (internal _ (Sym2.mem_mk_left _ _))
    exact (link.graphComponentOwner_allowedPrime_first Hprev index).symm.trans first
  · intro ownerEqual cluster member
    apply ((Data).mem_ownedComponentRegion_iff (Forest).1 Owner part cluster).mpr
    rcases Sym2.mem_iff.mp member with rfl | rfl
    · exact (link.graphComponentOwner_allowedPrime_first Hprev index).trans ownerEqual
    · exact (link.graphComponentOwner_allowedPrime_second Hprev index).trans ownerEqual

/-- The local AL-prime is the actual selected-regime AL-prime of the
CONSTRUCTED induced selection forest, with the SAME capacity and all retained roots. -/
theorem ownerPenroseAllowedPrime_eq_selectedRegime
    (part : OwnerPart) :
    let kept := (Data).ownedComponentRegion (Forest).1 Owner part
    let localF := (Data).inducedSelectionForest kept parameters.Lambda Possible
      split.two_le_Lambda Forest
      ((Data).ownedComponentRegion_closed (Forest).1 Owner part) link.realization.regular
    (Data).ownerPenroseAllowedPrime Possible (Forest).1 link.realization.regular Owner part =
      penroseAllowedPrime ((Data).inducedEdges kept Possible) localF.1
        (((Data).inducedOn kept).forbiddenSet ((Data).inducedEdges kept Possible)
          (((Data).inducedOn kept).selectionForestRegime parameters.Lambda
            ((Data).inducedEdges kept Possible) split.two_le_Lambda localF))
        (((Data).inducedOn kept).discardedInternalEdges
          ((Data).inducedEdges kept Possible) localF.1) := by
  classical
  dsimp only
  rw [((Data).inducedOn ((Data).ownedComponentRegion (Forest).1 Owner part)).forbiddenRegime_eq_case1_of_allRootComponentsSmall
      ((Data).allRootComponentsSmall_inducedOn
        ((Data).ownedComponentRegion (Forest).1 Owner part) (Forest).1
        ((Data).ownedComponentRegion_closed (Forest).1 Owner part) link.realization.regular)
      (((Data).inducedOn ((Data).ownedComponentRegion (Forest).1 Owner part)).selectionForestRegime parameters.Lambda
          ((Data).inducedEdges ((Data).ownedComponentRegion (Forest).1 Owner part) Possible)
          split.two_le_Lambda
          ((Data).inducedSelectionForest ((Data).ownedComponentRegion (Forest).1 Owner part)
            parameters.Lambda Possible split.two_le_Lambda Forest
            ((Data).ownedComponentRegion_closed (Forest).1 Owner part) link.realization.regular))]
  rfl

/-- Recomputed local membership reads the original physical selected-regime
AL-prime, not an assumed local range or a renamed original owner fiber. -/
theorem mem_ownerPenroseAllowedPrime_iff_original
    (part : OwnerPart)
    (edge : {edge : Definition510PossibleOverlap Base //
      ∀ cluster ∈ (Data).clusterGraph.endpoints edge,
        cluster ∈ (Data).ownedComponentRegion (Forest).1 Owner part}) :
    edge ∈ (Data).ownerPenroseAllowedPrime Possible (Forest).1
        link.realization.regular Owner part ↔
      edge.1 ∈ definition510PenroseAllowedPrime Base s_le_N parameters.Lambda
        split.two_le_Lambda Forest := by
  classical
  rw [(Data).mem_ownerPenroseAllowedPrime_iff]
  unfold definition510PenroseAllowedPrime definition510DiscardedInternalOverlapSet
  rw [definition510SelectionForestRegime_eq_case1 Base s_le_N parameters.Lambda
    split.two_le_Lambda Forest link.realization.regular]

/-- Genuine per-owner equivalence: recomputed local AL-prime to the
ORIGINAL physical AL-prime fiber, preserving each possible-overlap identity. -/
def ownerAllowedPrimeIndexEquiv
    (part : OwnerPart) :
    {edge // edge ∈ (Data).ownerPenroseAllowedPrime Possible (Forest).1
      link.realization.regular Owner part} ≃
      {index : Definition510AllowedPrimeIndex Base s_le_N parameters.Lambda
        split.two_le_Lambda Forest //
          link.realization.allowedPrimeComponentPart Hprev index = part} := by
  classical
  let decode (edge : {edge // edge ∈ (Data).ownerPenroseAllowedPrime Possible (Forest).1
      link.realization.regular Owner part}) :
      {index : Definition510AllowedPrimeIndex Base s_le_N parameters.Lambda
        split.two_le_Lambda Forest //
          link.realization.allowedPrimeComponentPart Hprev index = part} :=
    let index : Definition510AllowedPrimeIndex Base s_le_N parameters.Lambda
        split.two_le_Lambda Forest :=
      ⟨edge.1.1, (link.mem_ownerPenroseAllowedPrime_iff_original Hprev part edge.1).mp edge.2⟩
    ⟨index, (link.allowedPrime_internal_ownedComponentRegion_iff Hprev part index).mp edge.1.2⟩
  let encode (index : {index : Definition510AllowedPrimeIndex Base s_le_N parameters.Lambda
      split.two_le_Lambda Forest //
        link.realization.allowedPrimeComponentPart Hprev index = part}) :
      {edge // edge ∈ (Data).ownerPenroseAllowedPrime Possible (Forest).1
        link.realization.regular Owner part} :=
    let edge : {edge : Definition510PossibleOverlap Base //
        ∀ cluster ∈ (Data).clusterGraph.endpoints edge,
          cluster ∈ (Data).ownedComponentRegion (Forest).1 Owner part} :=
      ⟨index.1.1,
        (link.allowedPrime_internal_ownedComponentRegion_iff Hprev part index.1).mpr index.2⟩
    ⟨edge, (link.mem_ownerPenroseAllowedPrime_iff_original Hprev part edge).mpr index.1.2⟩
  exact
    { toFun := decode
      invFun := encode
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }

/-- Forward decoding is the literal ORIGINAL possible overlap. -/
@[simp] theorem ownerAllowedPrimeIndexEquiv_apply_val
    (part : OwnerPart)
    (edge : {edge // edge ∈ (Data).ownerPenroseAllowedPrime Possible (Forest).1
      link.realization.regular Owner part}) :
    (link.ownerAllowedPrimeIndexEquiv Hprev part edge).1.1 = edge.1.1 := rfl

/-- Inverse decoding retains the SAME original possible overlap, too. -/
@[simp] theorem ownerAllowedPrimeIndexEquiv_symm_apply_val
    (part : OwnerPart)
    (index : {index : Definition510AllowedPrimeIndex Base s_le_N parameters.Lambda
      split.two_le_Lambda Forest //
        link.realization.allowedPrimeComponentPart Hprev index = part}) :
    ((link.ownerAllowedPrimeIndexEquiv Hprev part).symm index).1.1 = index.1.1 := rfl

/-- Each original actual owner multiplier is a product over the genuinely
recomputed local carrier. Every factor remains the SAME ambient factor. -/
theorem allowedPrimeOwnerMultiplier_eq_localOwnerProduct
    (part : OwnerPart) (z0 : Definition51FullConfiguration d N) :
    link.realization.allowedPrimeOwnerMultiplier Hprev part z0 =
      ∏ edge : {edge // edge ∈ (Data).ownerPenroseAllowedPrime Possible (Forest).1
          link.realization.regular Owner part},
        link.realization.retainedAllowedPrimeAmbientFactor
          (link.ownerAllowedPrimeIndexEquiv Hprev part edge).1 z0 := by
  classical
  exact ((link.ownerAllowedPrimeIndexEquiv Hprev part).prod_comp
    (fun index => link.realization.retainedAllowedPrimeAmbientFactor index.1 z0)).symm

/-- The COMPLETE original multiplier is the product over all actual owner
slots of these recomputed local carriers. Empty slots contribute one; no
surjectivity, physical local-edge adapter, or factor identity is assumed. -/
theorem allowedPrimeNoninteractionMultiplier_eq_localOwnerProduct
    (z0 : Definition51FullConfiguration d N) :
    link.realization.allowedPrimeNoninteractionMultiplier z0 =
      ∏ part : OwnerPart,
        ∏ edge : {edge // edge ∈ (Data).ownerPenroseAllowedPrime Possible (Forest).1
            link.realization.regular Owner part},
          link.realization.retainedAllowedPrimeAmbientFactor
            (link.ownerAllowedPrimeIndexEquiv Hprev part edge).1 z0 := by
  classical
  rw [link.realization.allowedPrimeNoninteractionMultiplier_eq_ownerProduct Hprev z0]
  apply Finset.prod_congr rfl
  intro part _
  exact link.allowedPrimeOwnerMultiplier_eq_localOwnerProduct Hprev part z0

end Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

end

end Boltzmann.HardSphere
