module

public import Boltzmann.HardSphere.PhysicalOwnerAllowedPrimeCarrier

/-!
# Independently recomputed physical AL-prime indices and original owner fibers

The local carrier is the actual AL-prime of the physical restriction of the
ORIGINAL base C-molecule, with its constructed local selected forest and own
chosen forbidden regime. The target is the original retained boundary's
independently defined owner fiber. The proved physical finite-set identity
gives a genuine equivalence, not an assumed choice of local indices.

Both forward and inverse readers recover the literal original possible
overlap through the physical pair embedding, hence preserve both oriented
raw edges. The existing full physical split link remains explicit. This
does not construct a local retained boundary, identify the deletion map
with a serial creation trace, or prove an operator factorization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics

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
local notation "Forest" => Sigma.fst (Sigma.snd split.source)
local notation "OriginalIndex" =>
  Definition510AllowedPrimeIndex Base s_le_N parameters.Lambda split.two_le_Lambda Forest
local notation "LocalIndex" =>
  {pair : Definition510LabeledPossibleOverlap (link.physicalOwnerBaseMolecule Hprev part) //
    pair ∈ link.physicalOwnerAllowedPrime Hprev part}
local notation "OriginalFiber" =>
  {index : OriginalIndex // link.realization.allowedPrimeComponentPart Hprev index = part}

private def physicalOwnerIndexToOriginal (index : LocalIndex) : OriginalFiber :=
  ⟨Classical.choose ((link.mem_physicalOwnerAllowedPrime_iff Hprev part index.1).mp index.2),
    (Classical.choose_spec
      ((link.mem_physicalOwnerAllowedPrime_iff Hprev part index.1).mp index.2)).1⟩

private theorem physicalOwnerIndexToOriginal_pair (index : LocalIndex) :
    (link.physicalOwnerIndexToOriginal Hprev part index).1.1 =
      link.physicalOwnerPairEmbedding Hprev part index.1 :=
  (Classical.choose_spec
    ((link.mem_physicalOwnerAllowedPrime_iff Hprev part index.1).mp index.2)).2

private theorem physicalOwnerIndexToOriginal_bijective :
    Function.Bijective (link.physicalOwnerIndexToOriginal Hprev part) := by
  classical
  constructor
  · intro first second equal
    apply Subtype.ext
    apply (link.physicalOwnerPairEmbedding Hprev part).injective
    exact (link.physicalOwnerIndexToOriginal_pair Hprev part first).symm.trans
      ((congrArg (fun index : OriginalFiber => index.1.1) equal).trans
        (link.physicalOwnerIndexToOriginal_pair Hprev part second))
  · intro index
    have member : index.1.1 ∈
        ((Finset.univ : Finset OriginalIndex).filter fun original =>
          link.realization.allowedPrimeComponentPart Hprev original = part).map
            (Function.Embedding.subtype fun pair : Definition510PossibleOverlap Base =>
              pair ∈ definition510PenroseAllowedPrime Base s_le_N parameters.Lambda
                split.two_le_Lambda Forest) :=
      Finset.mem_map.mpr
        ⟨index.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, index.2⟩, rfl⟩
    rw [← link.physicalOwnerAllowedPrime_map Hprev part] at member
    obtain ⟨pair, allowed, pairEqual⟩ := Finset.mem_map.mp member
    refine ⟨⟨pair, allowed⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact (link.physicalOwnerIndexToOriginal_pair Hprev part ⟨pair, allowed⟩).trans pairEqual

/-- The actual independently selected physical local AL-prime carrier is
equivalent to the original owner fiber. No local index-matching premise is
added; surjectivity covers EVERY original index in the actual owner slot. -/
def physicalOwnerAllowedPrimeIndexEquiv : LocalIndex ≃ OriginalFiber :=
  Equiv.ofBijective (link.physicalOwnerIndexToOriginal Hprev part)
    (link.physicalOwnerIndexToOriginal_bijective Hprev part)

/-- The forward reader retains the literal original overlap, not just its
cluster endpoints, particle-line pair, or an equality of edge counts. -/
theorem physicalOwnerAllowedPrimeIndexEquiv_pair (index : LocalIndex) :
    (link.physicalOwnerAllowedPrimeIndexEquiv Hprev part index).1.1 =
      link.physicalOwnerPairEmbedding Hprev part index.1 :=
  link.physicalOwnerIndexToOriginal_pair Hprev part index

/-- The inverse index likewise decodes to the SAME original possible pair. -/
theorem physicalOwnerAllowedPrimeIndexEquiv_symm_pair (index : OriginalFiber) :
    link.physicalOwnerPairEmbedding Hprev part
        ((link.physicalOwnerAllowedPrimeIndexEquiv Hprev part).symm index).1 = index.1.1 := by
  exact (link.physicalOwnerAllowedPrimeIndexEquiv_pair Hprev part
    ((link.physicalOwnerAllowedPrimeIndexEquiv Hprev part).symm index)).symm.trans
      (congrArg (fun original : OriginalFiber => original.1.1)
        ((link.physicalOwnerAllowedPrimeIndexEquiv Hprev part).apply_symm_apply index))

end Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

end

end Boltzmann.HardSphere
