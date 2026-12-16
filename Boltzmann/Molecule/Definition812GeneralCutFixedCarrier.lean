module

public import Boltzmann.Molecule.Definition812GeneralCutStarCarrier

/-!
# Exact inherited/new fixed-edge decomposition of the actual general cut

The fixed-edge carrier of the actual relined `generalCutIncidence` is
equivalent to the disjoint union of ORIGINAL fixed edges and the local
fixed-copy carrier of each affected original maximal ov-segment. Original
fixed ends retain their literal identities because only bonds are replaced.
The new fixed copies are exactly the fixed summand of the independently
constructed local incidence; bonds, free ends and empty ends are excluded
by their derived edge forms.

Both inverse maps are explicit and preserve the inherited edge or the
original affected-class/local-copy identity. No cardinality argument or
output fixed-edge classification premise is used. This file assigns no
phase anchor to any fixed edge and asserts no factor or operator identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutFixedData

open Definition812OrderedCut Incidence
open AffectedSegmentPorts GeneralCutRaw GeneralCutLinePath GeneralCutStarData

noncomputable section

variable {M : RawIncidence}

/-- The local fixed-copy carrier is precisely the fixed-form subtype of
the actual local edge carrier, with both maps preserving the copy identity. -/
def orderedFixedCopyEquiv {q : ℕ} (A : Finset (Fin (q + 1)))
    (nonempty : A.Nonempty) :
    FixedCopy A ≃ {edge : CutEdge A nonempty //
      EdgeFormData.edgeForm A nonempty edge = .nonemptyEnd .fixed} where
  toFun fixed := ⟨Sum.inr fixed, rfl⟩
  invFun
    | ⟨Sum.inl output, fixedForm⟩ =>
        False.elim (orderedOutput_not_fixed A nonempty output fixedForm)
    | ⟨Sum.inr fixed, _⟩ => fixed
  left_inv _ := rfl
  right_inv := by
    rintro ⟨output | fixed, fixedForm⟩
    · exact False.elim (orderedOutput_not_fixed A nonempty output fixedForm)
    · rfl

variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
variable (selection : Finset M.Atom)

/-- An original fixed end is untouched for every selection, including when
its maximal class is affected; only original bonds are replaced. -/
def originalFixedUntouched (edge : Definition73FixedEdge M) :
    UntouchedOriginalEdge hpath selection := by
  refine ⟨edge.val, ?_⟩
  intro affected
  have fixedForm := (M.mem_fixedEndEdges edge.val).mp edge.property
  rw [affected.1] at fixedForm
  cases fixedForm

/-- Literal original fixed-edge identity is unchanged by its untouched tag. -/
theorem originalFixedUntouched_val (edge : Definition73FixedEdge M) :
    (originalFixedUntouched hpath selection edge).val = edge.val := rfl

/-- The actual local fixed-copy type, evaluated on the real original atom
selection and the canonical oriented representative of its original class. -/
abbrev AffectedFixedCopy (edgeClass : AffectedOriginalClass hpath selection) :=
  FixedCopy (originalSelectedIndices hpath hacyclic
    (canonicalOriginalSegment hpath edgeClass.val)
    (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
    (affectedClass_atoms_nonempty hpath selection edgeClass) selection)

/-- The affected local fixed-form subtype retains its actual new edge identity. -/
abbrev AffectedFixedCutEdge (edgeClass : AffectedOriginalClass hpath selection) :=
  {edge : AffectedClassCutEdge hpath hacyclic selection edgeClass //
    generalCutCarrierEdgeForm hpath hacyclic selection (Sum.inr ⟨edgeClass, edge⟩) =
      .nonemptyEnd .fixed}

/-- No additional fixed output is assumed: local fixed forms are exactly
the previously constructed fixed-copy summand. -/
def affectedFixedCopyEquiv (edgeClass : AffectedOriginalClass hpath selection) :
    AffectedFixedCopy hpath hacyclic selection edgeClass ≃
      AffectedFixedCutEdge hpath hacyclic selection edgeClass :=
  orderedFixedCopyEquiv _ _

theorem affectedFixedCopyEquiv_val (edgeClass : AffectedOriginalClass hpath selection)
    (fixed : AffectedFixedCopy hpath hacyclic selection edgeClass) :
    (affectedFixedCopyEquiv hpath hacyclic selection edgeClass fixed).val = Sum.inr fixed := rfl

/-- Original fixed identities and new class-indexed fixed copies are
independent disjoint summands, even when their incident atoms coincide. -/
abbrev GeneralCutFixedBlocks :=
  Definition73FixedEdge M ⊕
    (Σ edgeClass : AffectedOriginalClass hpath selection,
      AffectedFixedCopy hpath hacyclic selection edgeClass)

/-- The fixed-form part of the actual constructed edge carrier before naming. -/
abbrev GeneralCutFixedCarrier :=
  {edge : GeneralCutEdgeCarrier hpath hacyclic selection //
    generalCutCarrierEdgeForm hpath hacyclic selection edge = .nonemptyEnd .fixed}

/-- Read the exact inherited edge or new affected-class/copy identity. -/
def generalCutFixedBlockDecode :
    GeneralCutFixedCarrier hpath hacyclic selection → GeneralCutFixedBlocks hpath hacyclic selection
  | ⟨Sum.inl untouched, fixedForm⟩ =>
      Sum.inl ⟨untouched.val, (M.mem_fixedEndEdges untouched.val).mpr fixedForm⟩
  | ⟨Sum.inr block, fixedForm⟩ =>
      Sum.inr ⟨block.1,
        (affectedFixedCopyEquiv hpath hacyclic selection block.1).symm ⟨block.2, fixedForm⟩⟩

/-- Reconstruct the actual fixed edge from the same inherited identity or
the same original affected-class/local-copy pair. -/
def generalCutFixedBlockEncode :
    GeneralCutFixedBlocks hpath hacyclic selection → GeneralCutFixedCarrier hpath hacyclic selection
  | Sum.inl original =>
      ⟨Sum.inl (originalFixedUntouched hpath selection original),
        (M.mem_fixedEndEdges original.val).mp original.property⟩
  | Sum.inr block =>
      ⟨Sum.inr ⟨block.1, (affectedFixedCopyEquiv hpath hacyclic selection block.1 block.2).val⟩,
        (affectedFixedCopyEquiv hpath hacyclic selection block.1 block.2).property⟩

theorem generalCutFixedBlockEncode_decode (edge : GeneralCutFixedCarrier hpath hacyclic selection) :
    generalCutFixedBlockEncode hpath hacyclic selection
      (generalCutFixedBlockDecode hpath hacyclic selection edge) = edge := by
  rcases edge with ⟨untouched | ⟨edgeClass, localEdge⟩, fixedForm⟩
  · apply Subtype.ext
    apply congrArg Sum.inl
    apply Subtype.ext
    rfl
  · apply Subtype.ext
    change (Sum.inr ⟨edgeClass,
      (affectedFixedCopyEquiv hpath hacyclic selection edgeClass
        ((affectedFixedCopyEquiv hpath hacyclic selection edgeClass).symm
          ⟨localEdge, fixedForm⟩)).val⟩ : GeneralCutEdgeCarrier hpath hacyclic selection) = _
    rw [Equiv.apply_symm_apply]

theorem generalCutFixedBlockDecode_encode (block : GeneralCutFixedBlocks hpath hacyclic selection) :
    generalCutFixedBlockDecode hpath hacyclic selection
      (generalCutFixedBlockEncode hpath hacyclic selection block) = block := by
  rcases block with original | ⟨edgeClass, fixed⟩
  · apply congrArg Sum.inl
    apply Subtype.ext
    rfl
  · change (Sum.inr ⟨edgeClass,
      (affectedFixedCopyEquiv hpath hacyclic selection edgeClass).symm
        (affectedFixedCopyEquiv hpath hacyclic selection edgeClass fixed)⟩ :
          GeneralCutFixedBlocks hpath hacyclic selection) = _
    rw [Equiv.symm_apply_apply]

/-- Exact pre-naming fixed-edge classification with explicit inverse maps. -/
def generalCutFixedBlockEquiv :
    GeneralCutFixedCarrier hpath hacyclic selection ≃ GeneralCutFixedBlocks hpath hacyclic selection where
  toFun := generalCutFixedBlockDecode hpath hacyclic selection
  invFun := generalCutFixedBlockEncode hpath hacyclic selection
  left_inv := generalCutFixedBlockEncode_decode hpath hacyclic selection
  right_inv := generalCutFixedBlockDecode_encode hpath hacyclic selection

/-- The fixed-form subtype is exactly the literal Definition 7.3 fixed-edge
carrier of the ACTUAL relined cut; naming preserves every derived form. -/
def generalCutFixedNamedEquiv :
    GeneralCutFixedCarrier hpath hacyclic selection ≃
      Definition73FixedEdge (generalCutIncidence hpath hacyclic selection) :=
  (generalCutEdgeNaming hpath hacyclic selection).subtypeEquiv (by
    intro edge
    rw [RawIncidence.mem_fixedEndEdges]
    change generalCutCarrierEdgeForm hpath hacyclic selection edge = .nonemptyEnd .fixed ↔
      (generalCutRaw hpath hacyclic selection).edgeForm
        (generalCutEdgeNaming hpath hacyclic selection edge) = .nonemptyEnd .fixed
    rw [generalCutRaw_edgeForm_named])

theorem generalCutFixedNamedEquiv_val (edge : GeneralCutFixedCarrier hpath hacyclic selection) :
    (generalCutFixedNamedEquiv hpath hacyclic selection edge).val =
      generalCutEdgeNaming hpath hacyclic selection edge.val := rfl

/-- Exact actual fixed carrier: inherited original fixed ends, plus one
actual fixed-copy identity for each local unselected atom in each affected
original maximal class. No phase prescription is imposed. -/
def generalCutFixedEdgeEquiv :
    Definition73FixedEdge (generalCutIncidence hpath hacyclic selection) ≃
      GeneralCutFixedBlocks hpath hacyclic selection :=
  (generalCutFixedNamedEquiv hpath hacyclic selection).symm.trans
    (generalCutFixedBlockEquiv hpath hacyclic selection)

theorem generalCutFixedEdgeEquiv_left_inv
    (edge : Definition73FixedEdge (generalCutIncidence hpath hacyclic selection)) :
    (generalCutFixedEdgeEquiv hpath hacyclic selection).symm
      (generalCutFixedEdgeEquiv hpath hacyclic selection edge) = edge :=
  (generalCutFixedEdgeEquiv hpath hacyclic selection).symm_apply_apply edge

theorem generalCutFixedEdgeEquiv_right_inv (block : GeneralCutFixedBlocks hpath hacyclic selection) :
    generalCutFixedEdgeEquiv hpath hacyclic selection
      ((generalCutFixedEdgeEquiv hpath hacyclic selection).symm block) = block :=
  (generalCutFixedEdgeEquiv hpath hacyclic selection).apply_symm_apply block

/-- The inverse inherited branch names precisely the same ORIGINAL fixed
edge in the untouched summand, not an arbitrary edge with fixed form. -/
theorem generalCutFixedEdgeEquiv_symm_original_val (edge : Definition73FixedEdge M) :
    ((generalCutFixedEdgeEquiv hpath hacyclic selection).symm (Sum.inl edge)).val =
      generalCutEdgeNaming hpath hacyclic selection
        (Sum.inl (originalFixedUntouched hpath selection edge)) := rfl

/-- The inverse new branch names precisely its ORIGINAL affected class
and its actual local fixed copy. -/
theorem generalCutFixedEdgeEquiv_symm_new_val
    (edgeClass : AffectedOriginalClass hpath selection)
    (fixed : AffectedFixedCopy hpath hacyclic selection edgeClass) :
    ((generalCutFixedEdgeEquiv hpath hacyclic selection).symm
      (Sum.inr ⟨edgeClass, fixed⟩)).val =
      generalCutEdgeNaming hpath hacyclic selection
        (Sum.inr ⟨edgeClass, Sum.inr fixed⟩) := rfl

/-- Classifying a genuinely inherited named fixed edge recovers that exact
original fixed-edge subtype. -/
theorem generalCutFixedEdgeEquiv_original (edge : Definition73FixedEdge M) :
    generalCutFixedEdgeEquiv hpath hacyclic selection
      (generalCutFixedNamedEquiv hpath hacyclic selection
        (generalCutFixedBlockEncode hpath hacyclic selection (Sum.inl edge))) =
      Sum.inl edge := by
  simp only [generalCutFixedEdgeEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact generalCutFixedBlockDecode_encode hpath hacyclic selection (Sum.inl edge)

/-- Classifying a new named fixed edge recovers both its original maximal
class and its actual local unselected-atom copy, without losing either tag. -/
theorem generalCutFixedEdgeEquiv_new
    (edgeClass : AffectedOriginalClass hpath selection)
    (fixed : AffectedFixedCopy hpath hacyclic selection edgeClass) :
    generalCutFixedEdgeEquiv hpath hacyclic selection
      (generalCutFixedNamedEquiv hpath hacyclic selection
        (generalCutFixedBlockEncode hpath hacyclic selection (Sum.inr ⟨edgeClass, fixed⟩))) =
      Sum.inr ⟨edgeClass, fixed⟩ := by
  simp only [generalCutFixedEdgeEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact generalCutFixedBlockDecode_encode hpath hacyclic selection (Sum.inr ⟨edgeClass, fixed⟩)

end
end Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutFixedData
