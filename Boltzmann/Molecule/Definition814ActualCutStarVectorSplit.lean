module

public import Boltzmann.Molecule.Definition814OriginalVectorChart
public import Boltzmann.Molecule.Definition812GeneralCutAnchorFree
public import Boltzmann.Molecule.Definition812GeneralCutOrderedCoordinates

/-!
# Actual component-star allocation of the original vector-chain blocks

The two existing exact charts are combined at the level of their LITERAL
edge carriers: original untouched star edges and original affected bonds,
and the actual free/fixed complete-component star edges. Every affected
class has a genuine free bond, witnessed by the already constructed actual
free anchor; no nonempty subset or arbitrary pivot premise is supplied.

The resulting classwise free subset and its exact complement support an
independently constructed selected-chain / translated-copy measure. Empty
ends remain in the untouched free block. Original fixed-end parameters
remain parameters and are not included in either integrated block.

No contact measure, radial constraint, source marginal factorization,
conditional fixed-end density, or complete Proposition 8.14 is asserted.
The singleton-lowest anchor is the existing actual original-bond anchor;
its separate printed external-bottom comparison is not changed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCutStarVectorSplit

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts
open GeneralCutRaw GeneralCutLinePath GeneralCutStarData GeneralCutAnchors
open OriginalVectorChart
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutAnchorFree

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)
local notation "Out" side => MoleculeData.incidence (generalCutOutputData data wellFormed selection side)

/-- Allocation through the EXISTING exact original/output star equivalence.
`true` is the actual free complete-component output, not a new graph choice. -/
def OriginalStarSide (edge : Definition73StarEdge M) : Bool :=
  ((generalCutOutputOriginalStarSumEquiv data wellFormed selection).symm edge).isLeft

/-- Read an actual component star edge using the existing source-label map. -/
def outputOriginalStar : (side : Bool) → Definition73StarEdge (Out side) →
    Definition73StarEdge M
  | true, edge => generalCutOutputOriginalStarSumEquiv data wellFormed selection (Sum.inl edge)
  | false, edge => generalCutOutputOriginalStarSumEquiv data wellFormed selection (Sum.inr edge)

theorem outputOriginalStar_side (side : Bool) (edge : Definition73StarEdge (Out side)) :
    OriginalStarSide data wellFormed selection
      (outputOriginalStar data wellFormed selection side edge) = side := by
  cases side <;> simp [OriginalStarSide, outputOriginalStar]

/-- Source-label allocation agrees with the independently proved actual
whole-cut complete-component predicate. -/
theorem outputOriginalStar_allocation (side : Bool) (edge : Definition73StarEdge (Out side)) :
    decide (GeneralCutEdgeFree data wellFormed selection
      ((generalCutStarEdgeEquiv hp ha selection).symm
        (outputOriginalStar data wellFormed selection side edge)).val) = side := by
  cases side with
  | false =>
      change decide (GeneralCutEdgeFree data wellFormed selection
        ((generalCutStarEdgeEquiv hp ha selection).symm
          (generalCutStarEdgeEquiv hp ha selection
            (generalCutOutputStarSumEquiv data wellFormed selection (Sum.inr edge)))).val) = false
      rw [Equiv.symm_apply_apply, generalCutOutputStarSumEquiv_inr_val]
      exact generalCutOutputEdgeEquiv_allocation data wellFormed selection false edge.val
  | true =>
      change decide (GeneralCutEdgeFree data wellFormed selection
        ((generalCutStarEdgeEquiv hp ha selection).symm
          (generalCutStarEdgeEquiv hp ha selection
            (generalCutOutputStarSumEquiv data wellFormed selection (Sum.inl edge)))).val) = true
      rw [Equiv.symm_apply_apply, generalCutOutputStarSumEquiv_inl_val]
      exact generalCutOutputEdgeEquiv_allocation data wellFormed selection true edge.val

theorem originalStarSide_eq_actual (edge : Definition73StarEdge M) :
    OriginalStarSide data wellFormed selection edge =
      decide (GeneralCutEdgeFree data wellFormed selection
        ((generalCutStarEdgeEquiv hp ha selection).symm edge).val) := by
  obtain ⟨entry, rfl⟩ := (generalCutOutputOriginalStarSumEquiv data wellFormed selection).surjective edge
  cases entry with
  | inl edge =>
      exact (outputOriginalStar_side data wellFormed selection true edge).trans
        (outputOriginalStar_allocation data wellFormed selection true edge).symm
  | inr edge =>
      exact (outputOriginalStar_side data wellFormed selection false edge).trans
        (outputOriginalStar_allocation data wellFormed selection false edge).symm

/-- Exact actual component star carrier, with its original source identity. -/
def outputStarOriginalSubtypeEquiv (side : Bool) :
    Definition73StarEdge (Out side) ≃
      {edge : Definition73StarEdge M // OriginalStarSide data wellFormed selection edge = side} :=
  Equiv.ofBijective
    (fun edge => ⟨outputOriginalStar data wellFormed selection side edge,
      outputOriginalStar_side data wellFormed selection side edge⟩) (by
      constructor
      · intro first second same
        have label := congrArg Subtype.val same
        cases side with
        | false =>
            exact Sum.inr.inj
              ((generalCutOutputOriginalStarSumEquiv data wellFormed selection).injective label)
        | true =>
            exact Sum.inl.inj
              ((generalCutOutputOriginalStarSumEquiv data wellFormed selection).injective label)
      · intro source
        cases side with
        | false =>
            cases decoded : (generalCutOutputOriginalStarSumEquiv data wellFormed selection).symm source.val with
            | inl edge =>
                have impossible := source.property
                simp [OriginalStarSide, decoded] at impossible
            | inr edge =>
                refine ⟨edge, Subtype.ext ?_⟩
                have readback := (generalCutOutputOriginalStarSumEquiv data wellFormed selection).apply_symm_apply source.val
                rw [decoded] at readback
                exact readback
        | true =>
            cases decoded : (generalCutOutputOriginalStarSumEquiv data wellFormed selection).symm source.val with
            | inl edge =>
                refine ⟨edge, Subtype.ext ?_⟩
                have readback := (generalCutOutputOriginalStarSumEquiv data wellFormed selection).apply_symm_apply source.val
                rw [decoded] at readback
                exact readback
            | inr edge =>
                have impossible := source.property
                simp [OriginalStarSide, decoded] at impossible)

/-- Untouched original integrated edges assigned to one actual output. -/
abbrev UntouchedOnSide (side : Bool) :=
  {edge : OriginalUntouchedStar hp selection //
    OriginalStarSide data wellFormed selection
      (originalStarBlockEquiv hp selection (Sum.inl edge)) = side}

/-- A literal original bond assigned to one actual output, in its own class. -/
abbrev BondOnSide (side : Bool) (edgeClass : AffectedOriginalClass hp selection) :=
  {bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val) //
    OriginalStarSide data wellFormed selection
      (originalStarBlockEquiv hp selection (Sum.inr ⟨edgeClass, bond⟩)) = side}

/-- Both independent kinds of original vector coordinates on one output. -/
abbrev StarBlocksOnSide (side : Bool) :=
  UntouchedOnSide data wellFormed selection side ⊕
    (Σ edgeClass : AffectedOriginalClass hp selection,
      BondOnSide data wellFormed selection side edgeClass)

private def blockSubtypeEquiv (side : Bool) :
    StarBlocksOnSide data wellFormed selection side ≃
      {block : OriginalStarBlocks hp selection //
        OriginalStarSide data wellFormed selection (originalStarBlockEquiv hp selection block) = side} where
  toFun
    | Sum.inl edge => ⟨Sum.inl edge.val, edge.property⟩
    | Sum.inr ⟨edgeClass, bond⟩ => ⟨Sum.inr ⟨edgeClass, bond.val⟩, bond.property⟩
  invFun
    | ⟨Sum.inl edge, allocation⟩ => Sum.inl ⟨edge, allocation⟩
    | ⟨Sum.inr ⟨edgeClass, bond⟩, allocation⟩ => Sum.inr ⟨edgeClass, ⟨bond, allocation⟩⟩
  left_inv := by rintro (edge | ⟨edgeClass, bond⟩) <;> rfl
  right_inv := by rintro ⟨edge | ⟨edgeClass, bond⟩, allocation⟩ <;> rfl

/-- Exact sidewise restriction of the already established original chart. -/
def starBlocksOriginalSubtypeEquiv (side : Bool) :
    StarBlocksOnSide data wellFormed selection side ≃
      {edge : Definition73StarEdge M // OriginalStarSide data wellFormed selection edge = side} :=
  (blockSubtypeEquiv data wellFormed selection side).trans
    ((originalStarBlockEquiv hp selection).subtypeEquiv (fun _ => Iff.rfl))

/-- Each genuine component E-star carrier is exactly its untouched block
plus its classwise original-bond blocks. No count-based substitution occurs. -/
def starBlocksOutputEquiv (side : Bool) :
    StarBlocksOnSide data wellFormed selection side ≃ Definition73StarEdge (Out side) :=
  (starBlocksOriginalSubtypeEquiv data wellFormed selection side).trans
    (outputStarOriginalSubtypeEquiv data wellFormed selection side).symm

theorem outputOriginalStar_starBlocks (side : Bool)
    (block : StarBlocksOnSide data wellFormed selection side) :
    outputOriginalStar data wellFormed selection side
      (starBlocksOutputEquiv data wellFormed selection side block) =
        (starBlocksOriginalSubtypeEquiv data wellFormed selection side block).val := by
  exact congrArg Subtype.val
    ((outputStarOriginalSubtypeEquiv data wellFormed selection side).apply_symm_apply
      (starBlocksOriginalSubtypeEquiv data wellFormed selection side block))

/-- The actual component edge reads the same untouched original edge. -/
theorem outputOriginalStar_untouched (side : Bool)
    (edge : UntouchedOnSide data wellFormed selection side) :
    outputOriginalStar data wellFormed selection side
      (starBlocksOutputEquiv data wellFormed selection side (Sum.inl edge)) =
        originalStarBlockEquiv hp selection (Sum.inl edge.val) :=
  outputOriginalStar_starBlocks data wellFormed selection side (Sum.inl edge)

/-- The actual component edge reads the same original bond in the same class. -/
theorem outputOriginalStar_bond (side : Bool)
    (edgeClass : AffectedOriginalClass hp selection)
    (bond : BondOnSide data wellFormed selection side edgeClass) :
    outputOriginalStar data wellFormed selection side
      (starBlocksOutputEquiv data wellFormed selection side (Sum.inr ⟨edgeClass, bond⟩)) =
        originalStarBlockEquiv hp selection (Sum.inr ⟨edgeClass, bond.val⟩) :=
  outputOriginalStar_starBlocks data wellFormed selection side (Sum.inr ⟨edgeClass, bond⟩)

private theorem anchor_originalStar (edgeClass : AffectedOriginalClass hp selection) :
    outputOriginalStar data wellFormed selection true
      (generalCutAnchorFreeStar data wellFormed selection edgeClass) =
        originalStarBlockEquiv hp selection
          (Sum.inr ⟨edgeClass, affectedAnchorBond hp ha selection edgeClass⟩) := by
  apply Subtype.ext
  exact generalCutAnchorFreeStar_original_label data wellFormed selection edgeClass

/-- A witnessed FREE original bond in every actual affected class, including
the endpoint branch. No selected-child nonemptiness is assumed. -/
def freeAnchorBond (edgeClass : AffectedOriginalClass hp selection) :
    BondOnSide data wellFormed selection true edgeClass :=
  ⟨affectedAnchorBond hp ha selection edgeClass, by
    rw [← anchor_originalStar data wellFormed selection edgeClass]
    exact outputOriginalStar_side data wellFormed selection true
      (generalCutAnchorFreeStar data wellFormed selection edgeClass)⟩

/-- The new class witness is precisely the EXISTING actual free star anchor. -/
theorem starBlocksOutputEquiv_freeAnchor (edgeClass : AffectedOriginalClass hp selection) :
    starBlocksOutputEquiv data wellFormed selection true
      (Sum.inr ⟨edgeClass, freeAnchorBond data wellFormed selection edgeClass⟩) =
        generalCutAnchorFreeStar data wellFormed selection edgeClass := by
  apply (outputStarOriginalSubtypeEquiv data wellFormed selection true).injective
  apply Subtype.ext
  exact (outputOriginalStar_bond data wellFormed selection true edgeClass
    (freeAnchorBond data wellFormed selection edgeClass)).trans
      (anchor_originalStar data wellFormed selection edgeClass).symm

/-- The finite free subset is defined by ACTUAL component allocation. -/
def freeBondFinset (edgeClass : AffectedOriginalClass hp selection) :
    Finset (OriginalBond (canonicalOriginalSegment hp edgeClass.val)) :=
  Finset.univ.filter (fun bond => OriginalStarSide data wellFormed selection
    (originalStarBlockEquiv hp selection (Sum.inr ⟨edgeClass, bond⟩)) = true)

theorem mem_freeBondFinset_iff (edgeClass : AffectedOriginalClass hp selection)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val)) :
    bond ∈ freeBondFinset data wellFormed selection edgeClass ↔
      OriginalStarSide data wellFormed selection
        (originalStarBlockEquiv hp selection (Sum.inr ⟨edgeClass, bond⟩)) = true := by
  simp [freeBondFinset]

theorem freeBondFinset_nonempty (edgeClass : AffectedOriginalClass hp selection) :
    (freeBondFinset data wellFormed selection edgeClass).Nonempty := by
  refine ⟨(freeAnchorBond data wellFormed selection edgeClass).val, ?_⟩
  exact (mem_freeBondFinset_iff data wellFormed selection edgeClass _).mpr
    (freeAnchorBond data wellFormed selection edgeClass).property

/-- Literal subset membership and the free component bond subtype coincide. -/
def freeBondFinsetSubtypeEquiv (edgeClass : AffectedOriginalClass hp selection) :
    {bond // bond ∈ freeBondFinset data wellFormed selection edgeClass} ≃
      BondOnSide data wellFormed selection true edgeClass :=
  Equiv.subtypeEquivRight (mem_freeBondFinset_iff data wellFormed selection edgeClass)

/-- The exact complement, not an independently chosen fixed-side carrier. -/
def complementFreeBondSubtypeEquiv (edgeClass : AffectedOriginalClass hp selection) :
    {bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val) //
      bond ∉ freeBondFinset data wellFormed selection edgeClass} ≃
      BondOnSide data wellFormed selection false edgeClass :=
  Equiv.subtypeEquivRight (fun bond => by
    rw [mem_freeBondFinset_iff]
    cases OriginalStarSide data wellFormed selection
      (originalStarBlockEquiv hp selection (Sum.inr ⟨edgeClass, bond⟩)) <;> simp)

/-- Inherited empty ends remain in the untouched FREE block. -/
theorem untouched_empty_on_free (edge : OriginalUntouchedStar hp selection)
    (empty : data.incidence.edgeForm edge.val.val = .emptyEnd) :
    OriginalStarSide data wellFormed selection
      (originalStarBlockEquiv hp selection (Sum.inl edge)) = true := by
  let whole : Definition73StarEdge Whole :=
    generalCutStarNamedEquiv hp ha selection ⟨Sum.inl edge.val, edge.property⟩
  have source : generalCutStarEdgeEquiv hp ha selection whole =
      originalStarBlockEquiv hp selection (Sum.inl edge) := by
    apply Subtype.ext
    exact generalCutStarEdgeEquiv_untouched hp ha selection edge.val edge.property
  rw [originalStarSide_eq_actual, ← source, Equiv.symm_apply_apply]
  apply decide_eq_true
  apply generalCutEdgeFree_of_emptyEnd data wellFormed selection whole.val
  change (generalCutRaw hp ha selection).edgeForm
    (generalCutEdgeNaming hp ha selection (Sum.inl edge.val)) = .emptyEnd
  rw [generalCutRaw_untouched_edgeForm]
  exact empty

/-- Phase blocks on one component retain untouched and classwise bond data. -/
abbrev VectorPhaseBlocksOnSide (d : ℕ) (side : Bool) :=
  (UntouchedOnSide data wellFormed selection side → PhasePoint d) ×
    (∀ edgeClass : AffectedOriginalClass hp selection,
      BondOnSide data wellFormed selection side edgeClass → PhasePoint d)

def vectorStarReader (d : ℕ) (side : Bool)
    (block : VectorPhaseBlocksOnSide data wellFormed selection d side) :
    Definition73StarPhaseConfiguration d (Out side) :=
  fun edge => match (starBlocksOutputEquiv data wellFormed selection side).symm edge with
    | Sum.inl untouched => block.1 untouched
    | Sum.inr affected => block.2 affected.1 affected.2

theorem vectorStarReader_untouched (d : ℕ) (side : Bool)
    (block : VectorPhaseBlocksOnSide data wellFormed selection d side)
    (edge : UntouchedOnSide data wellFormed selection side) :
    vectorStarReader data wellFormed selection d side block
      (starBlocksOutputEquiv data wellFormed selection side (Sum.inl edge)) = block.1 edge := by
  unfold vectorStarReader
  rw [Equiv.symm_apply_apply]

theorem vectorStarReader_bond (d : ℕ) (side : Bool)
    (block : VectorPhaseBlocksOnSide data wellFormed selection d side)
    (edgeClass : AffectedOriginalClass hp selection)
    (bond : BondOnSide data wellFormed selection side edgeClass) :
    vectorStarReader data wellFormed selection d side block
      (starBlocksOutputEquiv data wellFormed selection side (Sum.inr ⟨edgeClass, bond⟩)) =
        block.2 edgeClass bond := by
  unfold vectorStarReader
  rw [Equiv.symm_apply_apply]

def vectorStarUnpack (d : ℕ) (side : Bool)
    (source : Definition73StarPhaseConfiguration d (Out side)) :
    VectorPhaseBlocksOnSide data wellFormed selection d side :=
  (fun edge => source (starBlocksOutputEquiv data wellFormed selection side (Sum.inl edge)),
    fun edgeClass bond => source
      (starBlocksOutputEquiv data wellFormed selection side (Sum.inr ⟨edgeClass, bond⟩)))

theorem vectorStarUnpack_reader (d : ℕ) (side : Bool)
    (block : VectorPhaseBlocksOnSide data wellFormed selection d side) :
    vectorStarUnpack data wellFormed selection d side
      (vectorStarReader data wellFormed selection d side block) = block := by
  apply Prod.ext
  · funext edge
    exact vectorStarReader_untouched data wellFormed selection d side block edge
  · funext edgeClass bond
    exact vectorStarReader_bond data wellFormed selection d side block edgeClass bond

theorem vectorStarReader_unpack (d : ℕ) (side : Bool)
    (source : Definition73StarPhaseConfiguration d (Out side)) :
    vectorStarReader data wellFormed selection d side
      (vectorStarUnpack data wellFormed selection d side source) = source := by
  funext edge
  obtain ⟨entry, rfl⟩ := (starBlocksOutputEquiv data wellFormed selection side).surjective edge
  rcases entry with untouched | ⟨edgeClass, bond⟩
  · rw [vectorStarReader_untouched]
    rfl
  · rw [vectorStarReader_bond]
    rfl

/-- The exact sidewise block chart is measurable in both directions. -/
def vectorStarPhaseEquiv (d : ℕ) (side : Bool) :
    VectorPhaseBlocksOnSide data wellFormed selection d side ≃ᵐ
      Definition73StarPhaseConfiguration d (Out side) where
  toFun := vectorStarReader data wellFormed selection d side
  invFun := vectorStarUnpack data wellFormed selection d side
  left_inv := vectorStarUnpack_reader data wellFormed selection d side
  right_inv := vectorStarReader_unpack data wellFormed selection d side
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun edge => ?_
    change Measurable (fun block : VectorPhaseBlocksOnSide data wellFormed selection d side =>
      vectorStarReader data wellFormed selection d side block edge)
    unfold vectorStarReader
    rcases (starBlocksOutputEquiv data wellFormed selection side).symm edge with untouched | ⟨edgeClass, bond⟩
    · change Measurable (fun block : VectorPhaseBlocksOnSide data wellFormed selection d side =>
        block.1 untouched)
      exact (measurable_pi_apply untouched).comp measurable_fst
    · change Measurable (fun block : VectorPhaseBlocksOnSide data wellFormed selection d side =>
        block.2 edgeClass bond)
      exact (measurable_pi_apply bond).comp ((measurable_pi_apply edgeClass).comp measurable_snd)
  measurable_invFun := by
    apply Measurable.prodMk
    · exact measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    · exact measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun _ => measurable_pi_apply _

/-- The actual free phase at the constructed anchor reads its own exact
class coordinate, ready for the dependent translated-copy kernel. -/
theorem vectorStarReader_freeAnchor (d : ℕ)
    (block : VectorPhaseBlocksOnSide data wellFormed selection d true)
    (edgeClass : AffectedOriginalClass hp selection) :
    vectorStarReader data wellFormed selection d true block
      (generalCutAnchorFreeStar data wellFormed selection edgeClass) =
        block.2 edgeClass (freeAnchorBond data wellFormed selection edgeClass) := by
  rw [← starBlocksOutputEquiv_freeAnchor data wellFormed selection edgeClass]
  exact vectorStarReader_bond data wellFormed selection d true block edgeClass _

/-- Restriction of the EXISTING original block chart to the exact sidewise
subtypes; no coordinate is chosen, identified, or averaged. -/
def restrictOriginalVectorBlocks (d : ℕ) (side : Bool)
    (block : OriginalVectorPhaseBlocks hp selection d) :
    VectorPhaseBlocksOnSide data wellFormed selection d side :=
  (fun edge => block.1 edge.val, fun edgeClass bond => block.2 edgeClass bond.val)

/-- Pointwise commutation with the original chart, before imposing any
vector, collision, or radial constraint. -/
theorem vectorStarReader_restrictOriginal (d : ℕ) (side : Bool)
    (block : OriginalVectorPhaseBlocks hp selection d)
    (edge : Definition73StarEdge (Out side)) :
    vectorStarReader data wellFormed selection d side
        (restrictOriginalVectorBlocks data wellFormed selection d side block) edge =
      originalVectorStarReader hp selection d block
        (outputOriginalStar data wellFormed selection side edge) := by
  obtain ⟨entry, rfl⟩ := (starBlocksOutputEquiv data wellFormed selection side).surjective edge
  rcases entry with untouched | ⟨edgeClass, bond⟩
  · rw [vectorStarReader_untouched, outputOriginalStar_untouched,
      originalVectorStarReader_untouched]
    rfl
  · rw [vectorStarReader_bond, outputOriginalStar_bond,
      originalVectorStarReader_bond]
    rfl

/-- Both sidewise vector charts are EXACTLY the existing original-to-output
phase chart, not a second same-dimensional coordinate convention. -/
theorem vectorStarReader_restrict_pair (d : ℕ)
    (block : OriginalVectorPhaseBlocks hp selection d) :
    (vectorStarReader data wellFormed selection d true
        (restrictOriginalVectorBlocks data wellFormed selection d true block),
      vectorStarReader data wellFormed selection d false
        (restrictOriginalVectorBlocks data wellFormed selection d false block)) =
      generalCutOutputPhaseMeasurableEquiv data wellFormed selection d
        (originalVectorStarReader hp selection d block) := by
  apply Prod.ext
  · funext edge
    have readback := generalCutOutputRealAssociatedMeasurableEquiv_free_phase
      data wellFormed selection d
      (originalVectorStarReader hp selection d block, fun _ => 0) edge
    exact (vectorStarReader_restrictOriginal data wellFormed selection d true block edge).trans
      readback.symm
  · funext edge
    have readback := generalCutOutputRealAssociatedMeasurableEquiv_fixed_phase
      data wellFormed selection d
      (originalVectorStarReader hp selection d block, fun _ => 0) edge
    exact (vectorStarReader_restrictOriginal data wellFormed selection d false block edge).trans
      readback.symm

/-- Every new fixed copy is conditioned at the actual FREE class coordinate
of these blocks. It is not an independently integrated parameter. -/
theorem fixedPhaseFromVectorBlocks_new (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (block : VectorPhaseBlocksOnSide data wellFormed selection d true)
    (edgeClass : AffectedOriginalClass hp selection)
    (copy : GeneralCutFixedData.AffectedFixedCopy hp ha selection edgeClass) :
    generalCutFixedPhaseFromFree data wellFormed selection d originalFixed
        (vectorStarReader data wellFormed selection d true block)
        ((GeneralCutFixedData.generalCutFixedEdgeEquiv hp ha selection).symm
          (Sum.inr ⟨edgeClass, copy⟩)) =
      block.2 edgeClass (freeAnchorBond data wellFormed selection edgeClass) := by
  rw [generalCutFixedPhaseFromFree_new, vectorStarReader_freeAnchor]

/-- The same construction retains each supplied ORIGINAL fixed-end phase
verbatim, even when one of the integrated side carriers is empty. -/
theorem fixedPhaseFromVectorBlocks_original (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (block : VectorPhaseBlocksOnSide data wellFormed selection d true)
    (edge : Definition73FixedEdge M) :
    generalCutFixedPhaseFromFree data wellFormed selection d originalFixed
        (vectorStarReader data wellFormed selection d true block)
        ((GeneralCutFixedData.generalCutFixedEdgeEquiv hp ha selection).symm (Sum.inl edge)) =
      originalFixed edge :=
  generalCutFixedPhaseFromFree_original data wellFormed selection d originalFixed
    (vectorStarReader data wellFormed selection d true block) edge

end
end Boltzmann.Molecule.ActualCutStarVectorSplit
