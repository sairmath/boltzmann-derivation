module

public import Boltzmann.Molecule.ExactDefinition320

/-!
# Exact non-root line decomposition in equation (5.89)

The first identity in equation (5.89), printed page 58, decomposes the
non-root particle lines of the merged molecule over its physical layers.  A
global non-root line belongs to the summand indexed by its physical finish
layer; inside that layer it occurs but does not cross to the next layer.

This file records that statement as an explicit equivalence of literal line
carriers.  The proof uses the all-particle-line lifespan boundary pointwise,
so atom-free lines are retained.  Forward and inverse transport preserve the
raw line identity and the separate Definition-3.3 physical label.  No
cardinality or aggregate identity is used to infer a termwise fact.

This is only the first carrier decomposition in (5.89).  It does not
construct the equation-(5.88) incidence gluing, the second tagged carrier,
or a global Definition-3.20 representative.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace MoleculeData

/-- One exact layer line which does not cross beyond the selected layer. -/
abbrev Equation589NoncrossingLayerLine (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :=
  {line : data.ExactLayerLine layer //
    line.1 ∉ data.layers.linesCrossingAt layer}

/-- The literal tagged carrier on the right of the first identity in (5.89). -/
abbrev Equation589TaggedNoncrossingLayerLine (data : MoleculeData) :=
  Σ layer : AtomLayer data.layers.bounds,
    data.Equation589NoncrossingLayerLine layer

/-- Transport between layer fibers leaves the literal raw line unchanged. -/
theorem equation589NoncrossingLayerLine_cast_rawLine
    (data : MoleculeData) {first second : AtomLayer data.layers.bounds}
    (hlayer : first = second)
    (line : data.Equation589NoncrossingLayerLine first) :
    ((hlayer ▸ line : data.Equation589NoncrossingLayerLine second).1.1) =
      line.1.1 := by
  cases hlayer
  rfl

/-- The physical finish layer of a global non-root line. -/
def equation589NonrootFinishLayer (data : MoleculeData)
    (line : NonrootLine data.layers) : AtomLayer data.layers.bounds :=
  match hfinish : data.layers.finishLayer line.1 with
  | .physical layer => layer
  | .rootSentinel => (line.2 hfinish).elim

/-- A non-root line's stored finish value is exactly its selected physical
finish layer. -/
theorem finishLayer_eq_physical_equation589NonrootFinishLayer
    (data : MoleculeData) (line : NonrootLine data.layers) :
    data.layers.finishLayer line.1 =
      .physical (data.equation589NonrootFinishLayer line) := by
  unfold equation589NonrootFinishLayer
  split
  · assumption
  · contradiction

/-- A covered non-root line occurs in its physical finish layer. -/
theorem lineOccursAt_equation589NonrootFinishLayer
    (data : MoleculeData)
    (hcoverage : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (line : NonrootLine data.layers) :
    data.layers.LineOccursAt line.1
      (data.equation589NonrootFinishLayer line) := by
  let finish := data.equation589NonrootFinishLayer line
  have hfinish : data.layers.finishLayer line.1 = .physical finish :=
    data.finishLayer_eq_physical_equation589NonrootFinishLayer line
  refine ⟨?_, ?_⟩
  · simpa [hfinish, FinishLayer.Contains] using hcoverage line.1
  · rw [hfinish]
    exact Nat.le_refl (data.equation589NonrootFinishLayer line).1

/-- A non-root line does not cross beyond its physical finish layer. -/
theorem not_lineCrossesAt_equation589NonrootFinishLayer
    (data : MoleculeData) (line : NonrootLine data.layers) :
    ¬ data.layers.LineCrossesAt line.1
      (data.equation589NonrootFinishLayer line) := by
  intro hcrossing
  have hstrict := hcrossing.2
  rw [data.finishLayer_eq_physical_equation589NonrootFinishLayer line]
    at hstrict
  exact Nat.lt_irrefl _ hstrict

/-- Send a non-root line to the physical layer where it finishes. -/
def equation589NonrootLineToTaggedNoncrossingLayerLine
    (data : MoleculeData)
    (hcoverage : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (line : NonrootLine data.layers) :
    data.Equation589TaggedNoncrossingLayerLine :=
  ⟨data.equation589NonrootFinishLayer line,
    ⟨⟨line.1,
      (data.layers.mem_linesOccurringAt _ line.1).mpr
        (data.lineOccursAt_equation589NonrootFinishLayer hcoverage line)⟩,
      fun hcrossing =>
        data.not_lineCrossesAt_equation589NonrootFinishLayer line
          ((data.layers.mem_linesCrossingAt _ line.1).mp hcrossing)⟩⟩

@[simp] theorem equation589NonrootLineToTaggedNoncrossingLayerLine_layer
    (data : MoleculeData)
    (hcoverage : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (line : NonrootLine data.layers) :
    (data.equation589NonrootLineToTaggedNoncrossingLayerLine
      hcoverage line).1 = data.equation589NonrootFinishLayer line :=
  rfl

@[simp] theorem equation589NonrootLineToTaggedNoncrossingLayerLine_rawLine
    (data : MoleculeData)
    (hcoverage : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (line : NonrootLine data.layers) :
    (data.equation589NonrootLineToTaggedNoncrossingLayerLine
      hcoverage line).2.1.1 = line.1 :=
  rfl

/-- Occurring but not crossing at a layer identifies that layer pointwise as
the physical finish layer. -/
theorem equation589NonrootFinishLayer_eq_of_occurs_not_crosses
    (data : MoleculeData) (line : NonrootLine data.layers)
    (layer : AtomLayer data.layers.bounds)
    (hoccurring : data.layers.LineOccursAt line.1 layer)
    (hnotCrossing : ¬ data.layers.LineCrossesAt line.1 layer) :
    data.equation589NonrootFinishLayer line = layer := by
  let finish := data.equation589NonrootFinishLayer line
  have hfinish : data.layers.finishLayer line.1 = .physical finish :=
    data.finishLayer_eq_physical_equation589NonrootFinishLayer line
  have hlayer_le_finish : layer.1 ≤ finish.1 := by
    simpa [hfinish, FinishLayer.Contains] using hoccurring.2
  have hfinish_le_layer : finish.1 ≤ layer.1 := by
    by_contra hnot
    have hlayer_lt_finish : layer.1 < finish.1 := Nat.lt_of_not_ge hnot
    exact hnotCrossing ⟨hoccurring.1, by
      simpa [hfinish, FinishLayer.StrictlyAfter] using hlayer_lt_finish⟩
  apply Subtype.ext
  exact Nat.le_antisymm hfinish_le_layer hlayer_le_finish

/-- Forgetting the layer tag recovers a global non-root line pointwise. -/
def equation589TaggedNoncrossingLayerLineToNonrootLine
    (data : MoleculeData)
    (tagged : data.Equation589TaggedNoncrossingLayerLine) :
    NonrootLine data.layers := by
  refine ⟨tagged.2.1.1, ?_⟩
  intro hroot
  apply tagged.2.2
  apply (data.layers.mem_linesCrossingAt tagged.1 tagged.2.1.1).mpr
  have hoccurring :=
    (data.layers.mem_linesOccurringAt tagged.1 tagged.2.1.1).mp
      tagged.2.1.2
  refine ⟨hoccurring.1, ?_⟩
  rw [LayerData.IsRootLine] at hroot
  rw [hroot]
  trivial

@[simp] theorem equation589TaggedNoncrossingLayerLineToNonrootLine_rawLine
    (data : MoleculeData)
    (tagged : data.Equation589TaggedNoncrossingLayerLine) :
    (data.equation589TaggedNoncrossingLayerLineToNonrootLine tagged).1 =
      tagged.2.1.1 :=
  rfl

/-- The source-exact carrier equivalence behind the first identity in (5.89).

It uses the all-line lifespan boundary pointwise, including for atom-free
non-root lines; no cardinality identity is used. -/
def equation589NonrootLineEquivTaggedNoncrossingLayerLine
    (data : MoleculeData)
    (hcoverage : data.layers.AllParticleLinesHaveNonemptyLifespan) :
    NonrootLine data.layers ≃
      data.Equation589TaggedNoncrossingLayerLine where
  toFun := data.equation589NonrootLineToTaggedNoncrossingLayerLine hcoverage
  invFun := data.equation589TaggedNoncrossingLayerLineToNonrootLine
  left_inv line := by
    apply Subtype.ext
    rfl
  right_inv tagged := by
    rcases tagged with ⟨layer, ⟨⟨line, hoccurringMem⟩, hnotCrossingMem⟩⟩
    have hoccurring : data.layers.LineOccursAt line layer :=
      (data.layers.mem_linesOccurringAt layer line).mp hoccurringMem
    let source : NonrootLine data.layers :=
      data.equation589TaggedNoncrossingLayerLineToNonrootLine
        ⟨layer, ⟨⟨line, hoccurringMem⟩, hnotCrossingMem⟩⟩
    have hfinish : data.equation589NonrootFinishLayer source = layer :=
      data.equation589NonrootFinishLayer_eq_of_occurs_not_crosses
        source layer hoccurring
        (fun hcrossing => hnotCrossingMem
          ((data.layers.mem_linesCrossingAt layer line).mpr hcrossing))
    apply Sigma.eq hfinish
    apply Subtype.ext
    apply Subtype.ext
    exact data.equation589NoncrossingLayerLine_cast_rawLine hfinish _

@[simp] theorem equation589NonrootLineEquivTaggedNoncrossingLayerLine_layer
    (data : MoleculeData)
    (hcoverage : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (line : NonrootLine data.layers) :
    (data.equation589NonrootLineEquivTaggedNoncrossingLayerLine
      hcoverage line).1 = data.equation589NonrootFinishLayer line :=
  rfl

@[simp] theorem equation589NonrootLineEquivTaggedNoncrossingLayerLine_rawLine
    (data : MoleculeData)
    (hcoverage : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (line : NonrootLine data.layers) :
    (data.equation589NonrootLineEquivTaggedNoncrossingLayerLine
      hcoverage line).2.1.1 = line.1 :=
  rfl

theorem equation589NonrootLineEquivTaggedNoncrossingLayerLine_finishLayer
    (data : MoleculeData)
    (hcoverage : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (line : NonrootLine data.layers) :
    data.layers.finishLayer line.1 =
      .physical
        (data.equation589NonrootLineEquivTaggedNoncrossingLayerLine
          hcoverage line).1 :=
  data.finishLayer_eq_physical_equation589NonrootFinishLayer line

theorem equation589NonrootLineEquivTaggedNoncrossingLayerLine_symm_rawLine
    (data : MoleculeData)
    (hcoverage : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (tagged : data.Equation589TaggedNoncrossingLayerLine) :
    ((data.equation589NonrootLineEquivTaggedNoncrossingLayerLine
      hcoverage).symm tagged).1 = tagged.2.1.1 :=
  rfl

end MoleculeData

/-- Forward carrier transport preserves the literal Definition-3.3 label. -/
@[simp] theorem equation589NonrootLineEquivTaggedNoncrossingLayerLine_label
    (M : LabeledMolecule)
    (hcoverage : M.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (line : NonrootLine M.data.layers) :
    M.labels
        ((M.data.equation589NonrootLineEquivTaggedNoncrossingLayerLine
          hcoverage line).2.1.1) =
      M.labels line.1 :=
  rfl

/-- Inverse carrier transport also preserves the literal Definition-3.3
label, rather than identifying labels with raw line identities. -/
theorem equation589NonrootLineEquivTaggedNoncrossingLayerLine_symm_label
    (M : LabeledMolecule)
    (hcoverage : M.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (tagged : M.data.Equation589TaggedNoncrossingLayerLine) :
    M.labels
        ((M.data.equation589NonrootLineEquivTaggedNoncrossingLayerLine
          hcoverage).symm tagged).1 =
      M.labels tagged.2.1.1 :=
  rfl

end

end Boltzmann.Molecule
