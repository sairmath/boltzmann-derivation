module

public import Boltzmann.HardSphere.Proposition72AdjacentLayerMatchingCount

/-!
# The matching read from two actual consecutive layer cuts

Source: Proposition 7.2, proof part 3, printed p.63 of arXiv:2408.07818v3.
The two selected subsets use the existing complete layer-cut line names.
Their matching is induced by the original crossing-line identity, including
empty lines. Its decoder retains that identity exactly. The counted carrier
keeps every alternative subset and bijection, not only the chosen reader.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
noncomputable section

private def embeddingRangeEquiv {α β : Type*} [Fintype α] (embed : α ↪ β) :
    α ≃ (Finset.univ.map embed : Finset β) := by
  classical
  exact Equiv.ofBijective
    (fun input => ⟨embed input, Finset.mem_map.mpr ⟨input, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ equal => embed.injective (congrArg Subtype.val equal), by
      rintro ⟨output, member⟩
      obtain ⟨input, _, same⟩ := Finset.mem_map.mp member
      exact ⟨input, Subtype.ext same⟩⟩

private def lowerName (data : MoleculeData)
    (previous current : AtomLayer data.layers.bounds)
    (adjacent : previous.1 + 1 = current.1) :
    data.ExactLayerCrossingLine previous ↪
      Identity .line (Fintype.card (data.ExactLayerLine previous)) where
  toFun line := data.layerCutLineEquivIdentity previous
    ((data.exactLayerCrossingLineEquivAdjacentPair previous current adjacent line).1.1)
  inj' := by
    intro first second same
    apply Subtype.ext
    have decoded := congrArg (fun name =>
      ((data.layerCutLineEquivIdentity previous).symm name).1) same
    simpa only [Equiv.symm_apply_apply,
      MoleculeData.exactLayerCrossingLineEquivAdjacentPair_lower] using decoded

private def upperName (data : MoleculeData)
    (previous current : AtomLayer data.layers.bounds)
    (adjacent : previous.1 + 1 = current.1) :
    data.ExactLayerCrossingLine previous ↪
      Identity .line (Fintype.card (data.ExactLayerLine current)) where
  toFun line := data.layerCutLineEquivIdentity current
    ((data.exactLayerCrossingLineEquivAdjacentPair previous current adjacent line).1.2)
  inj' := by
    intro first second same
    apply Subtype.ext
    have decoded := congrArg (fun name =>
      ((data.layerCutLineEquivIdentity current).symm name).1) same
    simpa only [Equiv.symm_apply_apply,
      MoleculeData.exactLayerCrossingLineEquivAdjacentPair_upper] using decoded

/-- The full choice carrier on the actual layer-cut line identities. -/
abbrev Proposition72AdjacentLayerMatchingChoice (data : MoleculeData)
    (previous current : AtomLayer data.layers.bounds) (s : ℕ) :=
  Proposition72MatchingChoice
    (Finset.univ : Finset (Identity .line (Fintype.card (data.ExactLayerLine previous))))
    (Finset.univ : Finset (Identity .line (Fintype.card (data.ExactLayerLine current)))) s

/-- Read both subsets and their genuine matching from the same original
crossing lines, using the existing literal cut naming maps. -/
def proposition72ActualAdjacentLayerMatching (data : MoleculeData)
    (previous current : AtomLayer data.layers.bounds)
    (adjacent : previous.1 + 1 = current.1) :
    Proposition72AdjacentLayerMatchingChoice data previous current
      (data.layers.linesCrossingAt previous).card := by
  classical
  let lower := lowerName data previous current adjacent
  let upper := upperName data previous current adjacent
  refine ⟨⟨Finset.univ.map lower, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩,
    ⟨Finset.univ.map upper, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩,
    (embeddingRangeEquiv lower).symm.trans (embeddingRangeEquiv upper)⟩ <;>
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_coe]

/-- Decoding the matched upper and lower cut names gives the SAME original
particle line. This is a structural reader, not a cardinality-only match. -/
theorem proposition72ActualAdjacentLayerMatching_decode (data : MoleculeData)
    (previous current : AtomLayer data.layers.bounds)
    (adjacent : previous.1 + 1 = current.1)
    (line : (proposition72ActualAdjacentLayerMatching data previous current adjacent).1.1) :
    ((data.layerCutLineEquivIdentity current).symm
      (((proposition72ActualAdjacentLayerMatching data previous current adjacent).2.2 line).1)).1 =
      ((data.layerCutLineEquivIdentity previous).symm line.1).1 := by
  have same := congrArg (fun name =>
    ((data.layerCutLineEquivIdentity previous).symm name).1)
    (congrArg Subtype.val
      ((embeddingRangeEquiv (lowerName data previous current adjacent)).apply_symm_apply line))
  change ((data.layerCutLineEquivIdentity previous).symm
      (lowerName data previous current adjacent
        ((embeddingRangeEquiv (lowerName data previous current adjacent)).symm line))).1 = _ at same
  change ((data.layerCutLineEquivIdentity current).symm
      (upperName data previous current adjacent
        ((embeddingRangeEquiv (lowerName data previous current adjacent)).symm line))).1 = _
  simpa only [lowerName, upperName, Function.Embedding.coeFn_mk,
    Equiv.symm_apply_apply,
    MoleculeData.exactLayerCrossingLineEquivAdjacentPair_lower,
    MoleculeData.exactLayerCrossingLineEquivAdjacentPair_upper] using same

/-- Bound the WHOLE matching carrier containing the actual reader, retaining
the two choices and all factorially many bijections. -/
theorem proposition72AdjacentLayerMatchingChoice_card_le (data : MoleculeData)
    (previous current : AtomLayer data.layers.bounds) (s : ℕ) :
    Nat.card (Proposition72AdjacentLayerMatchingChoice data previous current s) ≤
      ((data.layers.linesOccurringAt previous).card *
        (data.layers.linesOccurringAt current).card) ^ s := by
  simpa only [Proposition72AdjacentLayerMatchingChoice, Finset.card_univ,
    Identity.card, Fintype.card_coe] using
    proposition72MatchingChoice_card_le_mul_pow
      (Finset.univ : Finset (Identity .line (Fintype.card (data.ExactLayerLine previous))))
      (Finset.univ : Finset (Identity .line (Fintype.card (data.ExactLayerLine current)))) s

end
end Boltzmann.HardSphere
