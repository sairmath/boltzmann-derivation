module

public import Boltzmann.Molecule.LayerCutLayerData
public import Boltzmann.Molecule.Labeling

/-!
# Exact lifespan and root-carrier bridges for actual temporal layers

The stored singleton-layer lifespans equal the original numerical
lifespans clipped to this physical layer and its upper boundary.
The occurring-line premise is retained through ExactLayerLine; no
ordering is imposed on an original empty line that does not occur here.

Actual local root identities are explicitly equivalent to the ORIGINAL
crossing-line subtype. The equivalence uses fixed line naming and its
inverse, not external labels or only a cardinality coincidence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- The local start is the original start clipped from below by this layer. -/
theorem layerCutLayerData_startLayer_index_naming (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (line : data.ExactLayerLine layer) :
    ((data.layerCutLayerData h layer linkCount).startLayer
      (data.layerCutLineEquivIdentity layer line)).1 =
      max (data.layers.startLayer line.1).1 layer.1 := by
  rw [data.layerCutLayerData_startLayer_naming, data.layerCutSoleLayer_val]
  exact (max_eq_right ((data.layers.mem_linesOccurringAt layer line.1).mp line.2).1).symm

/-- The local finish is the exact original endpoint clipped at layer+1. -/
theorem layerCutLayerData_finishLayer_index_naming (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (line : data.ExactLayerLine layer) :
    ((data.layerCutLayerData h layer linkCount).finishLayer
      (data.layerCutLineEquivIdentity layer line)).endpointIndex =
      min (data.layers.finishLayer line.1).endpointIndex (layer.1 + 1) := by
  classical
  have occurs := (data.layers.lineOccursAt_iff_endpointIndex line.1 layer).mp
    ((data.layers.mem_linesOccurringAt layer line.1).mp line.2)
  rw [data.layerCutLayerData_finishLayer_naming]
  by_cases crossing : data.layers.LineCrossesAt line.1 layer
  · rw [ite_eq_left crossing]
    change layer.1 + 1 = min (data.layers.finishLayer line.1).endpointIndex (layer.1 + 1)
    exact (min_eq_right
      ((data.layers.lineCrossesAt_iff_endpointIndex line.1 layer).mp crossing).2).symm
  · rw [ite_eq_right crossing]
    change layer.1 = min (data.layers.finishLayer line.1).endpointIndex (layer.1 + 1)
    have notBeyond : ¬ layer.1 + 1 ≤ (data.layers.finishLayer line.1).endpointIndex := by
      intro beyond
      exact crossing ((data.layers.lineCrossesAt_iff_endpointIndex line.1 layer).mpr
        ⟨occurs.1, beyond⟩)
    have endpointEq : (data.layers.finishLayer line.1).endpointIndex = layer.1 := by omega
    rw [endpointEq, min_eq_left (Nat.le_succ _)]

/-- Actual local roots are exactly the original crossing-line identities. -/
noncomputable def layerCutRootEquivCrossing (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ) :
    RootLine (data.layerCutLayerData h layer linkCount) ≃
      {line : data.incidence.Line // line ∈ data.layers.linesCrossingAt layer} where
  toFun root := ⟨((data.layerCutLineEquivIdentity layer).symm root.1).1, by
    apply (data.layers.mem_linesCrossingAt layer _).mpr
    apply (data.layerCutLayerData_isRootLine_naming_iff h layer linkCount
      ((data.layerCutLineEquivIdentity layer).symm root.1)).mp
    simpa only [data.layerCutLineEquivIdentity_apply_symm] using root.2⟩
  invFun line := ⟨data.layerCutLineEquivIdentity layer
      ⟨line.1, data.layers.linesCrossingAt_subset_linesOccurringAt layer line.2⟩, by
    apply (data.layerCutLayerData_isRootLine_naming_iff h layer linkCount _).mpr
    exact (data.layers.mem_linesCrossingAt layer line.1).mp line.2⟩
  left_inv root := by
    apply Subtype.ext
    exact (data.layerCutLineEquivIdentity layer).apply_symm_apply root.1
  right_inv line := by
    apply Subtype.ext
    change ((data.layerCutLineEquivIdentity layer).symm
      (data.layerCutLineEquivIdentity layer
        ⟨line.1, data.layers.linesCrossingAt_subset_linesOccurringAt layer line.2⟩)).1 = line.1
    rw [data.layerCutLineEquivIdentity_symm_apply]

/-- The root equivalence forgets to the exact fixed original line decoder. -/
theorem layerCutRootEquivCrossing_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (root : RootLine (data.layerCutLayerData h layer linkCount)) :
    (data.layerCutRootEquivCrossing h layer linkCount root).1 =
      ((data.layerCutLineEquivIdentity layer).symm root.1).1 := rfl

/-- The inverse names the same original crossing line, retaining its identity. -/
theorem layerCutRootEquivCrossing_symm_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (line : {line : data.incidence.Line // line ∈ data.layers.linesCrossingAt layer}) :
    ((data.layerCutRootEquivCrossing h layer linkCount).symm line).1 =
      data.layerCutLineEquivIdentity layer
        ⟨line.1, data.layers.linesCrossingAt_subset_linesOccurringAt layer line.2⟩ := rfl

/-- Root counting follows only after the explicit actual carrier equivalence. -/
theorem layerCutLayerData_rootLineNumber (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ) :
    (data.layerCutLayerData h layer linkCount).rootLineNumber =
      (data.layers.linesCrossingAt layer).card := by
  classical
  rw [← fintypeCard_rootLine]
  exact (Fintype.card_congr (data.layerCutRootEquivCrossing h layer linkCount)).trans
    (Fintype.card_coe _)

end Boltzmann.Molecule.MoleculeData
