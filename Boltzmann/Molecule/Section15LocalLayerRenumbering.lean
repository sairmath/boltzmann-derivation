module

public import Boltzmann.Molecule.AssociatedTopologicalReduction

/-!
# Exact local-layer renumbering for the Section 15 source

Source: Definitions 3.1 and 3.22, equation (3.10), and Remark 3.24.
The auxiliary molecule uses local layer j = k - ellLo + 1 on the SAME
raw incidence and initial links. Its physical atoms, bonds, ends, lines,
root sentinel and original edge forms are not changed. The layer map is
an actual equivalence, not a replacement of the original source carrier.

This supplies the previously missing carrier-level local-clock operation.
It does not change the prescribed first-band convention, create a global
history oracle, or identify a selectively prescribed trajectory with E.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open scoped NNReal

/-- The exact number of displayed source layers, now starting at one. -/
def section15LocalLayerBounds (bounds : LayerBounds) : LayerBounds :=
  ⟨1, bounds.ellHi - bounds.ellLo + 1, by omega⟩

/-- Translate physical layer indices, with a proved inverse on both carriers. -/
def section15LocalLayerEquiv (bounds : LayerBounds) :
    AtomLayer bounds ≃ AtomLayer (section15LocalLayerBounds bounds) where
  toFun layer := ⟨layer.1 - bounds.ellLo + 1, Finset.mem_Icc.mpr
    ⟨by dsimp [section15LocalLayerBounds]; omega,
      by have upper := layer.le_upper; dsimp [section15LocalLayerBounds]; omega⟩⟩
  invFun layer := ⟨layer.1 - 1 + bounds.ellLo, Finset.mem_Icc.mpr (by
    have lower := layer.lower_le
    have upper := layer.le_upper
    dsimp [section15LocalLayerBounds] at lower upper
    have ordered := bounds.nonempty
    omega)⟩
  left_inv layer := by apply Subtype.ext; have lower := layer.lower_le; dsimp; omega
  right_inv layer := by
    apply Subtype.ext
    have lower := layer.lower_le
    dsimp [section15LocalLayerBounds] at lower ⊢
    omega

/-- Physical endpoints are translated; root remains the SAME root sentinel. -/
def section15LocalFinish (bounds : LayerBounds) :
    FinishLayer bounds → FinishLayer (section15LocalLayerBounds bounds)
  | .physical layer => .physical (section15LocalLayerEquiv bounds layer)
  | .rootSentinel => .rootSentinel

theorem section15LocalLayerEquiv_le_iff (bounds : LayerBounds)
    (first second : AtomLayer bounds) :
    (section15LocalLayerEquiv bounds first).1 ≤ (section15LocalLayerEquiv bounds second).1 ↔
      first.1 ≤ second.1 := by
  have firstLower := first.lower_le
  have secondLower := second.lower_le
  change first.1 - bounds.ellLo + 1 ≤ second.1 - bounds.ellLo + 1 ↔ _
  omega

theorem section15LocalFinish_contains_iff (bounds : LayerBounds)
    (finish : FinishLayer bounds) (layer : AtomLayer bounds) :
    (section15LocalFinish bounds finish).Contains (section15LocalLayerEquiv bounds layer) ↔
      finish.Contains layer := by
  cases finish with
  | physical last => exact section15LocalLayerEquiv_le_iff bounds layer last
  | rootSentinel => rfl

namespace MoleculeData

/-- Same original incidence and initial-link identities, exact local layers. -/
def section15LocalLayers (data : MoleculeData) : MoleculeData where
  incidence := data.incidence
  layers :=
    { bounds := section15LocalLayerBounds data.layers.bounds
      atomLayer := section15LocalLayerEquiv data.layers.bounds ∘ data.layers.atomLayer
      startLayer := section15LocalLayerEquiv data.layers.bounds ∘ data.layers.startLayer
      finishLayer := section15LocalFinish data.layers.bounds ∘ data.layers.finishLayer }
  links := data.links

/-- All core well-formedness fields follow; initial links are never reset. -/
theorem section15LocalLayers_wellFormed (data : MoleculeData) (wf : data.WellFormed) :
    data.section15LocalLayers.WellFormed := by
  refine
    { linePathWellFormed := wf.linePathWellFormed
      atomsHaveTwoTopPorts := wf.atomsHaveTwoTopPorts
      atomsHaveTwoBottomPorts := wf.atomsHaveTwoBottomPorts
      parentAcyclic := wf.parentAcyclic
      layerWellFormed := ⟨?_, ?_⟩
      initialLinkWellFormed := ⟨wf.linkEnds_injective, ?_, ?_⟩ }
  · intro parent child related
    exact (section15LocalLayerEquiv_le_iff _ _ _).mpr (wf.parentLayersMonotone related)
  · intro atom line incident
    exact ⟨(section15LocalLayerEquiv_le_iff _ _ _).mpr (wf.atomsWithinLifespans incident).1,
      (section15LocalFinish_contains_iff _ _ _).mpr (wf.atomsWithinLifespans incident).2⟩
  · intro _link
    rfl
  · intro link endpoint incident
    have start := wf.linkStartsAtOne link endpoint incident
    have lower := wf.ellLo_eq_one_of_link link
    change (data.layers.startLayer (data.incidence.lineOfEdge endpoint.1)).1 = 1 at start
    change (data.layers.startLayer (data.incidence.lineOfEdge endpoint.1)).1 -
      data.layers.bounds.ellLo + 1 = 1
    exact by omega

/-- The root set is unchanged on the SAME original particle lines. -/
theorem section15LocalLayers_rootLines (data : MoleculeData) :
    data.section15LocalLayers.layers.rootLines = data.layers.rootLines := by
  change (data.incidence.lineFinset.filter fun line =>
    section15LocalFinish data.layers.bounds (data.layers.finishLayer line) = .rootSentinel) =
      data.layers.rootLines
  ext line
  simp only [LayerData.rootLines, Finset.mem_filter, LayerData.IsRootLine]
  cases original : data.layers.finishLayer line <;>
    simp [section15LocalFinish]

/-- Every original layer's atom set is exactly its translated layer's set. -/
theorem section15LocalLayers_atomsAt (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :
    data.section15LocalLayers.layers.atomsAt (section15LocalLayerEquiv _ layer) =
      data.layers.atomsAt layer := by
  change (data.incidence.atomFinset.filter fun atom =>
    section15LocalLayerEquiv _ (data.layers.atomLayer atom) = section15LocalLayerEquiv _ layer) =
      data.incidence.atomFinset.filter (fun atom => data.layers.atomLayer atom = layer)
  simp only [Equiv.apply_eq_iff_eq]

/-- Its ordinary horizon is the ORIGINAL associated duration, without
rounding the source query or changing tau. -/
theorem section15LocalLayers_horizon (data : MoleculeData) (tau : ℝ≥0) :
    reductionHorizon data.section15LocalLayers tau = associatedTransportTime data tau := rfl

/-- The local physical band is precisely the source's shifted band. -/
theorem section15LocalLayers_window (data : MoleculeData) (tau : ℝ≥0)
    (layer : AtomLayer data.layers.bounds) :
    layerTimeWindow tau (section15LocalLayerEquiv _ layer) =
      associatedLayerTimeWindow data tau layer := by
  simp [layerTimeWindow, section15LocalLayerEquiv, associatedLayerTimeWindow]

end MoleculeData
end Boltzmann.Molecule
