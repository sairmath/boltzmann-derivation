module

public import Boltzmann.HardSphere.Proposition72ActualMatchingInterface

/-!
# The actual complete matching graph recovers same-original-line incidence

For arbitrary actual adjacent cuts, a pair belongs to the counted graph
exactly when its two cut identities decode to the same original raw line.
Thus equality of actual graph coordinates proves both directions of the
same-line relation needed for whole-line reconstruction. No regular-source,
root-presence, interface square or whole recovery conclusion is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule
noncomputable section

/-- Membership in the complete actual graph is EXACT original line identity,
including occurrences which are empty in one or both adjacent pieces. -/
theorem proposition72ActualMatchingGraph_mem_iff_owner
    (M : LabeledMolecule) (previous current : AtomLayer M.data.layers.bounds)
    (adjacent : previous.1 + 1 = current.1) {α β : Type*}
    (left : (M.layerCut previous).data.incidence.Line ≃ α)
    (right : (M.layerCut current).data.incidence.Line ≃ β)
    (lower : (M.layerCut previous).data.incidence.Line)
    (upper : (M.layerCut current).data.incidence.Line) :
    (left lower, right upper) ∈ proposition72MatchingGraph
      (proposition72ActualAdjacentLayerMatching M.data previous current adjacent) left right ↔
    ((M.data.layerCutLineEquivIdentity previous).symm lower).1 =
      ((M.data.layerCutLineEquivIdentity current).symm upper).1 := by
  constructor
  · intro member
    obtain ⟨input, _, pair⟩ := Finset.mem_image.mp member
    have first := left.injective (congrArg Prod.fst pair)
    have second := right.injective (congrArg Prod.snd pair)
    have decoded := proposition72ActualAdjacentLayerMatching_decode M.data previous current adjacent input
    rw [first, second] at decoded
    exact decoded.symm
  · intro same
    let oldLower := (M.data.layerCutLineEquivIdentity previous).symm lower
    let oldUpper := (M.data.layerCutLineEquivIdentity current).symm upper
    have occursLower := (M.data.layers.mem_linesOccurringAt previous oldLower.1).mp oldLower.2
    have occursUpper : M.data.layers.LineOccursAt oldLower.1 current := by
      rw [show oldLower.1 = oldUpper.1 from same]
      exact (M.data.layers.mem_linesOccurringAt current oldUpper.1).mp oldUpper.2
    have crossing := (M.data.lineCrossesAt_iff_occursAt_and_occursAt_next previous current
      adjacent oldLower.1).mpr ⟨occursLower, occursUpper⟩
    have root : (M.layerCut previous).data.layers.IsRootLine lower := by
      change (M.data.layerCutLayerData M.wellFormed previous
        (M.data.layerCutInitialLinkCount previous)).IsRootLine lower
      have named := (M.data.layerCutLayerData_isRootLine_naming_iff M.wellFormed previous
        (M.data.layerCutInitialLinkCount previous) oldLower).mpr crossing
      simpa only [oldLower, Equiv.apply_symm_apply] using named
    let input : (proposition72ActualAdjacentLayerMatching M.data previous current adjacent).1.1 :=
      ⟨lower, (proposition72ActualAdjacentMatching_lower_iff_root M previous current adjacent lower).mpr root⟩
    have partner : ((proposition72ActualAdjacentLayerMatching M.data previous current adjacent).2.2 input).1 = upper := by
      apply (M.data.layerCutLineEquivIdentity current).symm.injective
      apply Subtype.ext
      exact (proposition72ActualAdjacentLayerMatching_decode M.data previous current adjacent input).trans same
    have member := proposition72MatchingGraph_pair_mem
      (proposition72ActualAdjacentLayerMatching M.data previous current adjacent) left right input
    rw [partner] at member
    exact member

/-- Equal complete graph coordinates recover the SAME original owner
relation under the decoded two cut-line maps, in BOTH directions. -/
theorem proposition72ActualMatchingGraphs_eq_owner_iff
    (M N : LabeledMolecule)
    (previousM currentM : AtomLayer M.data.layers.bounds)
    (previousN currentN : AtomLayer N.data.layers.bounds)
    (adjacentM : previousM.1 + 1 = currentM.1) (adjacentN : previousN.1 + 1 = currentN.1)
    {α β : Type*}
    (leftM : (M.layerCut previousM).data.incidence.Line ≃ α)
    (rightM : (M.layerCut currentM).data.incidence.Line ≃ β)
    (leftN : (N.layerCut previousN).data.incidence.Line ≃ α)
    (rightN : (N.layerCut currentN).data.incidence.Line ≃ β)
    (same : proposition72MatchingGraph (proposition72ActualAdjacentLayerMatching M.data previousM currentM adjacentM) leftM rightM =
      proposition72MatchingGraph (proposition72ActualAdjacentLayerMatching N.data previousN currentN adjacentN) leftN rightN)
    (lower : (M.layerCut previousM).data.incidence.Line)
    (upper : (M.layerCut currentM).data.incidence.Line) :
    ((M.data.layerCutLineEquivIdentity previousM).symm lower).1 =
        ((M.data.layerCutLineEquivIdentity currentM).symm upper).1 ↔
      ((N.data.layerCutLineEquivIdentity previousN).symm (leftN.symm (leftM lower))).1 =
        ((N.data.layerCutLineEquivIdentity currentN).symm (rightN.symm (rightM upper))).1 := by
  rw [← proposition72ActualMatchingGraph_mem_iff_owner M previousM currentM adjacentM leftM rightM lower upper, same]
  simpa only [Equiv.apply_symm_apply] using
    proposition72ActualMatchingGraph_mem_iff_owner N previousN currentN adjacentN leftN rightN
      (leftN.symm (leftM lower)) (rightN.symm (rightM upper))

end
end Boltzmann.HardSphere
