module

public import Boltzmann.Estimates.ActualConnectedBlockSize
public import Boltzmann.Molecule.ActualAlternatingForestPartition
public import Boltzmann.Molecule.Cutting.ToyCutOutputGraph

/-!
# Actual feedback blocks retain their original layer component

Locked arXiv:2408.07818v3, printed92--94, Figure17 and (9.97)--(9.99).
The split-deletion output has the existing literal original-atom decoder.
Its injectivity preserves each block cardinality, and the proved exact
parent readback transports every path INSIDE the block to its decoded
original image. Consequently each block produced by the actual alternating
partition is preconnected in the original native layer cut and satisfies
the local cap from clauses (1a) and (1c).

The selection is arbitrary: the geometric transport in particular applies
to the proved C-only feedback choice, without requiring C-only as an extra
geometric premise. BlockProperties is exactly the property returned by
ActualFeedbackCommonClockPrefactor for its SAME constructed pieces. No
new connectivity, target regularity, global atom-count or size hypothesis
is substituted for that proved property. Clause (1b) is not used.

Only atom blocks are decoded. Existing split particle lines and all empty
edges remain unchanged; no claim identifies an isolated empty-edge
component with an atom block. The real-power corollary bounds each native
block by the explicit source cap, not the total number of original atoms.
No clock, measure, prefactor or complete Proposition9.8 claim is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFeedbackBlockComponent

open Classical ActualAlternatingForestPartition

noncomputable section

/-- Literal decoding preserves cardinality and transports connectivity
inside any actual selected-output block to its original induced graph. -/
theorem decoded_block_card_and_preconnected
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (selected : Finset data.incidence.Atom)
    (block : Finset (data.toyCutOutput wellFormed selected true).incidence.Atom)
    (connected : ((data.toyCutOutput wellFormed selected true).incidence.bondSimpleGraph
      block).Preconnected) :
    let decoded := block.image (fun atom =>
      (data.toyCutOutputAtoms wellFormed selected true atom).1)
    decoded.card = block.card ∧ (data.incidence.bondSimpleGraph decoded).Preconnected := by
  let output := data.toyCutOutput wellFormed selected true
  let decode : output.incidence.Atom → data.incidence.Atom := fun atom =>
    (data.toyCutOutputAtoms wellFormed selected true atom).1
  let decoded := block.image decode
  change decoded.card = block.card ∧ (data.incidence.bondSimpleGraph decoded).Preconnected
  have injective : Function.Injective decode := by
    intro first second equal
    exact (data.toyCutOutputAtoms wellFormed selected true).injective (Subtype.ext equal)
  let graphMap : output.incidence.bondSimpleGraph block →g
      data.incidence.bondSimpleGraph decoded := {
    toFun := fun atom => ⟨decode atom.1, Finset.mem_image.mpr ⟨atom.1, atom.2, rfl⟩⟩
    map_rel' := by
      intro first second adjacent
      have relation := (output.incidence.bondSimpleGraph_adj block first second).mp adjacent
      apply (data.incidence.bondSimpleGraph_adj decoded _ _).mpr
      refine ⟨?_, ?_⟩
      · intro equal
        apply relation.1
        apply Subtype.ext
        exact injective (congrArg (fun atom : data.incidence.AtomIn decoded => atom.1) equal)
      · rcases relation.2 with forward | backward
        · exact Or.inl ((data.toyCutOutput_parent wellFormed selected true
            first.1 second.1).mp forward)
        · exact Or.inr ((data.toyCutOutput_parent wellFormed selected true
            second.1 first.1).mp backward)
  }
  refine ⟨Finset.card_image_of_injective block injective, ?_⟩
  intro first second
  obtain ⟨firstNative, firstMember, firstReadback⟩ := Finset.mem_image.mp first.2
  obtain ⟨secondNative, secondMember, secondReadback⟩ := Finset.mem_image.mp second.2
  have path := (connected ⟨firstNative, firstMember⟩ ⟨secondNative, secondMember⟩).map graphMap
  have firstEqual : graphMap ⟨firstNative, firstMember⟩ = first :=
    Subtype.ext firstReadback
  have secondEqual : graphMap ⟨secondNative, secondMember⟩ = second :=
    Subtype.ext secondReadback
  rw [firstEqual, secondEqual] at path
  exact path

/-- Every actual feedback/forest block in an original layer obeys that
layer's local source cap. Its connectivity is read from BlockProperties,
not assumed for its decoded original carrier. -/
theorem card_actual_layer_feedback_block_le
    (M : LabeledMolecule) (parameters : MoleculeData.Definition320Parameters)
    (layer : AtomLayer M.data.layers.bounds)
    (clauseA : MoleculeData.ExactDefinition320ClauseAAt parameters M.data M.wellFormed layer)
    (clauseC : M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (selected : Finset (M.layerCut layer).data.incidence.Atom)
    (entry : Bool × Finset ((M.layerCut layer).data.toyCutOutput
      (M.layerCut layer).wellFormed selected true).incidence.Atom)
    (properties : BlockProperties ((M.layerCut layer).data.toyCutOutput
      (M.layerCut layer).wellFormed selected true).incidence entry) :
    entry.2.card ≤ parameters.clusterCap layer.1 ^ 2 * (1 + parameters.recollisionCap) +
      parameters.clusterCap layer.1 := by
  let decoded := entry.2.image (fun atom => ((M.layerCut layer).data.toyCutOutputAtoms
    (M.layerCut layer).wellFormed selected true atom).1)
  have transport := decoded_block_card_and_preconnected
    (M.layerCut layer).data (M.layerCut layer).wellFormed selected entry.2 properties.2.1
  have connected : ((M.layerCut layer).data.incidence.bondSimpleGraph decoded).Preconnected :=
    transport.2
  calc
    entry.2.card = decoded.card := transport.1.symm
    _ ≤ _ := ActualConnectedBlockSize.card_connected_actual_layer_block_le
      M parameters layer clauseA clauseC decoded connected

/-- The actual per-block input required by finite factorial cancellation.
Only the explicit local cap is compared to the real-power scale. -/
theorem card_actual_layer_feedback_block_le_real_power
    (M : LabeledMolecule) (parameters : MoleculeData.Definition320Parameters)
    (layer : AtomLayer M.data.layers.bounds)
    (clauseA : MoleculeData.ExactDefinition320ClauseAAt parameters M.data M.wellFormed layer)
    (clauseC : M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (selected : Finset (M.layerCut layer).data.incidence.Atom)
    (entry : Bool × Finset ((M.layerCut layer).data.toyCutOutput
      (M.layerCut layer).wellFormed selected true).incidence.Atom)
    (properties : BlockProperties ((M.layerCut layer).data.toyCutOutput
      (M.layerCut layer).wellFormed selected true).incidence entry)
    (L K : ℝ)
    (scale : ((parameters.clusterCap layer.1 ^ 2 * (1 + parameters.recollisionCap) +
      parameters.clusterCap layer.1 : ℕ) : ℝ) ≤ L ^ K) :
    (entry.2.card : ℝ) ≤ L ^ K := by
  have bound := card_actual_layer_feedback_block_le
    M parameters layer clauseA clauseC selected entry properties
  have cast : (entry.2.card : ℝ) ≤
      ((parameters.clusterCap layer.1 ^ 2 * (1 + parameters.recollisionCap) +
        parameters.clusterCap layer.1 : ℕ) : ℝ) := by exact_mod_cast bound
  exact cast.trans scale

end

end Boltzmann.Molecule.ActualFeedbackBlockComponent
