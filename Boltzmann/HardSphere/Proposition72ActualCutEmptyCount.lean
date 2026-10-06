module

public import Boltzmann.HardSphere.Proposition72ActualCutLineDecoding
public import Boltzmann.Molecule.LayerInducedEmptyRoots

/-!
# The full actual cut empty-edge count is charged to original layer roots

The actual cut's empty edges are exactly its already constructed induced
empty-line slots. The existing Definition 3.20(1b) theorem embeds every
such line into the original layer crossing carrier. Consequently the
extra empty-edge count in the actual incidence code is at most the original
s_layer, including zero, with no omitted atom-free carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
noncomputable section

/-- Every induced empty-line identity is precisely one actual cut empty
edge, and every actual cut empty edge is one of these original slots. -/
def proposition72ActualCutEmptyEdgeEquiv (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    M.data.LayerEmptyEdge layer ≃ Proposition72EmptyEdge (M.layerCut layer) := by
  let name : M.data.LayerEmptyEdge layer → Proposition72EmptyEdge (M.layerCut layer) :=
    fun line => ⟨M.data.layerCutEdgeEquivIdentity layer (Sum.inr line),
      M.data.layerCutRawIncidence_edgeForm_inducedEmpty M.wellFormed layer
        (M.data.layerCutInitialLinkCount layer) line⟩
  apply Equiv.ofBijective name
  constructor
  · intro first second same
    exact Sum.inr.inj ((M.data.layerCutEdgeEquivIdentity layer).injective
      (congrArg Subtype.val same))
  · intro target
    obtain ⟨edge, named⟩ := (M.data.layerCutEdgeEquivIdentity layer).surjective target.1
    have form : M.data.layerCutEdgeForm layer edge = .emptyEnd := by
      have read := M.data.layerCutRawIncidence_edgeForm_naming M.wellFormed layer
        (M.data.layerCutInitialLinkCount layer) edge
      exact read.symm.trans ((congrArg (M.layerCut layer).data.incidence.edgeForm named).trans target.2)
    obtain ⟨line, rfl⟩ := (M.data.layerCutEdgeForm_eq_emptyEnd_iff M.wellFormed layer edge).mp form
    exact ⟨line, Subtype.ext named⟩

/-- The count added to the actual cut code is at most the ORIGINAL
Definition 7.1 crossing number, using the existing induced-empty root map. -/
theorem proposition72ActualCutEmptyCount_le_crossing (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (clauseB : M.data.Definition320ClauseBAt M.wellFormed layer) :
    Fintype.card (Proposition72EmptyEdge (M.layerCut layer)) ≤ M.layerCrossingNumber layer := by
  calc
    _ = Fintype.card (M.data.LayerEmptyEdge layer) :=
      (Fintype.card_congr (proposition72ActualCutEmptyEdgeEquiv M layer)).symm
    _ ≤ Fintype.card (M.data.ExactLayerCrossingLine layer) :=
      Fintype.card_le_of_injective _
        (M.data.inducedEmptyLineEmbeddingCrossing M.wellFormed layer clauseB).injective
    _ = M.layerCrossingNumber layer := Fintype.card_coe _

/-- The actual new empty-count coordinate lies in its complete finite
choice carrier of size s_layer+1, including the zero-root case. -/
def proposition72ActualCutEmptyCountCode (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (clauseB : M.data.Definition320ClauseBAt M.wellFormed layer) :
    Fin (M.layerCrossingNumber layer + 1) :=
  ⟨Fintype.card (Proposition72EmptyEdge (M.layerCut layer)),
    Nat.lt_succ_of_le (proposition72ActualCutEmptyCount_le_crossing M layer clauseB)⟩

/-- Reading this bounded coordinate gives exactly the empty-edge count
already stored by the actual incidence decoder. -/
theorem proposition72ActualCutEmptyCountCode_readback (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (clauseB : M.data.Definition320ClauseBAt M.wellFormed layer) :
    (proposition72ActualCutEmptyCountCode M layer clauseB).1 =
      (proposition72ActualCutIncidenceCode M layer).2 := rfl

end
end Boltzmann.HardSphere
