module

public import Boltzmann.Molecule.Definition818ActualComponentProfileDensity

/-!
# Literal fixed-edge partition of the actual complete components

Exact actual-carrier construction. Restrict the existing actual edgeSigmaEquiv to
fixed-end carriers, using its proved literal edge-form preservation.
The component index still contains every complete component, including
isolated empty-edge components; their fixed-edge fiber is simply empty.

The forward map is the existing fixedEdgeOriginal, and inverse readback
therefore recovers that SAME original fixed edge and supplied parameter.
No fullness, orientation, nonempty-component or source-law premise is used.
This is only the leaf carrier partition, not a cut-tree provenance theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComponentFixedPartition

open ComponentRestrictionConstruction
open ActualComponentCarrierPartition ActualComponentProfileDensity

noncomputable section

private def sigmaSubtypeEquiv {ι : Type*} (β : ι → Type*)
    (predicate : ∀ index, β index → Prop) :
    (Σ index, {value : β index // predicate index value}) ≃
      {point : Σ index, β index // predicate point.1 point.2} where
  toFun point := ⟨⟨point.1, point.2.val⟩, point.2.property⟩
  invFun point := ⟨point.val.1, ⟨point.val.2, point.property⟩⟩
  left_inv point := by rcases point with ⟨index, value, property⟩; rfl
  right_inv point := by rcases point with ⟨⟨index, value⟩, property⟩; rfl

/-- The actual singleton-component fixed edges recover exactly all the
original fixed edges through their existing literal finite-name decoder. -/
def fixedSigmaEquiv (data : MoleculeData) (wellFormed : data.WellFormed) :
    (Σ component : data.incidence.MoleculeComponent,
      Definition73FixedEdge
        (componentRestrictionData data wellFormed {component}).incidence) ≃
      Definition73FixedEdge data.incidence :=
  (sigmaSubtypeEquiv
    (fun component : data.incidence.MoleculeComponent =>
      (componentRestrictionData data wellFormed {component}).incidence.Edge)
    (fun component edge =>
      edge ∈ (componentRestrictionData data wellFormed {component}).incidence.fixedEndEdges)).trans
    ((edgeSigmaEquiv data wellFormed).subtypeEquiv (by
      intro point
      rcases point with ⟨component, edge⟩
      rw [RawIncidence.mem_fixedEndEdges, RawIncidence.mem_fixedEndEdges,
        edgeSigmaEquiv_form]))

/-- The forward map is exactly the already used component fixed-edge
reader, not an independently chosen original fixed edge. -/
theorem fixedSigmaEquiv_apply (data : MoleculeData) (wellFormed : data.WellFormed)
    (component : data.incidence.MoleculeComponent)
    (edge : Definition73FixedEdge
      (componentRestrictionData data wellFormed {component}).incidence) :
    fixedSigmaEquiv data wellFormed ⟨component, edge⟩ =
      fixedEdgeOriginal data wellFormed component edge := rfl

/-- Routing an original fixed edge to its actual component and then
reading that component's original edge recovers the SAME original edge. -/
theorem fixedEdgeOriginal_fixedSigmaEquiv_symm
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (edge : Definition73FixedEdge data.incidence) :
    fixedEdgeOriginal data wellFormed
        ((fixedSigmaEquiv data wellFormed).symm edge).1
        ((fixedSigmaEquiv data wellFormed).symm edge).2 = edge := by
  rw [← fixedSigmaEquiv_apply]
  exact (fixedSigmaEquiv data wellFormed).apply_symm_apply edge

/-- The inverse also preserves the specified component fixed edge,
including its component identity, not only its original phase value. -/
theorem fixedSigmaEquiv_symm_fixedEdgeOriginal
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (component : data.incidence.MoleculeComponent)
    (edge : Definition73FixedEdge
      (componentRestrictionData data wellFormed {component}).incidence) :
    (fixedSigmaEquiv data wellFormed).symm
        (fixedEdgeOriginal data wellFormed component edge) = ⟨component, edge⟩ := by
  rw [← fixedSigmaEquiv_apply]
  exact (fixedSigmaEquiv data wellFormed).symm_apply_apply ⟨component, edge⟩

/-- The actual inherited fixed tuple at the routed component reads the
specified supplied original coordinate for every dimension and tuple. -/
theorem fixedRestriction_fixedSigmaEquiv_symm
    (data : MoleculeData) (wellFormed : data.WellFormed) (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (edge : Definition73FixedEdge data.incidence) :
    fixedRestriction data wellFormed d fixed
        ((fixedSigmaEquiv data wellFormed).symm edge).1
        ((fixedSigmaEquiv data wellFormed).symm edge).2 = fixed edge := by
  change fixed (fixedEdgeOriginal data wellFormed
    ((fixedSigmaEquiv data wellFormed).symm edge).1
    ((fixedSigmaEquiv data wellFormed).symm edge).2) = fixed edge
  rw [fixedEdgeOriginal_fixedSigmaEquiv_symm]

end

end Boltzmann.Molecule.ActualComponentFixedPartition
