module

public import Boltzmann.Molecule.Definition83GeneralCutComponents
public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization

/-!
# Exact summed carriers of the two actual general-cut outputs

The two independently constructed complete-component restrictions have
disjoint and exhaustive actual edge carriers. Their edge decoders therefore
assemble to the SAME whole-cut edge carrier. The canonical realization
preserves edge forms, so restriction of this exact bijection gives the
corresponding sums of integrated star edges and fixed parameter edges.
Atoms similarly assemble to the original atom carrier.

Every forward reader identifies the actual constructed whole-cut edge or
original atom. Empty edges remain in the free output and in the integrated
carrier. No cardinality equality is used to construct an equivalence.
Initial links are not part of this carrier statement: cross-side links
remain only in the whole cut. In particular no linked disjoint-union,
fixed-phase prescription, SAME-Q, singular-measure or operator identity is
asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.GeneralCutOutputCarriers

open RawIncidence.OvSegment GeneralCutData GeneralCutComponents

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The existing complement-sum equivalence, with the two exact Boolean
fiber predicates used by the constructed output carriers. -/
private def boolPartitionEquiv {α : Type*} (side : α → Bool) :
    {value : α // side value = true} ⊕ {value : α // side value = false} ≃ α :=
  (Equiv.sumCongr (Equiv.refl {value : α // side value = true})
    (Equiv.subtypeEquivRight (fun value => by
      show side value = false ↔ ¬ side value = true
      cases side value <;> simp))).trans
    (Equiv.sumCompl fun value => side value = true)

variable (data : MoleculeData) (wellFormed : data.WellFormed)
variable (selection : Finset data.incidence.Atom)

/-- The output edge decoder is the inverse of the actual canonical
restriction realization, with only its allocation proof re-expressed. -/
theorem generalCutOutputEdgeEquiv_val (side : Bool)
    (edge : (generalCutOutputData data wellFormed selection side).incidence.Edge) :
    (generalCutOutputEdgeEquiv data wellFormed selection side edge).val =
      ((generalCutOutputRealization data wellFormed selection side).edgeEquiv.symm edge).val := rfl

/-- Edge forms are read through the actual realization, not assumed from
the equality of the carrier cardinalities. -/
theorem generalCutOutputEdgeEquiv_edgeForm (side : Bool)
    (edge : (generalCutOutputData data wellFormed selection side).incidence.Edge) :
    (generalCutData data wellFormed selection).incidence.edgeForm
        (generalCutOutputEdgeEquiv data wellFormed selection side edge).val =
      (generalCutOutputData data wellFormed selection side).incidence.edgeForm edge := by
  rw [generalCutOutputEdgeEquiv_val]
  have form := (generalCutOutputRealization data wellFormed selection side).edgeForm_map
    ((generalCutOutputRealization data wellFormed selection side).edgeEquiv.symm edge)
  simpa only [Equiv.apply_symm_apply] using form.symm

/-- Every decoded output edge lies in its proved allocation fiber. -/
theorem generalCutOutputEdgeEquiv_allocation (side : Bool)
    (edge : (generalCutOutputData data wellFormed selection side).incidence.Edge) :
    decide (GeneralCutEdgeFree data wellFormed selection
      (generalCutOutputEdgeEquiv data wellFormed selection side edge).val) = side :=
  (generalCutOutputEdgeEquiv data wellFormed selection side edge).property

/-- Exact sum of the two actual standalone edge carriers. -/
def generalCutOutputEdgeSumEquiv :
    (generalCutOutputData data wellFormed selection true).incidence.Edge ⊕
        (generalCutOutputData data wellFormed selection false).incidence.Edge ≃
      (generalCutData data wellFormed selection).incidence.Edge :=
  (Equiv.sumCongr
    (generalCutOutputEdgeEquiv data wellFormed selection true)
    (generalCutOutputEdgeEquiv data wellFormed selection false)).trans
      (boolPartitionEquiv fun edge => decide (GeneralCutEdgeFree data wellFormed selection edge))

/-- The free summand reads its exact constructed whole-cut edge. -/
theorem generalCutOutputEdgeSumEquiv_inl
    (edge : (generalCutOutputData data wellFormed selection true).incidence.Edge) :
    generalCutOutputEdgeSumEquiv data wellFormed selection (Sum.inl edge) =
      (generalCutOutputEdgeEquiv data wellFormed selection true edge).val := rfl

/-- The fixed summand reads its exact constructed whole-cut edge. -/
theorem generalCutOutputEdgeSumEquiv_inr
    (edge : (generalCutOutputData data wellFormed selection false).incidence.Edge) :
    generalCutOutputEdgeSumEquiv data wellFormed selection (Sum.inr edge) =
      (generalCutOutputEdgeEquiv data wellFormed selection false edge).val := rfl

/-- A whole-cut edge allocated free is reconstructed in the actual free
output by the inverse of that same edge decoder. -/
theorem generalCutOutputEdgeSumEquiv_symm_of_free
    (edge : (generalCutData data wellFormed selection).incidence.Edge)
    (free : GeneralCutEdgeFree data wellFormed selection edge) :
    (generalCutOutputEdgeSumEquiv data wellFormed selection).symm edge =
      Sum.inl ((generalCutOutputEdgeEquiv data wellFormed selection true).symm
        ⟨edge, decide_eq_true free⟩) := by
  apply (generalCutOutputEdgeSumEquiv data wellFormed selection).injective
  rw [Equiv.apply_symm_apply, generalCutOutputEdgeSumEquiv_inl, Equiv.apply_symm_apply]

/-- A whole-cut edge allocated fixed is reconstructed in the actual fixed
output without replacing its constructed edge identity. -/
theorem generalCutOutputEdgeSumEquiv_symm_of_not_free
    (edge : (generalCutData data wellFormed selection).incidence.Edge)
    (fixed : ¬ GeneralCutEdgeFree data wellFormed selection edge) :
    (generalCutOutputEdgeSumEquiv data wellFormed selection).symm edge =
      Sum.inr ((generalCutOutputEdgeEquiv data wellFormed selection false).symm
        ⟨edge, decide_eq_false fixed⟩) := by
  apply (generalCutOutputEdgeSumEquiv data wellFormed selection).injective
  rw [Equiv.apply_symm_apply, generalCutOutputEdgeSumEquiv_inr, Equiv.apply_symm_apply]

/-- Integrated-edge membership is preserved by the actual decoder,
including empty edges and excluding every fixed end. -/
theorem generalCutOutputEdgeEquiv_star_iff (side : Bool)
    (edge : (generalCutOutputData data wellFormed selection side).incidence.Edge) :
    edge ∈ (generalCutOutputData data wellFormed selection side).incidence.starEdges ↔
      (generalCutOutputEdgeEquiv data wellFormed selection side edge).val ∈
        (generalCutData data wellFormed selection).incidence.starEdges := by
  rw [RawIncidence.mem_starEdges, RawIncidence.mem_starEdges,
    generalCutOutputEdgeEquiv_edgeForm]

/-- Fixed-parameter-edge membership is likewise preserved exactly. -/
theorem generalCutOutputEdgeEquiv_fixed_iff (side : Bool)
    (edge : (generalCutOutputData data wellFormed selection side).incidence.Edge) :
    edge ∈ (generalCutOutputData data wellFormed selection side).incidence.fixedEndEdges ↔
      (generalCutOutputEdgeEquiv data wellFormed selection side edge).val ∈
        (generalCutData data wellFormed selection).incidence.fixedEndEdges := by
  rw [RawIncidence.mem_fixedEndEdges, RawIncidence.mem_fixedEndEdges,
    generalCutOutputEdgeEquiv_edgeForm]

/-- The actual integrated carrier of the whole cut is exactly the sum of
the actual integrated carriers of its two standalone outputs. -/
def generalCutOutputStarSumEquiv :
    Definition73StarEdge (generalCutOutputData data wellFormed selection true).incidence ⊕
        Definition73StarEdge (generalCutOutputData data wellFormed selection false).incidence ≃
      Definition73StarEdge (generalCutData data wellFormed selection).incidence :=
  (Equiv.subtypeSum (p := fun edge => match edge with
    | Sum.inl edge => edge ∈ (generalCutOutputData data wellFormed selection true).incidence.starEdges
    | Sum.inr edge => edge ∈ (generalCutOutputData data wellFormed selection false).incidence.starEdges)).symm.trans
      ((generalCutOutputEdgeSumEquiv data wellFormed selection).subtypeEquiv (by
        intro edge
        cases edge with
        | inl edge => exact generalCutOutputEdgeEquiv_star_iff data wellFormed selection true edge
        | inr edge => exact generalCutOutputEdgeEquiv_star_iff data wellFormed selection false edge))

/-- The free-output integrated variable reads the same actual whole-cut edge. -/
theorem generalCutOutputStarSumEquiv_inl_val
    (edge : Definition73StarEdge (generalCutOutputData data wellFormed selection true).incidence) :
    (generalCutOutputStarSumEquiv data wellFormed selection (Sum.inl edge)).val =
      (generalCutOutputEdgeEquiv data wellFormed selection true edge.val).val := rfl

/-- The fixed-output integrated variable reads the same actual whole-cut edge;
being in the fixed output does not make every one of its edges a fixed end. -/
theorem generalCutOutputStarSumEquiv_inr_val
    (edge : Definition73StarEdge (generalCutOutputData data wellFormed selection false).incidence) :
    (generalCutOutputStarSumEquiv data wellFormed selection (Sum.inr edge)).val =
      (generalCutOutputEdgeEquiv data wellFormed selection false edge.val).val := rfl

/-- Both genuine inverse identities of the integrated carrier equivalence. -/
theorem generalCutOutputStarSumEquiv_left_inv
    (edge : Definition73StarEdge (generalCutOutputData data wellFormed selection true).incidence ⊕
      Definition73StarEdge (generalCutOutputData data wellFormed selection false).incidence) :
    (generalCutOutputStarSumEquiv data wellFormed selection).symm
      (generalCutOutputStarSumEquiv data wellFormed selection edge) = edge :=
  (generalCutOutputStarSumEquiv data wellFormed selection).symm_apply_apply edge

theorem generalCutOutputStarSumEquiv_right_inv
    (edge : Definition73StarEdge (generalCutData data wellFormed selection).incidence) :
    generalCutOutputStarSumEquiv data wellFormed selection
      ((generalCutOutputStarSumEquiv data wellFormed selection).symm edge) = edge :=
  (generalCutOutputStarSumEquiv data wellFormed selection).apply_symm_apply edge

/-- The same exact edge partition also splits the fixed parameter carrier.
It prescribes no values for those parameters. -/
def generalCutOutputFixedSumEquiv :
    Definition73FixedEdge (generalCutOutputData data wellFormed selection true).incidence ⊕
        Definition73FixedEdge (generalCutOutputData data wellFormed selection false).incidence ≃
      Definition73FixedEdge (generalCutData data wellFormed selection).incidence :=
  (Equiv.subtypeSum (p := fun edge => match edge with
    | Sum.inl edge => edge ∈ (generalCutOutputData data wellFormed selection true).incidence.fixedEndEdges
    | Sum.inr edge => edge ∈ (generalCutOutputData data wellFormed selection false).incidence.fixedEndEdges)).symm.trans
      ((generalCutOutputEdgeSumEquiv data wellFormed selection).subtypeEquiv (by
        intro edge
        cases edge with
        | inl edge => exact generalCutOutputEdgeEquiv_fixed_iff data wellFormed selection true edge
        | inr edge => exact generalCutOutputEdgeEquiv_fixed_iff data wellFormed selection false edge))

/-- Every fixed parameter of the free output keeps its actual whole-cut identity. -/
theorem generalCutOutputFixedSumEquiv_inl_val
    (edge : Definition73FixedEdge (generalCutOutputData data wellFormed selection true).incidence) :
    (generalCutOutputFixedSumEquiv data wellFormed selection (Sum.inl edge)).val =
      (generalCutOutputEdgeEquiv data wellFormed selection true edge.val).val := rfl

/-- Every fixed parameter of the fixed output keeps its actual whole-cut identity. -/
theorem generalCutOutputFixedSumEquiv_inr_val
    (edge : Definition73FixedEdge (generalCutOutputData data wellFormed selection false).incidence) :
    (generalCutOutputFixedSumEquiv data wellFormed selection (Sum.inr edge)).val =
      (generalCutOutputEdgeEquiv data wellFormed selection false edge.val).val := rfl

theorem generalCutOutputFixedSumEquiv_left_inv
    (edge : Definition73FixedEdge (generalCutOutputData data wellFormed selection true).incidence ⊕
      Definition73FixedEdge (generalCutOutputData data wellFormed selection false).incidence) :
    (generalCutOutputFixedSumEquiv data wellFormed selection).symm
      (generalCutOutputFixedSumEquiv data wellFormed selection edge) = edge :=
  (generalCutOutputFixedSumEquiv data wellFormed selection).symm_apply_apply edge

theorem generalCutOutputFixedSumEquiv_right_inv
    (edge : Definition73FixedEdge (generalCutData data wellFormed selection).incidence) :
    generalCutOutputFixedSumEquiv data wellFormed selection
      ((generalCutOutputFixedSumEquiv data wellFormed selection).symm edge) = edge :=
  (generalCutOutputFixedSumEquiv data wellFormed selection).apply_symm_apply edge

/-- The two actual output atom carriers give exactly the original atoms. -/
def generalCutOutputAtomSumEquiv :
    (generalCutOutputData data wellFormed selection true).incidence.Atom ⊕
        (generalCutOutputData data wellFormed selection false).incidence.Atom ≃
      data.incidence.Atom :=
  (Equiv.sumCongr
    (generalCutOutputAtomEquiv data wellFormed selection true)
    (generalCutOutputAtomEquiv data wellFormed selection false)).trans
      (boolPartitionEquiv fun atom => decide (atom ∈ selection))

theorem generalCutOutputAtomSumEquiv_inl
    (atom : (generalCutOutputData data wellFormed selection true).incidence.Atom) :
    generalCutOutputAtomSumEquiv data wellFormed selection (Sum.inl atom) =
      (generalCutOutputAtomEquiv data wellFormed selection true atom).val := rfl

theorem generalCutOutputAtomSumEquiv_inr
    (atom : (generalCutOutputData data wellFormed selection false).incidence.Atom) :
    generalCutOutputAtomSumEquiv data wellFormed selection (Sum.inr atom) =
      (generalCutOutputAtomEquiv data wellFormed selection false atom).val := rfl

end
end Boltzmann.Molecule.MoleculeData.GeneralCutOutputCarriers
