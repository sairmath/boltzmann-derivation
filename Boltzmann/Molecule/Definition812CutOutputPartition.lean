module

public import Boltzmann.Molecule.Definition812CutStarCoordinates
public import Boltzmann.Molecule.Cutting.ToyCutOperationReader

/-!
# Exact ordinary-cut integration carriers and variable volumes

Locked source: arXiv:2408.07818v3, Definition 8.3(1), Definition 8.12(2),
and the carrier/prefactor step of Proposition 8.14, printed pages 68--73.
The existing actual cut, relining and standalone component naming are used.
Its paper interpretation here is the C-only case, not the general O-segment
surgery of Definition 8.3(2). Algebraic carrier lemmas may require less than
C-only input; they do not identify that construction with the general cut.

Original integrated edges, inherited fixed parameters, empty edges, signed
real atom clocks and integer epsilon exponents are retained. A crossing
bond has exactly one integrated free copy; its fixed copy reads the same
phase and is NOT independently integrated. Ordinary Lebesgue coordinate
volume is not the singular contact distribution. No full operator Fubini,
whole-time-domain factorization, physical acceptance or Proposition 8.14
closure is asserted. See docs/CUT_INTEGRATION_CARRIERS_C540.md.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Classical

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

private abbrev wholeCut := data.incidence.toyCutIncidence selection
private abbrev sideCut (side : Bool) := (data.toyCutOutput wellFormed selection side).incidence
private abbrev edges (side : Bool) :=
  data.incidence.toyCutOutputEdgeEquiv selection (data.toyCutLayers wellFormed selection)
    (data.toyCutLinks wellFormed selection) (data.toyCutData_wellFormed wellFormed selection) side

/-- A standalone output's integrated edges are precisely the integrated
whole-cut edges on its actual side,via the EXISTING component naming. -/
def toyCutOutputStarEdgeEquiv (side : Bool) :
    Definition73StarEdge (sideCut data wellFormed selection side) ≃
      {edge : Definition73StarEdge (wholeCut data selection) //
        (data.incidence.toyCutEdgeEquiv selection edge.val).val.2 = side} := by
  let e := edges data wellFormed selection side
  have star (edge : (sideCut data wellFormed selection side).Edge) :
      edge ∈ (sideCut data wellFormed selection side).starEdges ↔
        (e edge).val ∈ (wholeCut data selection).starEdges := by
    simp only [RawIncidence.mem_starEdges, RawIncidence.toyCutOutput_edgeForm]
    rfl
  refine
    { toFun := fun edge => ⟨⟨(e edge.val).val, (star edge.val).mp edge.property⟩,
        (e edge.val).property⟩
      invFun := fun edge => ⟨e.symm ⟨edge.val.val, edge.property⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [star, Equiv.apply_symm_apply]
    exact edge.val.property
  · intro edge
    apply Subtype.ext
    exact e.symm_apply_apply edge.val
  · intro edge
    apply Subtype.ext
    apply Subtype.ext
    change (e (e.symm ⟨edge.val.val, edge.property⟩)).val = edge.val.val
    exact congrArg Subtype.val (e.apply_symm_apply ⟨edge.val.val, edge.property⟩)

/-- Literal disjoint union of the two standalone outputs' E-star carriers.
A newly fixed crossing copy belongs to neither integration block;its free
copy occurs exactly once. Empty ends stay on the actual free side. -/
def toyCutOutputStarSumEquiv :
    Definition73StarEdge (sideCut data wellFormed selection true) ⊕
      Definition73StarEdge (sideCut data wellFormed selection false) ≃
        Definition73StarEdge data.incidence := by
  let predicate := fun edge : Definition73StarEdge (wholeCut data selection) =>
    (data.incidence.toyCutEdgeEquiv selection edge.val).val.2 = true
  let falseBridge :
      {edge : Definition73StarEdge (wholeCut data selection) //
        (data.incidence.toyCutEdgeEquiv selection edge.val).val.2 = false} ≃
      {edge : Definition73StarEdge (wholeCut data selection) // ¬ predicate edge} :=
    Equiv.subtypeEquivRight (fun edge => by
      dsimp only [predicate]
      cases (data.incidence.toyCutEdgeEquiv selection edge.val).val.2 <;> simp)
  exact (Equiv.sumCongr
    (data.toyCutOutputStarEdgeEquiv wellFormed selection true)
    ((data.toyCutOutputStarEdgeEquiv wellFormed selection false).trans falseBridge)).trans
      ((Equiv.sumCompl predicate).trans
        (data.incidence.toyCutStarEdgeEquiv selection wellFormed.linePathWellFormed))

/-- The sum bridge reads the same original edge for the actual free output. -/
theorem toyCutOutputStarSumEquiv_inl
    (edge : Definition73StarEdge (sideCut data wellFormed selection true)) :
    (data.toyCutOutputStarSumEquiv wellFormed selection (Sum.inl edge)).val =
      data.toyCutOutputEdgeOriginal wellFormed selection true edge.val := rfl

/-- The sum bridge reads the same original edge for the actual fixed remainder. -/
theorem toyCutOutputStarSumEquiv_inr
    (edge : Definition73StarEdge (sideCut data wellFormed selection false)) :
    (data.toyCutOutputStarSumEquiv wellFormed selection (Sum.inr edge)).val =
      data.toyCutOutputEdgeOriginal wellFormed selection false edge.val := rfl

/-- Exact E-star counting follows from the actual disjoint carrier bridge. -/
theorem toyCutOutput_starEdges_card_add :
    (sideCut data wellFormed selection true).starEdges.card +
      (sideCut data wellFormed selection false).starEdges.card = data.incidence.starEdges.card := by
  simpa only [Fintype.card_sum, fintypeCard_definition73StarEdge] using
    Fintype.card_congr (data.toyCutOutputStarSumEquiv wellFormed selection)

/-- The actual standalone atom blocks partition the original atoms;no
cloning,discarding,or equal-cardinality replacement enters the construction. -/
def toyCutOutputAtomSumEquiv :
    (sideCut data wellFormed selection true).Atom ⊕
      (sideCut data wellFormed selection false).Atom ≃ data.incidence.Atom :=
  (Equiv.sumCongr
    ((data.toyCutOutputAtoms wellFormed selection true).trans
      (Equiv.subtypeEquivRight (fun _ => decide_eq_true_iff)))
    ((data.toyCutOutputAtoms wellFormed selection false).trans
      (Equiv.subtypeEquivRight (fun _ => decide_eq_false_iff_not)))).trans
    (Equiv.sumCompl (fun atom => atom ∈ selection))

/-- Actual atom counts add because the source identity maps form a partition. -/
theorem toyCutOutput_atomCount_add :
    (sideCut data wellFormed selection true).atomCount +
      (sideCut data wellFormed selection false).atomCount = data.incidence.atomCount := by
  simpa only [Fintype.card_sum, Identity.card] using
    Fintype.card_congr (data.toyCutOutputAtomSumEquiv wellFormed selection)

/-- Original integer E-star exponents add exactly across the actual free
output and fixed remainder,with arbitrary inherited fixed ends. -/
theorem toyCutOutput_associatedEpsilonExponent_add (d : ℕ) :
    definition73AssociatedEpsilonExponent d (sideCut data wellFormed selection true) +
      definition73AssociatedEpsilonExponent d (sideCut data wellFormed selection false) =
        definition73AssociatedEpsilonExponent d data.incidence := by
  have edgeCounts := data.toyCutOutput_starEdges_card_add wellFormed selection
  have atomCounts := data.toyCutOutput_atomCount_add wellFormed selection
  unfold definition73AssociatedEpsilonExponent
  simp only [RawIncidence.atomNumber_eq_atomCount]
  rw [← edgeCounts, ← atomCounts]
  push_cast
  ring

/-- The printed prefactor factors in the required free/fixed output order.
Nonzero epsilon is explicit because arbitrary integer powers cannot be
split at zero when the two exponents have opposite signs. -/
theorem toyCutOutput_associatedEpsilonFactor_mul (d : ℕ) {epsilon : ℝ}
    (nonzero : epsilon ≠ 0) :
    definition73AssociatedEpsilonFactor d (sideCut data wellFormed selection true) epsilon *
      definition73AssociatedEpsilonFactor d (sideCut data wellFormed selection false) epsilon =
        definition73AssociatedEpsilonFactor d data.incidence epsilon := by
  unfold definition73AssociatedEpsilonFactor
  rw [← zpow_add₀ nonzero, data.toyCutOutput_associatedEpsilonExponent_add wellFormed selection d]

end
end Boltzmann.Molecule.MoleculeData
