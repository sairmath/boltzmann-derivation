module

public import Boltzmann.Molecule.Cutting.ToyCutOutputData

/-!
# Empty ends belong exactly to the standalone free output

Definition 8.3 explicitly assigns every original empty end to the free
output. The actual edge-copy carrier realizes that convention as the copy
`(original edge, true)`. The fixed output has no empty ends. The free-output
equivalence below uses that explicit copy and the native output-edge naming;
its inverse decodes the same original edge. No cardinality-based matching is
used. These facts allow a second cut of only the fixed residual without
moving any empty end already emitted by the first free output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- An actual whole-cut edge is empty exactly when its original edge was
empty and it is that edge's unique free-side copy. -/
theorem toyCutRaw_empty_iff (M : RawIncidence) (A : Finset M.Atom)
    (hempty : M.EmptyEndsHaveNoPorts) (edge : (M.toyCutRaw A).Edge) :
    (M.toyCutRaw A).edgeForm edge = .emptyEnd ↔
      M.edgeForm (M.toyCutEdgeEquiv A edge).val.1 = .emptyEnd ∧
        (M.toyCutEdgeEquiv A edge).val.2 = true := by
  have noPort (he : M.edgeForm (M.toyCutEdgeEquiv A edge).val.1 = .emptyEnd)
      (p : M.Port) (hp : M.portEdge p = (M.toyCutEdgeEquiv A edge).val.1) : False := by
    have member := (M.mem_portsOfEdge _ p).mpr hp
    rw [M.portsOfEdge_eq_empty_of_emptyEnd hempty he] at member
    exact Finset.notMem_empty p member
  constructor
  · intro h
    have original : M.edgeForm (M.toyCutEdgeEquiv A edge).val.1 = .emptyEnd := by
      rw [M.toyCutRaw_edgeForm] at h
      split at h
      · contradiction
      · exact h
    refine ⟨original, ?_⟩
    rcases (M.mem_toyCutEdgeCopies A _ _).mp (M.toyCutEdgeEquiv A edge).property with
      ⟨p, hp, _⟩ | ⟨_, side⟩
    · exact False.elim (noPort original p hp)
    · exact side
  · rintro ⟨original, _⟩
    have notCrosses : ¬ M.ToyCutCrosses A (M.toyCutEdgeEquiv A edge).val.1 := by
      rintro ⟨⟨p, hp, _⟩, _⟩
      exact noPort original p hp
    rw [M.toyCutRaw_edgeForm, ite_eq_right notCrosses, original]

variable (M : RawIncidence) (A : Finset M.Atom)
  (hempty : M.EmptyEndsHaveNoPorts)
  (layers : LayerData (M.toyCutRaw A).toyCutReline)
  (links : InitialLinkData (M.toyCutRaw A).toyCutReline)
  (hcut : (⟨(M.toyCutRaw A).toyCutReline, layers, links⟩ : MoleculeData).WellFormed)

include hempty in
/-- The standalone fixed residual contains no empty ends. -/
theorem toyCutOutput_fixed_emptyEndEdges :
    (M.toyCutOutputData A layers links hcut false).incidence.emptyEndEdges = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro edge member
  have empty := ((M.toyCutOutputData A layers links hcut false).incidence.mem_emptyEndEdges
    edge).mp member
  rw [M.toyCutOutput_edgeForm] at empty
  have isTrue := ((M.toyCutRaw_empty_iff A hempty _).mp empty).2
  have isFalse := (M.toyCutOutputEdgeEquiv A layers links hcut false edge).property
  exact Bool.false_ne_true (isFalse.symm.trans isTrue)

private def emptyCopy (edge : ↥M.emptyEndEdges) : (M.toyCutRaw A).Edge :=
  M.toyCutEdgeNaming A
    ⟨(edge.val, true), (M.mem_toyCutEdgeCopies A _ _).mpr
      (Or.inr ⟨(M.mem_emptyEndEdges edge.val).mp edge.property, rfl⟩)⟩

private theorem emptyCopy_decode (edge : ↥M.emptyEndEdges) :
    (M.toyCutEdgeEquiv A (emptyCopy M A edge)).val = (edge.val, true) := by
  simp only [emptyCopy, toyCutEdgeEquiv, Equiv.symm_apply_apply]

private def emptyToFree (edge : ↥M.emptyEndEdges) :
    ↥(M.toyCutOutputData A layers links hcut true).incidence.emptyEndEdges :=
  let copy : {e : (M.toyCutRaw A).toyCutReline.Edge //
      (M.toyCutEdgeEquiv A e).val.2 = true} :=
    ⟨emptyCopy M A edge, congrArg Prod.snd (emptyCopy_decode M A edge)⟩
  ⟨(M.toyCutOutputEdgeEquiv A layers links hcut true).symm copy, by
    rw [mem_emptyEndEdges, M.toyCutOutput_edgeForm, Equiv.apply_symm_apply]
    apply (M.toyCutRaw_empty_iff A hempty _).mpr
    change M.edgeForm (M.toyCutEdgeEquiv A (emptyCopy M A edge)).val.1 = .emptyEnd ∧ _
    rw [emptyCopy_decode]
    exact ⟨(M.mem_emptyEndEdges edge.val).mp edge.property, rfl⟩⟩

private def freeToEmpty
    (edge : ↥(M.toyCutOutputData A layers links hcut true).incidence.emptyEndEdges) :
    ↥M.emptyEndEdges :=
  ⟨(M.toyCutEdgeEquiv A (M.toyCutOutputEdgeEquiv A layers links hcut true edge.val).val).val.1,
    by
      apply (M.mem_emptyEndEdges _).mpr
      apply ((M.toyCutRaw_empty_iff A hempty _).mp ?_).1
      rw [← M.toyCutOutput_edgeForm]
      exact ((M.toyCutOutputData A layers links hcut true).incidence.mem_emptyEndEdges
        edge.val).mp edge.property⟩

/-- Every original empty end occurs in the free output exactly once.
Forward uses its actual `(edge,true)` copy; inverse decodes the original edge. -/
def toyCutFreeEmptyEquiv :
    ↥M.emptyEndEdges ≃ ↥(M.toyCutOutputData A layers links hcut true).incidence.emptyEndEdges where
  toFun := emptyToFree M A hempty layers links hcut
  invFun := freeToEmpty M A hempty layers links hcut
  left_inv edge := by
    apply Subtype.ext
    change (M.toyCutEdgeEquiv A
      ((M.toyCutOutputEdgeEquiv A layers links hcut true)
        ((M.toyCutOutputEdgeEquiv A layers links hcut true).symm _)).val).val.1 = edge.val
    rw [Equiv.apply_symm_apply]
    exact congrArg Prod.fst (emptyCopy_decode M A edge)
  right_inv edge := by
    apply Subtype.ext
    apply (M.toyCutOutputEdgeEquiv A layers links hcut true).injective
    change (M.toyCutOutputEdgeEquiv A layers links hcut true)
      ((M.toyCutOutputEdgeEquiv A layers links hcut true).symm _) = _
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    apply (M.toyCutEdgeEquiv A).injective
    apply Subtype.ext
    rw [emptyCopy_decode]
    apply Prod.ext
    · rfl
    · exact (M.toyCutOutputEdgeEquiv A layers links hcut true edge.val).property.symm

/-- The free-output correspondence recovers the literal original empty edge. -/
@[simp] theorem toyCutFreeEmptyEquiv_original (edge : ↥M.emptyEndEdges) :
    (M.toyCutEdgeEquiv A
      (M.toyCutOutputEdgeEquiv A layers links hcut true
        (M.toyCutFreeEmptyEquiv A hempty layers links hcut edge).val).val).val.1 = edge.val := by
  exact congrArg Subtype.val ((M.toyCutFreeEmptyEquiv A hempty layers links hcut).left_inv edge)

end
end Boltzmann.Molecule.RawIncidence
