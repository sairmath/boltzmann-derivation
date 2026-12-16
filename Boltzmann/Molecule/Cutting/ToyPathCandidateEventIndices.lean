module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateFacts
public import Boltzmann.Molecule.AllODeletionNormalForm
public import Boltzmann.Molecule.TopologicalReduction
public import Mathlib.Logic.Equiv.Sum

/-!
# Actual native candidate atoms and original polygon event indices

The original tagged-source atom equivalence and native disjoint-union maps
identify lower and upper core atoms with groups `a % 2` and `2 + a % 2`.
The existing isolated atom is decoded through its original singleton free-
piece carrier. Both upper empty-line atom carriers are actually empty.
All inverses preserve the original core atom index. No equivalence is
chosen from a cardinality equality and no dynamical event is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere

noncomputable section

private def isolatedAtomEquivUnit : ToyPathIsolated.piece.Atom ≃ Unit where
  toFun _ := ()
  invFun _ := (ToyLayerChainFixture.raw 2).toyFreeAtomEquiv ToyPathIsolated.atoms |>.symm
    ⟨⟨4⟩, by simp [ToyPathIsolated.atoms]⟩
  left_inv atom := by
    apply ((ToyLayerChainFixture.raw 2).toyFreeAtomEquiv ToyPathIsolated.atoms).injective
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]
    exact (ToyPathIsolated.atom_source atom).symm
  right_inv current := by cases current; rfl

private def lowerAtomEquiv (m : ℕ) :
    (ToyPathLocal.lower m 1 (Finset.Icc 1 (2 * m + 2))).data.incidence.Atom ≃
      Fin (2 * m + 1) ⊕ Unit :=
  (RawIncidence.disjointUnionAtomEquiv (ToyPathCore.raw m) ToyPathIsolated.piece).symm.trans
    (Equiv.sumCongr Identity.equivFin isolatedAtomEquivUnit)

local instance : IsEmpty RawIncidence.emptyLineIncidence.Atom :=
  ⟨fun atom => Fin.elim0 atom.val⟩

private def upperAtomEquiv (m : ℕ) :
    (ToyPathLocal.upper m 2 {1}).data.incidence.Atom ≃ Fin (2 * m + 1) :=
  (RawIncidence.disjointUnionAtomEquiv
    (RawIncidence.disjointUnion (ToyPathCore.raw m) RawIncidence.emptyLineIncidence)
    RawIncidence.emptyLineIncidence).symm.trans
      ((Equiv.sumEmpty _ _).trans
        ((RawIncidence.disjointUnionAtomEquiv (ToyPathCore.raw m)
          RawIncidence.emptyLineIncidence).symm.trans
            ((Equiv.sumEmpty _ _).trans Identity.equivFin)))

private theorem lowerAtomEquiv_inl (m : ℕ) (atom : (ToyPathCore.raw m).Atom) :
    lowerAtomEquiv m (RawIncidence.inlAtom (ToyPathCore.raw m) ToyPathIsolated.piece atom) =
      Sum.inl atom.val :=
  congrArg (Equiv.sumCongr Identity.equivFin isolatedAtomEquivUnit)
    ((RawIncidence.disjointUnionAtomEquiv (ToyPathCore.raw m)
      ToyPathIsolated.piece).symm_apply_apply (.inl atom))

private theorem lowerAtomEquiv_inr (m : ℕ) (atom : ToyPathIsolated.piece.Atom) :
    lowerAtomEquiv m (RawIncidence.inrAtom (ToyPathCore.raw m) ToyPathIsolated.piece atom) =
      Sum.inr () :=
  congrArg (Equiv.sumCongr Identity.equivFin isolatedAtomEquivUnit)
    ((RawIncidence.disjointUnionAtomEquiv (ToyPathCore.raw m)
      ToyPathIsolated.piece).symm_apply_apply (.inr atom))

private theorem upperAtomEquiv_inl (m : ℕ) (atom : (ToyPathCore.raw m).Atom) :
    upperAtomEquiv m (RawIncidence.inlAtom
      (RawIncidence.disjointUnion (ToyPathCore.raw m) RawIncidence.emptyLineIncidence)
      RawIncidence.emptyLineIncidence
      (RawIncidence.inlAtom (ToyPathCore.raw m) RawIncidence.emptyLineIncidence atom)) =
      atom.val := by
  let inner := RawIncidence.disjointUnionAtomEquiv (ToyPathCore.raw m)
    RawIncidence.emptyLineIncidence
  let outer := RawIncidence.disjointUnionAtomEquiv
    (RawIncidence.disjointUnion (ToyPathCore.raw m) RawIncidence.emptyLineIncidence)
    RawIncidence.emptyLineIncidence
  exact (congrArg (fun current => Identity.equivFin
      (Equiv.sumEmpty _ _ (inner.symm (Equiv.sumEmpty _ _ current))))
      (outer.symm_apply_apply (.inl (inner (.inl atom))))).trans
    (congrArg (fun current => Identity.equivFin (Equiv.sumEmpty _ _ current))
      (inner.symm_apply_apply (.inl atom)))

private def atomSumEquivIndex (m : ℕ) :
    ((Fin (2 * m + 1) ⊕ Unit) ⊕ Fin (2 * m + 1)) ≃
      ({index : Fin 4 × Fin (2 * m + 1) // index.2.val % 2 = index.1.val % 2} ⊕ Unit) where
  toFun
    | .inl (.inl atom) => .inl ⟨(⟨atom.val % 2, by omega⟩, atom), by dsimp; omega⟩
    | .inl (.inr current) => .inr current
    | .inr atom => .inl ⟨(⟨2 + atom.val % 2, by omega⟩, atom), by dsimp; omega⟩
  invFun
    | .inl index => if index.1.1.val < 2 then .inl (.inl index.1.2) else .inr index.1.2
    | .inr current => .inl (.inr current)
  left_inv current := by
    rcases current with ((atom | current) | atom)
    · simp only [Nat.mod_lt _ (by omega : 0 < 2), ite_true]
    · rfl
    · simp only [show ¬ 2 + atom.val % 2 < 2 by omega, ite_false]
  right_inv current := by
    rcases current with index | current
    · rcases index with ⟨⟨group, atom⟩, hparity⟩
      dsimp only
      split_ifs with hgroup
      · dsimp only
        apply congrArg Sum.inl
        apply Subtype.ext
        apply Prod.ext
        · apply Fin.ext
          dsimp at hparity ⊢
          omega
        · rfl
      · dsimp only
        apply congrArg Sum.inl
        apply Subtype.ext
        apply Prod.ext
        · apply Fin.ext
          have := group.isLt
          dsimp at hparity ⊢
          omega
        · rfl
    · rfl

variable (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
variable (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
variable (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)

private def taggedAtomEquivSum :
    Equation588TaggedAtom (sequence parameters hL m hcap₁ hcap₂) ≃
      ((ToyPathLocal.lower m 1 (Finset.Icc 1 (2 * m + 2))).data.incidence.Atom ⊕
       (ToyPathLocal.upper m 2 {1}).data.incidence.Atom) where
  toFun current := by
    rcases current with ⟨piece, atom⟩
    have hpiece := Finset.mem_Icc.mp piece.2
    change 1 ≤ piece.1 ∧ piece.1 ≤ 2 at hpiece
    by_cases hone : piece.1 = 1
    · have heq : piece = (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2) := Subtype.ext hone
      subst piece
      exact .inl atom
    · have heq : piece = (⟨2, by decide⟩ : PositiveCumulantLayerIndex 2) := Subtype.ext (show piece.1 = 2 by omega)
      subst piece
      exact .inr atom
  invFun
    | .inl atom => ⟨(⟨1, by decide⟩ : PositiveCumulantLayerIndex 2), atom⟩
    | .inr atom => ⟨(⟨2, by decide⟩ : PositiveCumulantLayerIndex 2), atom⟩
  left_inv current := by
    rcases current with ⟨piece, atom⟩
    have hpiece := Finset.mem_Icc.mp piece.2
    change 1 ≤ piece.1 ∧ piece.1 ≤ 2 at hpiece
    by_cases hone : piece.1 = 1
    · have heq : piece = (⟨1, by decide⟩ : PositiveCumulantLayerIndex 2) := Subtype.ext hone
      subst piece
      rfl
    · have heq : piece = (⟨2, by decide⟩ : PositiveCumulantLayerIndex 2) := Subtype.ext (show piece.1 = 2 by omega)
      subst piece
      rfl
  right_inv current := by cases current <;> rfl

private theorem taggedAtomEquivSum_lower
    (atom : (ToyPathLocal.lower m 1 (Finset.Icc 1 (2 * m + 2))).data.incidence.Atom) :
    taggedAtomEquivSum parameters hL m hcap₁ hcap₂
      ⟨(⟨1, by decide⟩ : PositiveCumulantLayerIndex 2), atom⟩ = Sum.inl atom := rfl

private theorem taggedAtomEquivSum_upper
    (atom : (ToyPathLocal.upper m 2 {1}).data.incidence.Atom) :
    taggedAtomEquivSum parameters hL m hcap₁ hcap₂
      ⟨(⟨2, by decide⟩ : PositiveCumulantLayerIndex 2), atom⟩ = Sum.inr atom := rfl

/-- Explicit decoding of each original candidate atom into its unchanged
native group/interface, or the original isolated lower atom. -/
def candidateAtomEquivEventIndex :
    (candidate parameters hL m hcap₁ hcap₂).data.incidence.Atom ≃
      ({index : Fin 4 × Fin (2 * m + 1) // index.2.val % 2 = index.1.val % 2} ⊕ Unit) :=
  (equation588TaggedAtomEquivIdentity (sequence parameters hL m hcap₁ hcap₂)).symm.trans
    ((taggedAtomEquivSum parameters hL m hcap₁ hcap₂).trans
      ((Equiv.sumCongr (lowerAtomEquiv m) (upperAtomEquiv m)).trans (atomSumEquivIndex m)))

/-- The existing all-C carrier equivalence gives the same explicit indices
for the original collision-atom subtype, without a cardinality argument. -/
def candidateCollisionAtomEquivEventIndex :
    (candidate parameters hL m hcap₁ hcap₂).data.incidence.CollisionAtom ≃
      ({index : Fin 4 × Fin (2 * m + 1) // index.2.val % 2 = index.1.val % 2} ⊕ Unit) :=
  (candidate_C parameters hL m hcap₁ hcap₂).cAtomEquivAtom.trans
    (candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂)


private theorem candidateAtomEquivEventIndex_encoded
    (tag : Equation588TaggedAtom (sequence parameters hL m hcap₁ hcap₂)) :
    candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂
      (equation588TaggedAtomEquivIdentity (sequence parameters hL m hcap₁ hcap₂) tag) =
      atomSumEquivIndex m ((Equiv.sumCongr (lowerAtomEquiv m) (upperAtomEquiv m))
        (taggedAtomEquivSum parameters hL m hcap₁ hcap₂ tag)) :=
  congrArg (fun current => atomSumEquivIndex m
    ((Equiv.sumCongr (lowerAtomEquiv m) (upperAtomEquiv m))
      (taggedAtomEquivSum parameters hL m hcap₁ hcap₂ current)))
    ((equation588TaggedAtomEquivIdentity (sequence parameters hL m hcap₁ hcap₂)).symm_apply_apply tag)

/-- A lower core atom keeps its actual interface index and enters group
`a % 2`, through the original lower native atom injection. -/
theorem candidateAtomEquivEventIndex_lower_core (atom : Fin (2 * m + 1)) :
    candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂
      (equation588CandidateRawAtom
        (sequence := sequence parameters hL m hcap₁ hcap₂)
        (⟨1, by change 1 ∈ Finset.Icc 1 (2 : ℕ); decide⟩)
        (RawIncidence.inlAtom (ToyPathCore.raw m) ToyPathIsolated.piece (ToyPathCore.atom m atom))) =
      Sum.inl ⟨(⟨atom.val % 2, by omega⟩, atom), by dsimp; omega⟩ := by
  exact (candidateAtomEquivEventIndex_encoded parameters hL m hcap₁ hcap₂
    ⟨(⟨1, by decide⟩ : PositiveCumulantLayerIndex 2),
      RawIncidence.inlAtom (ToyPathCore.raw m) ToyPathIsolated.piece
        (ToyPathCore.atom m atom)⟩).trans
    ((congrArg (fun current => atomSumEquivIndex m
      ((Equiv.sumCongr (lowerAtomEquiv m) (upperAtomEquiv m)) current))
      (taggedAtomEquivSum_lower parameters hL m hcap₁ hcap₂ _)).trans
      (congrArg (fun current => atomSumEquivIndex m (Sum.inl current))
        (lowerAtomEquiv_inl m (ToyPathCore.atom m atom))))

/-- An upper core atom keeps its actual interface index and enters group
`2 + a % 2`, through both original upper native atom injections. -/
theorem candidateAtomEquivEventIndex_upper_core (atom : Fin (2 * m + 1)) :
    candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂
      (equation588CandidateRawAtom
        (sequence := sequence parameters hL m hcap₁ hcap₂)
        (⟨2, by change 2 ∈ Finset.Icc 1 (2 : ℕ); decide⟩)
        (RawIncidence.inlAtom
          (RawIncidence.disjointUnion (ToyPathCore.raw m) RawIncidence.emptyLineIncidence)
          RawIncidence.emptyLineIncidence
          (RawIncidence.inlAtom (ToyPathCore.raw m) RawIncidence.emptyLineIncidence
            (ToyPathCore.atom m atom)))) =
      Sum.inl ⟨(⟨2 + atom.val % 2, by omega⟩, atom), by dsimp; omega⟩ := by
  exact (candidateAtomEquivEventIndex_encoded parameters hL m hcap₁ hcap₂
    ⟨(⟨2, by decide⟩ : PositiveCumulantLayerIndex 2),
      RawIncidence.inlAtom
        (RawIncidence.disjointUnion (ToyPathCore.raw m) RawIncidence.emptyLineIncidence)
        RawIncidence.emptyLineIncidence
        (RawIncidence.inlAtom (ToyPathCore.raw m) RawIncidence.emptyLineIncidence
          (ToyPathCore.atom m atom))⟩).trans
    ((congrArg (fun current => atomSumEquivIndex m
      ((Equiv.sumCongr (lowerAtomEquiv m) (upperAtomEquiv m)) current))
      (taggedAtomEquivSum_upper parameters hL m hcap₁ hcap₂ _)).trans
      (congrArg (fun current => atomSumEquivIndex m (Sum.inr current))
        (upperAtomEquiv_inl m (ToyPathCore.atom m atom))))

/-- The original retained isolated atom maps to the separate unit summand;
its identity is not replaced by a newly chosen core or candidate atom. -/
theorem candidateAtomEquivEventIndex_isolated (atom : ToyPathIsolated.piece.Atom) :
    candidateAtomEquivEventIndex parameters hL m hcap₁ hcap₂
      (equation588CandidateRawAtom
        (sequence := sequence parameters hL m hcap₁ hcap₂)
        (⟨1, by change 1 ∈ Finset.Icc 1 (2 : ℕ); decide⟩)
        (RawIncidence.inrAtom (ToyPathCore.raw m) ToyPathIsolated.piece atom)) = Sum.inr () := by
  exact (candidateAtomEquivEventIndex_encoded parameters hL m hcap₁ hcap₂
    ⟨(⟨1, by decide⟩ : PositiveCumulantLayerIndex 2),
      RawIncidence.inrAtom (ToyPathCore.raw m) ToyPathIsolated.piece atom⟩).trans
    ((congrArg (fun current => atomSumEquivIndex m
      ((Equiv.sumCongr (lowerAtomEquiv m) (upperAtomEquiv m)) current))
      (taggedAtomEquivSum_lower parameters hL m hcap₁ hcap₂ _)).trans
      (congrArg (fun current => atomSumEquivIndex m (Sum.inl current))
        (lowerAtomEquiv_inr m atom)))

end

end Boltzmann.Molecule.ToyPathSequence
