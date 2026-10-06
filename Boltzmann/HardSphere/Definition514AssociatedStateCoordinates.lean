module

public import Boltzmann.Molecule.ComponentRestrictionBranchPresentation
public import Boltzmann.HardSphere.Definition514ComponentEdgePortFamilies
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# Original associated-state coordinates for all Definition-5.14 parts

Locked source: arXiv:2408.07818v3, Definition 5.14 and the complete-component
decomposition preceding (5.58), used in (5.61), printed pp. 49, 52--53;
Definition 7.3(1), (4) and Remark 7.4(1)--(2), printed pp. 64--65.

The actual residual and single-root parts partition every ORIGINAL edge
and atom. Their proved dependent-sum equivalences therefore split an
arbitrary original all-edge/real-time associated state into one state on
each actual part. The forward coordinate is exactly the literal inverse
edge/atom pullback of the complete component restriction, not a supplied
coordinate alignment. Atom-free edges and empty parts are included.

This is a measurable equivalence of the full reader carriers, including
fixed-end edge phases and arbitrary real atom times. It is not the
star-edge integration carrier, a measure-preservation theorem, a product
formula for singular regular-contact measures, or an associated-operator
factorization. No dynamics, C-only, contact or presentation hypothesis is
used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

private def dependentProductCoordinates {ι : Type*}
    (A B : ι → Type*) [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)] :
    ((∀ i, A i) × (∀ i, B i)) ≃ᵐ (∀ i, A i × B i) where
  toEquiv :=
    { toFun := fun state part => (state.1 part, state.2 part)
      invFun := fun state => (fun part => (state part).1, fun part => (state part).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  measurable_toFun := by
    change Measurable (fun state : ((∀ i, A i) × (∀ i, B i)) =>
      fun part => (state.1 part, state.2 part))
    fun_prop
  measurable_invFun := by
    change Measurable (fun state : (∀ i, A i × B i) =>
      (fun part => (state part).1, fun part => (state part).2))
    fun_prop

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

/-- The original all-edge phase and real-atom-time coordinates are
measurably equivalent to the family over ALL actual residual/single-root
parts. The two index equivalences are the proved original edge and atom
partitions; no partition or state-compatibility premise is supplied. -/
def definition514AssociatedStateMeasurableEquiv (d : ℕ) :
    Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence ≃ᵐ
      (∀ part : Option (Definition514SingleRoot M Hprev),
        Definition73AllEdgeRealAssociatedVariables d
          (definition514ComponentPart M Hprev part).data.incidence) :=
  (MeasurableEquiv.prodCongr
    ((MeasurableEquiv.piCongrLeft
      (fun _ : M.1.data.incidence.Edge => PhasePoint d)
      (definition514ComponentEdgeFamilyEquiv M Hprev)).symm.trans
        (MeasurableEquiv.piCurry
          (fun part (_ : (definition514ComponentPart M Hprev part).data.incidence.Edge) =>
            PhasePoint d)))
    ((MeasurableEquiv.piCongrLeft
      (fun _ : M.1.data.incidence.Atom => ℝ)
      (definition514ComponentAtomFamilyEquiv M Hprev)).symm.trans
        (MeasurableEquiv.piCurry
          (fun part (_ : (definition514ComponentPart M Hprev part).data.incidence.Atom) =>
            ℝ)))).trans
    (dependentProductCoordinates
      (fun part => (definition514ComponentPart M Hprev part).data.incidence.Edge → PhasePoint d)
      (fun part => (definition514ComponentPart M Hprev part).data.incidence.Atom → ℝ))

/-- Every component coordinate is the existing literal source-state
pullback through the actual complete component restriction. Both its
edge phases and its atom times retain their exact original identities. -/
@[simp]
theorem definition514AssociatedStateMeasurableEquiv_apply (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev)) :
    definition514AssociatedStateMeasurableEquiv M Hprev d state part =
      (definition514ActualComponentRestriction M Hprev part
        ).pullbackAllEdgeRealAssociatedState state := by
  apply Prod.ext
  · funext edge
    change state.1 (definition514ComponentEdgeFamilyEquiv M Hprev ⟨part, edge⟩) =
      state.1 ((definition514ActualComponentRestriction M Hprev part).edgeEquiv.symm edge).1
    rfl
  · funext atom
    change state.2 (definition514ComponentAtomFamilyEquiv M Hprev ⟨part, atom⟩) =
      state.2 ((definition514ActualComponentRestriction M Hprev part).atomEquiv.symm atom).1
    rw [definition514ComponentAtomFamilyEquiv_apply,
      definition514ActualComponentRestriction_atom_source]

end

end Boltzmann.HardSphere
