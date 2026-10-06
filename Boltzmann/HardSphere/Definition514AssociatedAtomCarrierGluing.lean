module

public import Boltzmann.HardSphere.Definition514AssociatedCarrierGluing

/-!
# Exact atom-carrier gluing for Definition 5.14

The canonical residual and single-root restrictions partition not only the
source lines and maximal ov-segments, but every source atom.  This file makes
the atom dependent-sum equivalence public and refines it separately to the
literal C-atom and O-atom subtypes.  The latter refinement is essential:
Definition 5.7 permits O-atoms, so no C-molecule specialization or empty
overlap carrier is used.

Atom kinds and physical layer indices are preserved by the exact canonical
component realizations.  These are the source carriers needed to glue an
`AssociatedAtomEventCorrespondence`; no event-occurrence equivalence,
reduction certificate, equation (5.59), or Proposition 5.16 is claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

/-- The complete molecule component containing an ambient atom. -/
def definition514AmbientAtomOwnerComponent
    (atom : M.1.data.incidence.Atom) : M.1.data.incidence.MoleculeComponent :=
  M.1.data.incidence.moleculeComponentOfAtom
    M.1.wellFormed.atomsHaveTwoBottomPorts atom

/-- An ambient atom is retained by a set of complete components exactly when
its complete-component owner belongs to that set. -/
theorem definition514AmbientAtom_mem_components_iff_owner
    (components : Finset M.1.data.incidence.MoleculeComponent)
    (atom : M.1.data.incidence.Atom) :
    atom ∈ M.1.data.atomsInMoleculeComponents components ↔
      definition514AmbientAtomOwnerComponent M atom ∈ components := by
  rw [M.1.data.mem_atomsInMoleculeComponents_iff]
  constructor
  · rintro ⟨edge, side, hmem, hincidence⟩
    change M.1.data.incidence.moleculeComponentOfEdge edge ∈ components at hmem
    rwa [M.1.data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
      M.1.wellFormed.atomsHaveTwoBottomPorts atom side edge hincidence] at hmem
  · intro hmem
    let pair := M.1.data.incidence.bottomPortPair
      M.1.wellFormed.atomsHaveTwoBottomPorts atom
    exact ⟨M.1.data.incidence.portEdge pair.first, .bottom, hmem,
      RawIncidence.edgeAtAtomOnBottom_portEdge pair.first_mem⟩

/-- The owner of a canonically embedded component atom lies in that exact
component slot. -/
theorem definition514ComponentAtomEmbedding_owner_mem
    (part : Option (Definition514SingleRoot M Hprev))
    (atom : (definition514ComponentPart M Hprev part).data.incidence.Atom) :
    definition514AmbientAtomOwnerComponent M
        (definition514ComponentAtomEmbedding M Hprev part atom) ∈
      definition514ActualComponentSet M Hprev part := by
  apply (definition514AmbientAtom_mem_components_iff_owner M
    (definition514ActualComponentSet M Hprev part) _).mp
  let restriction := definition514ActualComponentRestriction M Hprev part
  have hretained := (restriction.atomEquiv.symm atom).2
  rw [definition514ActualComponentRestriction_atom_source M Hprev part atom]
    at hretained
  exact hretained

/-- One complete component belongs to at most one residual/single-root slot. -/
theorem definition514ActualComponentSet_owner_unique
    {first second : Option (Definition514SingleRoot M Hprev)}
    {owner : M.1.data.incidence.MoleculeComponent}
    (hfirst : owner ∈ definition514ActualComponentSet M Hprev first)
    (hsecond : owner ∈ definition514ActualComponentSet M Hprev second) :
    first = second := by
  cases first with
  | none =>
      cases second with
      | none => rfl
      | some second =>
          have h := Finset.mem_singleton.mp hsecond
          exact False.elim (second.2.2 (h ▸ hfirst))
  | some first =>
      have hfirst' := Finset.mem_singleton.mp hfirst
      cases second with
      | none => exact False.elim (first.2.2 (hfirst' ▸ hsecond))
      | some second =>
          apply congrArg some
          apply (definition514SingleRootEquivDiscardedComponent M Hprev).injective
          exact Subtype.ext (hfirst'.symm.trans
            (Finset.mem_singleton.mp hsecond))

/-- Every complete component belongs to the residual slot or to the unique
single-root slot corresponding to a discarded component. -/
theorem definition514ActualComponentSet_owner_exists
    (owner : M.1.data.incidence.MoleculeComponent) :
    ∃ part, owner ∈ definition514ActualComponentSet M Hprev part := by
  by_cases hkeep :
      owner ∈ definition514CanonicalResidualComponents M.1 Hprev
  · exact ⟨none, hkeep⟩
  · let root := (definition514SingleRootEquivDiscardedComponent M Hprev).symm
      ⟨owner, hkeep⟩
    refine ⟨some root, Finset.mem_singleton.mpr ?_⟩
    exact (congrArg Subtype.val
      ((definition514SingleRootEquivDiscardedComponent M Hprev
        ).apply_symm_apply ⟨owner, hkeep⟩)).symm

/-- The dependent union of all actual component atom carriers is exactly the
ambient atom carrier. -/
def definition514ComponentAtomFamilyEquiv :
    (Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Atom) ≃
      M.1.data.incidence.Atom :=
  Equiv.ofBijective
    (fun entry => definition514ComponentAtomEmbedding M Hprev entry.1 entry.2)
    ⟨by
      rintro ⟨first, firstAtom⟩ ⟨second, secondAtom⟩ heq
      change definition514ComponentAtomEmbedding M Hprev first firstAtom =
        definition514ComponentAtomEmbedding M Hprev second secondAtom at heq
      have hpart : first = second :=
        definition514ActualComponentSet_owner_unique M Hprev
          (definition514ComponentAtomEmbedding_owner_mem M Hprev first
            firstAtom)
          (by
            rw [heq]
            exact definition514ComponentAtomEmbedding_owner_mem M Hprev second
              secondAtom)
      subst second
      have hatom :=
        (definition514ComponentAtomEmbedding M Hprev first).injective heq
      cases hatom
      rfl,
    by
      intro atom
      obtain ⟨part, howner⟩ :=
        definition514ActualComponentSet_owner_exists M Hprev
          (definition514AmbientAtomOwnerComponent M atom)
      have hretained :=
        (definition514AmbientAtom_mem_components_iff_owner M
          (definition514ActualComponentSet M Hprev part) atom).mpr howner
      let restriction := definition514ActualComponentRestriction M Hprev part
      let retainedAtom : ComponentRestrictionAtom M.1.data
          (definition514ActualComponentSet M Hprev part) :=
        ⟨atom, hretained⟩
      let localAtom := restriction.atomEquiv retainedAtom
      refine ⟨⟨part, localAtom⟩, ?_⟩
      change definition514ComponentAtomEmbedding M Hprev part localAtom = atom
      rw [← definition514ActualComponentRestriction_atom_source M Hprev part
        localAtom]
      exact congrArg Subtype.val
        (restriction.atomEquiv.symm_apply_apply retainedAtom)⟩

/-- Atom-family gluing is the literal canonical component atom embedding. -/
@[simp]
theorem definition514ComponentAtomFamilyEquiv_apply
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Atom) :
    definition514ComponentAtomFamilyEquiv M Hprev entry =
      definition514ComponentAtomEmbedding M Hprev entry.1 entry.2 :=
  rfl

/-- Atom-family gluing preserves the C/O kind exactly. -/
theorem definition514ComponentAtomFamilyEquiv_atomKind
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Atom) :
    M.1.data.incidence.atomKind
        (definition514ComponentAtomFamilyEquiv M Hprev entry) =
      (definition514ComponentPart M Hprev entry.1).data.incidence.atomKind
        entry.2 := by
  rcases entry with ⟨part, atom⟩
  let restriction := definition514ActualComponentRestriction M Hprev part
  let sourceAtom := restriction.atomEquiv.symm atom
  have hkind := restriction.atomKind_map sourceAtom
  rw [restriction.atomEquiv.apply_symm_apply] at hkind
  change M.1.data.incidence.atomKind
      (definition514ComponentAtomEmbedding M Hprev part atom) =
    (definition514ComponentPart M Hprev part).data.incidence.atomKind atom
  rw [← definition514ActualComponentRestriction_atom_source M Hprev part atom]
  exact hkind.symm

/-- Atom-family gluing preserves the literal physical layer index. -/
theorem definition514ComponentAtomFamilyEquiv_atomLayer
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Atom) :
    (M.1.data.layers.atomLayer
      (definition514ComponentAtomFamilyEquiv M Hprev entry)).1 =
      ((definition514ComponentPart M Hprev entry.1).data.layers.atomLayer
        entry.2).1 := by
  rcases entry with ⟨part, atom⟩
  exact (definition514ActualComponentRestriction_atomLayer M Hprev part
    atom).symm

/-- A dependent sum of fiberwise subtypes is the subtype of the dependent
sum cut out by the same fiberwise predicate. -/
def definition514SigmaSubtypeEquiv
    {ι : Type*} {α : ι → Type*} (p : (i : ι) → α i → Prop) :
    (Σ i, {x : α i // p i x}) ≃
      {entry : Σ i, α i // p entry.1 entry.2} where
  toFun entry := ⟨⟨entry.1, entry.2.1⟩, entry.2.2⟩
  invFun entry := ⟨entry.1.1, ⟨entry.1.2, entry.2⟩⟩
  left_inv := by rintro ⟨i, x, hx⟩; rfl
  right_inv := by rintro ⟨⟨i, x⟩, hx⟩; rfl

/-- The dependent union of all actual component C-atom carriers is exactly
the ambient C-atom carrier. -/
def definition514ComponentCollisionAtomFamilyEquiv :
    (Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.CollisionAtom) ≃
      M.1.data.incidence.CollisionAtom :=
  (definition514SigmaSubtypeEquiv fun part atom =>
      (definition514ComponentPart M Hprev part).data.incidence.atomKind atom =
        .C).trans
    ((definition514ComponentAtomFamilyEquiv M Hprev).subtypeEquiv fun entry => by
      rw [definition514ComponentAtomFamilyEquiv_atomKind])

/-- The glued C-atom has the literal ambient atom identity of its component
preimage. -/
@[simp]
theorem definition514ComponentCollisionAtomFamilyEquiv_apply_val
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.CollisionAtom) :
    (definition514ComponentCollisionAtomFamilyEquiv M Hprev entry).1 =
      definition514ComponentAtomFamilyEquiv M Hprev
        ⟨entry.1, entry.2.1⟩ :=
  rfl

/-- The dependent union of all actual component O-atom carriers is exactly
the ambient O-atom carrier.  This carrier is not assumed empty. -/
def definition514ComponentOverlapAtomFamilyEquiv :
    (Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.OverlapAtom) ≃
      M.1.data.incidence.OverlapAtom :=
  (definition514SigmaSubtypeEquiv fun part atom =>
      (definition514ComponentPart M Hprev part).data.incidence.atomKind atom =
        .O).trans
    ((definition514ComponentAtomFamilyEquiv M Hprev).subtypeEquiv fun entry => by
      rw [definition514ComponentAtomFamilyEquiv_atomKind])

/-- The glued O-atom has the literal ambient atom identity of its component
preimage. -/
@[simp]
theorem definition514ComponentOverlapAtomFamilyEquiv_apply_val
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.OverlapAtom) :
    (definition514ComponentOverlapAtomFamilyEquiv M Hprev entry).1 =
      definition514ComponentAtomFamilyEquiv M Hprev
        ⟨entry.1, entry.2.1⟩ :=
  rfl

end

end Boltzmann.HardSphere
