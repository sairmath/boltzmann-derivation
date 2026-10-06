module

public import Boltzmann.HardSphere.Definition514CanonicalComponentDecomposition
public import Boltzmann.Molecule.DisjointUnionComponents
public import Boltzmann.Molecule.AssociatedTransport

/-!
# The actual atom-factor and sign split behind Proposition 5.16

The canonical residual and the single components indexed by C461 partition
the complete original atom carrier, with the actual canonical restriction
names and unchanged atom kinds. Thus every atom-kind product, in particular
the literal overlap sign, factors across these actual components.

No relation between separately selected physical flows or reduction
predicates is assumed or concluded. This is not the Penrose operator identity
(5.59), an integral factorization (5.58), the weighted sum (5.61), or the
complete Proposition 5.16. Empty residuals and atom-free singles are retained.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open Classical

noncomputable section

private def atomOwner (source : LabeledMolecule)
    (atom : source.data.incidence.Atom) : Definition57ExactComponent source :=
  source.data.incidence.moleculeComponentOfAtom
    source.wellFormed.atomsHaveTwoBottomPorts atom

private theorem atom_mem_iff_owner_mem (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    (atom : source.data.incidence.Atom) :
    atom ∈ source.data.atomsInMoleculeComponents components ↔
      atomOwner source atom ∈ components := by
  rw [source.data.mem_atomsInMoleculeComponents_iff]
  constructor
  · rintro ⟨edge, side, hmem, hinc⟩
    change source.data.incidence.moleculeComponentOfEdge edge ∈ components at hmem
    rwa [source.data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
      source.wellFormed.atomsHaveTwoBottomPorts atom side edge hinc] at hmem
  · intro hmem
    let pair := source.data.incidence.bottomPortPair
      source.wellFormed.atomsHaveTwoBottomPorts atom
    exact ⟨source.data.incidence.portEdge pair.first, .bottom, hmem,
      RawIncidence.edgeAtAtomOnBottom_portEdge pair.first_mem⟩

private def restrictionSourceAtom (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    (atom : (canonicalComponentRestrictionLabeledMolecule source components).data.incidence.Atom) :
    source.data.incidence.Atom :=
  ((componentRestrictionAtomNaming source.data components).symm atom).1

private theorem restrictionSourceAtom_mem (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    (atom : (canonicalComponentRestrictionLabeledMolecule source components).data.incidence.Atom) :
    atomOwner source (restrictionSourceAtom source components atom) ∈ components :=
  (atom_mem_iff_owner_mem source components _).mp
    ((componentRestrictionAtomNaming source.data components).symm atom).2

private def atomEquivResidualAndSingleComponents
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    M.1.data.incidence.Atom ≃
      (canonicalComponentRestrictionLabeledMolecule M.1
        (definition514CanonicalResidualComponents M.1 Hprev)).data.incidence.Atom ⊕
      (Σ root : Definition514SingleRoot M Hprev,
        (canonicalComponentRestrictionLabeledMolecule M.1
          {definition57ExactComponentOfLine M.1 root.1}).data.incidence.Atom) := by
  let components := definition514CanonicalResidualComponents M.1 Hprev
  let R := canonicalComponentRestrictionLabeledMolecule M.1 components
  let single := fun root : Definition514SingleRoot M Hprev =>
    canonicalComponentRestrictionLabeledMolecule M.1
      {definition57ExactComponentOfLine M.1 root.1}
  let decode : R.data.incidence.Atom ⊕
      (Σ root : Definition514SingleRoot M Hprev, (single root).data.incidence.Atom) →
      M.1.data.incidence.Atom :=
    Sum.elim (restrictionSourceAtom M.1 components)
      (fun part => restrictionSourceAtom M.1
        {definition57ExactComponentOfLine M.1 part.1.1} part.2)
  have hsingle (root : Definition514SingleRoot M Hprev)
      (atom : (single root).data.incidence.Atom) :
      atomOwner M.1 (restrictionSourceAtom M.1
        {definition57ExactComponentOfLine M.1 root.1} atom) =
        definition57ExactComponentOfLine M.1 root.1 :=
    Finset.mem_singleton.mp (restrictionSourceAtom_mem M.1 _ atom)
  refine (Equiv.ofBijective decode ⟨?_, ?_⟩).symm
  · intro first second heq
    rcases first with first | ⟨firstRoot, first⟩ <;>
      rcases second with second | ⟨secondRoot, second⟩
    · apply congrArg Sum.inl
      apply (componentRestrictionAtomNaming M.1.data components).symm.injective
      exact Subtype.ext heq
    · have hmem := restrictionSourceAtom_mem M.1 components first
      change restrictionSourceAtom M.1 components first =
        restrictionSourceAtom M.1
          {definition57ExactComponentOfLine M.1 secondRoot.1} second at heq
      rw [heq, hsingle secondRoot second] at hmem
      exact False.elim (secondRoot.2.2 hmem)
    · have hmem := restrictionSourceAtom_mem M.1 components second
      change restrictionSourceAtom M.1
        {definition57ExactComponentOfLine M.1 firstRoot.1} first =
          restrictionSourceAtom M.1 components second at heq
      rw [← heq, hsingle firstRoot first] at hmem
      exact False.elim (firstRoot.2.2 hmem)
    · have howner : definition57ExactComponentOfLine M.1 firstRoot.1 =
          definition57ExactComponentOfLine M.1 secondRoot.1 :=
        (hsingle firstRoot first).symm.trans
          ((congrArg (atomOwner M.1) heq).trans (hsingle secondRoot second))
      have hroot : firstRoot = secondRoot :=
        (definition514SingleRootEquivDiscardedComponent M Hprev).injective
          (Subtype.ext howner)
      subst secondRoot
      have hatom : first = second := by
        apply (componentRestrictionAtomNaming M.1.data
          {definition57ExactComponentOfLine M.1 firstRoot.1}).symm.injective
        exact Subtype.ext heq
      subst second
      rfl
  · intro atom
    by_cases hkeep : atomOwner M.1 atom ∈ components
    · let retained : ComponentRestrictionAtom M.1.data components :=
        ⟨atom, (atom_mem_iff_owner_mem M.1 components atom).mpr hkeep⟩
      refine ⟨Sum.inl (componentRestrictionAtomNaming M.1.data components retained), ?_⟩
      simp [decode, restrictionSourceAtom, retained]
    · obtain ⟨root, hroot, _⟩ :=
        ((definition514CanonicalResidual_discarded_iff_single M Hprev
          (atomOwner M.1 atom)).mp hkeep).2
      let index : Definition514SingleRoot M Hprev :=
        ⟨root, hroot.1, hroot.2 ▸ hkeep⟩
      let retained : ComponentRestrictionAtom M.1.data
          {definition57ExactComponentOfLine M.1 root} :=
        ⟨atom, (atom_mem_iff_owner_mem M.1 _ atom).mpr
          (Finset.mem_singleton.mpr hroot.2.symm)⟩
      refine ⟨Sum.inr ⟨index, componentRestrictionAtomNaming M.1.data _ retained⟩, ?_⟩
      simp [decode, restrictionSourceAtom, index, retained]

/-- Every atom-kind product genuinely splits across the canonical residual
and the actual discarded single components. No desired atom partition or
factor equality is assumed. -/
theorem definition514_atomKind_prod_eq_residual_mul_single
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {A : Type*} [CommMonoid A] (factor : AtomKind → A) :
    let R := canonicalComponentRestrictionLabeledMolecule M.1
      (definition514CanonicalResidualComponents M.1 Hprev)
    let single := fun root : Definition514SingleRoot M Hprev =>
      canonicalComponentRestrictionLabeledMolecule M.1
        {definition57ExactComponentOfLine M.1 root.1}
    (∏ atom : M.1.data.incidence.Atom, factor (M.1.data.incidence.atomKind atom)) =
      (∏ atom : R.data.incidence.Atom, factor (R.data.incidence.atomKind atom)) *
        ∏ root : Definition514SingleRoot M Hprev,
          ∏ atom : (single root).data.incidence.Atom,
            factor ((single root).data.incidence.atomKind atom) := by
  let e := atomEquivResidualAndSingleComponents M Hprev
  have h := e.symm.prod_comp (fun atom => factor (M.1.data.incidence.atomKind atom))
  rw [Fintype.prod_sum_type, Fintype.prod_sigma] at h
  exact h.symm

private theorem overlapAtomSign_eq_kindProduct (data : MoleculeData) :
    overlapAtomSign data =
      ∏ atom : data.incidence.Atom,
        (if data.incidence.atomKind atom = .O then (-1 : ℝ) else 1) := by
  unfold overlapAtomSign RawIncidence.overlapAtomNumber RawIncidence.overlapAtoms
  rw [← Finset.prod_const, Finset.prod_filter]
  rfl

/-- The literal `(-1)^|M|_O` factor is the product of the SAME canonical
residual sign and all discarded-single signs, including empty atom carriers.
This alone asserts no signed or unsigned transport-operator factorization. -/
theorem definition514_overlapAtomSign_eq_residual_mul_single
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ) :
    let R := canonicalComponentRestrictionLabeledMolecule M.1
      (definition514CanonicalResidualComponents M.1 Hprev)
    let single := fun root : Definition514SingleRoot M Hprev =>
      canonicalComponentRestrictionLabeledMolecule M.1
        {definition57ExactComponentOfLine M.1 root.1}
    overlapAtomSign M.1.data = overlapAtomSign R.data *
      ∏ root : Definition514SingleRoot M Hprev, overlapAtomSign (single root).data := by
  dsimp only
  simp_rw [overlapAtomSign_eq_kindProduct]
  exact definition514_atomKind_prod_eq_residual_mul_single M Hprev
    (fun kind => if kind = .O then (-1 : ℝ) else 1)

end

end Boltzmann.HardSphere
