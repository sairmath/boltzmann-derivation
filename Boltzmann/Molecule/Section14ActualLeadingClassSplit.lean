module

public import Boltzmann.Molecule.Section14ActualLeadingFamily

/-!
# The original leading T classes split into the two printed tree families

The maps retain the original representatives and their Definition 3.3
relation. Injectivity includes the cross case: an original isomorphism
cannot turn a root descendant tree into a non-descendant tree. Surjectivity
uses the actual T component clause to produce connectedness, then decides
the intrinsic root-descendant predicate. This is the class reindexing used
before removing the non-descendant contribution in (14.6).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

/-- Include the actual descendant class below the leading particle cutoff. -/
def section14DescendantClassToActualLeading
    (parameters : MoleculeData.Definition320TParameters) (firstLayer : parameters.ell = 1)
    {n : ℕ} (below : n + 1 < parameters.clusterCap) :
    Section14DescendantTreeClass n → Section14ActualLeadingClass parameters n :=
  Quotient.map (fun M => ⟨M.1, M.2.actualLeading parameters firstLayer below⟩)
    (fun _ _ related => related)

/-- Include the actual fixed-root non-descendant class without changing any
original molecule field or quotient relation. -/
def section14NonDescendantClassToActualLeading
    (parameters : MoleculeData.Definition320TParameters) {n : ℕ} :
    Section14ProperNonDescendantTreeClass parameters.ell parameters.clusterCap n →
      Section14ActualLeadingClass parameters n :=
  Quotient.map (fun M => ⟨M.1, M.2.actualLeading parameters⟩)
    (fun _ _ related => related)

private theorem descendant_map {source target : RawIncidence}
    (iso : RawIncidenceIso source target) {atom root : source.Atom}
    (descendant : source.IsDescendant atom root) :
    target.IsDescendant (iso.atomEquiv atom) (iso.atomEquiv root) := by
  induction descendant with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ parent ih => exact Relation.ReflTransGen.tail ih (iso.parent parent)

private theorem not_related {ell cap n : ℕ} {source target : LabeledMolecule}
    (tree : Section14DescendantTree n source)
    (other : Section14ProperNonDescendantTree ell cap n target) :
    ¬ LabeledMoleculeEquivalent source target := by
  rintro ⟨iso⟩
  obtain ⟨atom, outside⟩ := other.outside
  have original : iso.dataIso.incidenceIso.atomEquiv.symm atom ∈
      source.data.incidence.descendantsOf
        (source.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom) := by
    rw [tree.allDescendants]
    exact Finset.mem_univ _
  have mapped := descendant_map iso.dataIso.incidenceIso
    ((source.data.incidence.mem_descendantsOf _ _).mp original)
  rw [Equiv.apply_symm_apply, iso.section14RootAtom_map tree.uniqueRoot other.uniqueRoot
    tree.connected other.connected tree.hasAtom other.hasAtom] at mapped
  exact (Finset.mem_sdiff.mp outside).2 ((target.data.incidence.mem_descendantsOf _ _).mpr mapped)

private def merge (parameters : MoleculeData.Definition320TParameters)
    (firstLayer : parameters.ell = 1) {n : ℕ} (below : n + 1 < parameters.clusterCap) :
    Section14DescendantTreeClass n ⊕
        Section14ProperNonDescendantTreeClass parameters.ell parameters.clusterCap n →
      Section14ActualLeadingClass parameters n :=
  Sum.elim (section14DescendantClassToActualLeading parameters firstLayer below)
    (section14NonDescendantClassToActualLeading parameters)

private theorem merge_injective (parameters : MoleculeData.Definition320TParameters)
    (firstLayer : parameters.ell = 1) {n : ℕ} (below : n + 1 < parameters.clusterCap) :
    Function.Injective (merge parameters firstLayer below) := by
  intro first second equal
  cases first with
  | inl first =>
    cases second with
    | inl second =>
      apply congrArg Sum.inl
      revert equal
      refine Quotient.inductionOn₂ first second ?_
      intro source target equal
      have related : LabeledMoleculeEquivalent source.1 target.1 :=
        @Quotient.exact {M : LabeledMolecule // Section14ActualLeadingRepresentative parameters n M}
          (representativeSetoid (Section14ActualLeadingRepresentative parameters n)) _ _ equal
      exact Quotient.sound related
    | inr second =>
      exfalso
      revert equal
      refine Quotient.inductionOn₂ first second ?_
      intro source target equal
      have related : LabeledMoleculeEquivalent source.1 target.1 :=
        @Quotient.exact {M : LabeledMolecule // Section14ActualLeadingRepresentative parameters n M}
          (representativeSetoid (Section14ActualLeadingRepresentative parameters n)) _ _ equal
      exact not_related source.2 target.2 related
  | inr first =>
    cases second with
    | inl second =>
      exfalso
      revert equal
      refine Quotient.inductionOn₂ first second ?_
      intro source target equal
      have related : LabeledMoleculeEquivalent target.1 source.1 :=
        @Quotient.exact {M : LabeledMolecule // Section14ActualLeadingRepresentative parameters n M}
          (representativeSetoid (Section14ActualLeadingRepresentative parameters n)) _ _ equal.symm
      exact not_related target.2 source.2 related
    | inr second =>
      apply congrArg Sum.inr
      revert equal
      refine Quotient.inductionOn₂ first second ?_
      intro source target equal
      have related : LabeledMoleculeEquivalent source.1 target.1 :=
        @Quotient.exact {M : LabeledMolecule // Section14ActualLeadingRepresentative parameters n M}
          (representativeSetoid (Section14ActualLeadingRepresentative parameters n)) _ _ equal
      exact Quotient.sound related

private theorem merge_surjective (parameters : MoleculeData.Definition320TParameters)
    (firstLayer : parameters.ell = 1) {n : ℕ} (below : n + 1 < parameters.clusterCap) :
    Function.Surjective (merge parameters firstLayer below) := by
  intro C
  refine Quotient.inductionOn C ?_
  intro M
  let connected := section14_exact_T_connected M.2.exactT
  by_cases all : M.1.data.incidence.descendantsOf
      (M.1.section14RootAtom M.2.exactT.2.2.2.1 connected M.2.hasAtom) = Finset.univ
  · let tree : Section14DescendantTree n M.1 :=
      { lowerLayer := M.2.exactT.1.trans firstLayer
        upperLayer := M.2.exactT.2.1.trans firstLayer
        noInitialLinks := M.2.exactT.2.2.1
        uniqueRoot := M.2.exactT.2.2.2.1
        connected := connected
        hasAtom := M.2.hasAtom
        rhoZero := M.2.rhoZero
        atomCount := M.2.atomCount
        allDescendants := all
        fixedRootEnd := M.2.fixedRootEnd }
    exact ⟨Sum.inl (Quotient.mk _ ⟨M.1, tree⟩), rfl⟩
  · have outside : (M.1.data.incidence.atomFinset \ M.1.data.incidence.descendantsOf
        (M.1.section14RootAtom M.2.exactT.2.2.2.1 connected M.2.hasAtom)).Nonempty := by
      apply Finset.sdiff_nonempty.mpr
      intro contains
      exact all (Finset.eq_univ_iff_forall.mpr (fun atom => contains (Finset.mem_univ atom)))
    let tree : Section14ProperNonDescendantTree parameters.ell parameters.clusterCap n M.1 :=
      { toSection14NonDescendantTree := section14_nonDescendantTree_of_exact_T
          M.2.exactT M.2.rhoZero M.2.atomCount M.2.particleCap M.2.hasAtom outside
        fixedRootEnd := M.2.fixedRootEnd }
    exact ⟨Sum.inr (Quotient.mk _ ⟨M.1, tree⟩), rfl⟩

/-- A genuine bijection of the original positive-order leading T classes
with precisely the descendant and fixed-root non-descendant families.
The maps keep representatives unchanged, so all class multiplicities are one. -/
def section14ActualLeadingClassEquiv (parameters : MoleculeData.Definition320TParameters)
    (firstLayer : parameters.ell = 1) {n : ℕ} (below : n + 1 < parameters.clusterCap) :
    (Section14DescendantTreeClass n ⊕
      Section14ProperNonDescendantTreeClass parameters.ell parameters.clusterCap n) ≃
        Section14ActualLeadingClass parameters n :=
  Equiv.ofBijective (merge parameters firstLayer below)
    ⟨merge_injective parameters firstLayer below, merge_surjective parameters firstLayer below⟩

end
end Boltzmann.Molecule
