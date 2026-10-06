module

public import Boltzmann.Molecule.CumulantFormula

/-!
# The global F-class enumeration obstruction in Proposition 3.25

The current `Proposition325ClassEnumerations.f` field asks for a finite
enumeration of the whole Definition-3.20 `F` quotient and equation (3.17)
then filters that enumeration by the literal root carrier `r(M) = H`.
Definition 3.3, however, preserves the numerical labels on every root line,
whereas the Definition-3.20 `F` representative predicate reads only the
underlying molecule data.  Ambient permutations can therefore move a
nonempty root carrier to infinitely many distinct literal carriers without
leaving the representative predicate.

This file makes that obstruction precise.  From any one admissible `F`
representative with a nonempty root-label set it constructs an injection from
the natural numbers into the global quotient.  Consequently the current
global `f` enumeration, and hence the current class-enumeration package,
cannot coexist with that representative.

The paper-facing repair is to enumerate the fixed-root fibers used by
equation (3.17), not the global quotient before filtering.  Nothing here
constructs such fiber enumerations or proves their finiteness.  The result is
conditional: it does not construct a nonempty-root representative and does
not claim that `Proposition325ClassEnumerations` is uninhabited without one.
It treats the regular `F` family only; analogous error and truncation families
are not asserted here.  No integral realization, Proposition-3.25 existence
witness, estimate, Proposition 5.18 statement, or theorem-level rate follows.

Paper map: Definition 3.3 and Definition 3.20 specify the quotient and its
representatives; equation (3.17), printed page 34, uses the fixed condition
`r(M) = H` that motivates the corrected fiber boundary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

private def globalFPostcomposeLabels
    (M : LabeledMolecule) (sigma : Equiv.Perm ℕ) : LabeledMolecule where
  data := M.data
  wellFormed := M.wellFormed
  labels := ⟨M.labels.toEmbedding.trans sigma.toEmbedding⟩

private theorem globalFPostcomposeLabels_rootLabelSet
    (M : LabeledMolecule) (sigma : Equiv.Perm ℕ) :
    (globalFPostcomposeLabels M sigma).labels.rootLabelSet
        (globalFPostcomposeLabels M sigma).data.layers =
      (M.labels.rootLabelSet M.data.layers).image sigma := by
  classical
  rw [LineLabeling.rootLabelSet, LineLabeling.rootLabelSet,
    Finset.image_image]
  rfl

private def globalFRelabelClass
    (parameters : MoleculeData.Definition320Parameters)
    (M : LabeledMolecule)
    (hM : MoleculeData.IsFRepresentative parameters M)
    (sigma : Equiv.Perm ℕ) : Definition320F parameters :=
  Quotient.mk _
    ⟨globalFPostcomposeLabels M sigma, by
      simpa [MoleculeData.IsFRepresentative, globalFPostcomposeLabels]
        using hM⟩

private theorem classRootLabelSet_globalFRelabelClass
    (parameters : MoleculeData.Definition320Parameters)
    (M : LabeledMolecule)
    (hM : MoleculeData.IsFRepresentative parameters M)
    (sigma : Equiv.Perm ℕ) :
    classRootLabelSet (globalFRelabelClass parameters M hM sigma) =
      (M.labels.rootLabelSet M.data.layers).image sigma := by
  change (globalFPostcomposeLabels M sigma).labels.rootLabelSet
      (globalFPostcomposeLabels M sigma).data.layers =
    (M.labels.rootLabelSet M.data.layers).image sigma
  exact globalFPostcomposeLabels_rootLabelSet M sigma

private def globalFRootAnchor
    (M : LabeledMolecule)
    (hroot : (M.labels.rootLabelSet M.data.layers).Nonempty) : ℕ :=
  (M.labels.rootLabelSet M.data.layers).min' hroot

private theorem globalFRootAnchor_mem
    (M : LabeledMolecule)
    (hroot : (M.labels.rootLabelSet M.data.layers).Nonempty) :
    globalFRootAnchor M hroot ∈
      M.labels.rootLabelSet M.data.layers := by
  exact Finset.min'_mem _ _

private def globalFFreshRoot
    (M : LabeledMolecule)
    (hroot : (M.labels.rootLabelSet M.data.layers).Nonempty)
    (k : ℕ) : ℕ :=
  (M.labels.rootLabelSet M.data.layers).max' hroot + 1 + k

private theorem globalFFreshRoot_not_mem
    (M : LabeledMolecule)
    (hroot : (M.labels.rootLabelSet M.data.layers).Nonempty)
    (k : ℕ) :
    globalFFreshRoot M hroot k ∉
      M.labels.rootLabelSet M.data.layers := by
  intro hmem
  have hle := Finset.le_max' (M.labels.rootLabelSet M.data.layers)
    (globalFFreshRoot M hroot k) hmem
  simp only [globalFFreshRoot] at hle
  omega

private theorem globalFFreshRoot_injective
    (M : LabeledMolecule)
    (hroot : (M.labels.rootLabelSet M.data.layers).Nonempty) :
    Function.Injective (globalFFreshRoot M hroot) := by
  intro k l hkl
  simp only [globalFFreshRoot] at hkl
  omega

private def globalFClassSequence
    (parameters : MoleculeData.Definition320Parameters)
    (M : LabeledMolecule)
    (hM : MoleculeData.IsFRepresentative parameters M)
    (hroot : (M.labels.rootLabelSet M.data.layers).Nonempty)
    (k : ℕ) : Definition320F parameters :=
  globalFRelabelClass parameters M hM
    (Equiv.swap (globalFRootAnchor M hroot) (globalFFreshRoot M hroot k))

private theorem globalFClassSequence_injective
    (parameters : MoleculeData.Definition320Parameters)
    (M : LabeledMolecule)
    (hM : MoleculeData.IsFRepresentative parameters M)
    (hroot : (M.labels.rootLabelSet M.data.layers).Nonempty) :
    Function.Injective (globalFClassSequence parameters M hM hroot) := by
  intro k l hclasses
  have hsets := congrArg classRootLabelSet hclasses
  simp only [globalFClassSequence] at hsets
  rw [classRootLabelSet_globalFRelabelClass,
    classRootLabelSet_globalFRelabelClass] at hsets
  have hfreshK : globalFFreshRoot M hroot k ∈
      (M.labels.rootLabelSet M.data.layers).image
        (Equiv.swap (globalFRootAnchor M hroot)
          (globalFFreshRoot M hroot k)) := by
    exact Finset.mem_image.mpr
      ⟨globalFRootAnchor M hroot, globalFRootAnchor_mem M hroot,
        Equiv.swap_apply_left _ _⟩
  rw [hsets] at hfreshK
  obtain ⟨source, hsource, hsourceImage⟩ :=
    Finset.mem_image.mp hfreshK
  have hsource_ne_freshL : source ≠ globalFFreshRoot M hroot l := by
    intro heq
    subst source
    exact globalFFreshRoot_not_mem M hroot l hsource
  by_cases hsource_anchor : source = globalFRootAnchor M hroot
  · subst source
    rw [Equiv.swap_apply_left] at hsourceImage
    exact globalFFreshRoot_injective M hroot hsourceImage.symm
  · rw [Equiv.swap_apply_of_ne_of_ne hsource_anchor hsource_ne_freshL]
      at hsourceImage
    exfalso
    apply globalFFreshRoot_not_mem M hroot k
    rwa [← hsourceImage]

/-- A single admissible `F` representative with a nonempty root carrier makes
the global Definition-3.20 quotient infinite. -/
theorem definition320F_infinite_of_nonempty_root_representative
    (parameters : MoleculeData.Definition320Parameters)
    (M : LabeledMolecule)
    (hM : MoleculeData.IsFRepresentative parameters M)
    (hroot : (M.labels.rootLabelSet M.data.layers).Nonempty) :
    Infinite (Definition320F parameters) :=
  Infinite.of_injective (globalFClassSequence parameters M hM hroot)
    (globalFClassSequence_injective parameters M hM hroot)

private theorem no_globalF_finiteEnumeration_of_nonempty_root_representative
    (parameters : MoleculeData.Definition320Parameters)
    (M : LabeledMolecule)
    (hM : MoleculeData.IsFRepresentative parameters M)
    (hroot : (M.labels.rootLabelSet M.data.layers).Nonempty) :
    FiniteEnumeration (Definition320F parameters) → False := by
  intro enumeration
  letI : Fintype (Definition320F parameters) :=
    Fintype.ofEquiv (Fin enumeration.card) enumeration.equiv
  exact (definition320F_infinite_of_nonempty_root_representative
    parameters M hM hroot).false

/-- Under the same explicit witness, the current global `f` field makes the
whole Proposition-3.25 class-enumeration package impossible. -/
theorem not_proposition325ClassEnumerations_of_nonemptyFRepresentative
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (M : LabeledMolecule)
    (hM : MoleculeData.IsFRepresentative (parameters.fParameters ell) M)
    (hroot : (M.labels.rootLabelSet M.data.layers).Nonempty) :
    Proposition325ClassEnumerations parameters → False := by
  intro classes
  exact no_globalF_finiteEnumeration_of_nonempty_root_representative
    (parameters.fParameters ell) M hM hroot (classes.f ell)

/-! ## The obstruction is confined to the root labels -/

/-- The fibre of the Definition-3.20 `F` quotient over a fixed root-label set.

Every molecule sum in Proposition 3.25 carries the side condition `r(M) = H`:
equations (3.17), (3.18) and (3.20) all restrict to a fixed root carrier.  So
what those sums range over is this fibre, not the whole quotient. -/
def Definition320FFiber (parameters : MoleculeData.Definition320Parameters)
    (H : Finset ℕ) : Type :=
  {c : Definition320F parameters // classRootLabelSet c = H}

/-- **The infinitude comes entirely from the root labels.**

The classes exhibited by the obstruction have pairwise different root-label
sets, so they lie in pairwise different fibres.  The argument therefore shows
nothing about the fibre over a fixed root carrier, which is what the source's
sums actually range over.

This is the precise sense in which the class-enumeration package is mis-stated
rather than hopeless: it asks for a finite enumeration of the whole quotient,
where the source only ever needs one fibre at a time. -/
theorem classRootLabelSet_globalFClassSequence_injective
    (parameters : MoleculeData.Definition320Parameters)
    (M : LabeledMolecule)
    (hM : MoleculeData.IsFRepresentative parameters M)
    (hroot : (M.labels.rootLabelSet M.data.layers).Nonempty) :
    Function.Injective fun k : ℕ ↦
      classRootLabelSet (globalFClassSequence parameters M hM hroot k) := by
  intro k l hkl
  refine globalFClassSequence_injective parameters M hM hroot ?_
  simp only [globalFClassSequence] at hkl ⊢
  rw [classRootLabelSet_globalFRelabelClass,
    classRootLabelSet_globalFRelabelClass] at hkl
  have hfreshK : globalFFreshRoot M hroot k ∈
      (M.labels.rootLabelSet M.data.layers).image
        (Equiv.swap (globalFRootAnchor M hroot)
          (globalFFreshRoot M hroot k)) :=
    Finset.mem_image.mpr ⟨globalFRootAnchor M hroot,
      globalFRootAnchor_mem M hroot, Equiv.swap_apply_left _ _⟩
  rw [hkl] at hfreshK
  obtain ⟨source, hsource, hsourceImage⟩ := Finset.mem_image.mp hfreshK
  have hsource_ne_freshL : source ≠ globalFFreshRoot M hroot l := by
    intro heq
    subst source
    exact globalFFreshRoot_not_mem M hroot l hsource
  by_cases hsource_anchor : source = globalFRootAnchor M hroot
  · subst source
    rw [Equiv.swap_apply_left] at hsourceImage
    have : k = l := globalFFreshRoot_injective M hroot hsourceImage.symm
    subst this
    rfl
  · rw [Equiv.swap_apply_of_ne_of_ne hsource_anchor hsource_ne_freshL]
      at hsourceImage
    exact absurd (hsourceImage ▸ hsource)
      (globalFFreshRoot_not_mem M hroot k)

end

end Boltzmann.Molecule
