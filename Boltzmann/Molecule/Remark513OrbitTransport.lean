module

public import Boltzmann.Molecule.Remark513NormalizedOrbit
public import Boltzmann.Molecule.PhysicalLabelIsomorphism

/-!
# Transport of the fixed-carrier orbit in Remark 5.13

The fixed-carrier average is independent of the chosen normalized
Definition-3.3 representative once the raw term is invariant under exact
physical-label-preserving molecule isomorphisms.

A Definition-3.3 isomorphism preserves only root labels, so conjugating a
root-fixing permutation by its line equivalence does not in general align
the non-root physical labels.  Instead, equality of the two complete label
sets supplies a second line equivalence which matches every physical label.
The required reindexing sends a source permutation through the inverse data
line equivalence and then through this label-matching equivalence.  Its
result fixes every target root line because the two equivalences agree on
root lines.

The covariance hypothesis below is deliberately stated only for supplied
`PhysicalLabeledMoleculeIso` witnesses.  No covariance of a concrete paper
operator is asserted, and no function on the global Definition-5.11 quotient
is defined here.
-/

@[expose] public section

namespace Boltzmann.Molecule

open scoped BigOperators

noncomputable section

namespace LabeledMoleculeIso

variable {source target : LabeledMolecule}

/-! ## Alignment of all physical labels -/

/-- Equality of the complete physical-label sets determines an equivalence
from source lines to target lines which preserves every physical label.

This equivalence need not preserve the molecule incidence structure.  It is
used only to align the two finite relabeling orbits. -/
noncomputable def physicalLabelLineEquiv
    (_iso : LabeledMoleculeIso source target)
    (labelSetEq : target.labels.labelSet = source.labels.labelSet) :
    source.data.incidence.Line ≃ target.data.incidence.Line := by
  let matchingLine : source.data.incidence.Line →
      target.data.incidence.Line := fun line =>
    Classical.choose
      ((target.labels.mem_labelSet (source.labels line)).mp (by
        rw [labelSetEq]
        exact (source.labels.mem_labelSet (source.labels line)).mpr
          ⟨line, rfl⟩))
  have matchingLabel : ∀ line,
      target.labels (matchingLine line) = source.labels line := fun line =>
    Classical.choose_spec
      ((target.labels.mem_labelSet (source.labels line)).mp (by
        rw [labelSetEq]
        exact (source.labels.mem_labelSet (source.labels line)).mpr
          ⟨line, rfl⟩))
  have matchingLineInjective : Function.Injective matchingLine := by
    intro first second h
    apply source.labels.injective
    rw [← matchingLabel first, ← matchingLabel second, h]
  have matchingLineSurjective : Function.Surjective matchingLine := by
    intro targetLine
    obtain ⟨sourceLine, hsourceLabel⟩ :=
      (source.labels.mem_labelSet (target.labels targetLine)).mp (by
        rw [← labelSetEq]
        exact (target.labels.mem_labelSet (target.labels targetLine)).mpr
          ⟨targetLine, rfl⟩)
    refine ⟨sourceLine, ?_⟩
    apply target.labels.injective
    rw [matchingLabel sourceLine, hsourceLabel]
  exact Equiv.ofBijective matchingLine
    ⟨matchingLineInjective, matchingLineSurjective⟩

/-- The label-matching line equivalence has its defining physical-label
transport law. -/
@[simp] theorem physicalLabelLineEquiv_label
    (iso : LabeledMoleculeIso source target)
    (labelSetEq : target.labels.labelSet = source.labels.labelSet)
    (line : source.data.incidence.Line) :
    target.labels (iso.physicalLabelLineEquiv labelSetEq line) =
      source.labels line := by
  unfold physicalLabelLineEquiv
  exact Classical.choose_spec
    ((target.labels.mem_labelSet (source.labels line)).mp (by
      rw [labelSetEq]
      exact (source.labels.mem_labelSet (source.labels line)).mpr
        ⟨line, rfl⟩))

/-- On root lines, complete label matching agrees with the line equivalence
already stored by the Definition-3.3 isomorphism. -/
theorem physicalLabelLineEquiv_eq_dataLineEquiv_of_isRootLine
    (iso : LabeledMoleculeIso source target)
    (labelSetEq : target.labels.labelSet = source.labels.labelSet)
    (line : source.data.incidence.Line)
    (hroot : source.data.layers.IsRootLine line) :
    iso.physicalLabelLineEquiv labelSetEq line =
      iso.dataIso.incidenceIso.lineEquiv line := by
  apply target.labels.injective
  rw [iso.physicalLabelLineEquiv_label labelSetEq line,
    iso.rootLabel_map line hroot]

/-! ## The orbit-index equivalence -/

/-- Transport a source root-fixing permutation to the target orbit.  The
target line is first pulled back by the molecule-data isomorphism, permuted
on the source carrier, and then sent to the unique target line carrying the
same physical label. -/
noncomputable def transportNonrootLinePermutation
    (iso : LabeledMoleculeIso source target)
    (labelSetEq : target.labels.labelSet = source.labels.labelSet)
    (permutation : NonrootLinePermutation source) :
    NonrootLinePermutation target := by
  let alignment := iso.physicalLabelLineEquiv labelSetEq
  refine ⟨iso.dataIso.incidenceIso.lineEquiv.symm.trans
      (permutation.val.trans alignment), ?_⟩
  intro targetLine htargetRoot
  let sourceLine := iso.dataIso.incidenceIso.lineEquiv.symm targetLine
  have hline : iso.dataIso.incidenceIso.lineEquiv sourceLine = targetLine :=
    iso.dataIso.incidenceIso.lineEquiv.apply_symm_apply targetLine
  have hsourceRoot : source.data.layers.IsRootLine sourceLine :=
    (iso.dataIso.isRootLine_iff sourceLine).mp (by
      simpa [hline] using htargetRoot)
  change alignment (permutation.val sourceLine) = targetLine
  rw [permutation.2 sourceLine hsourceRoot]
  exact (iso.physicalLabelLineEquiv_eq_dataLineEquiv_of_isRootLine
    labelSetEq sourceLine hsourceRoot).trans hline

/-- The transported permutation maps the data image of a source line to the
label-matching image of the permuted source line. -/
@[simp] theorem transportNonrootLinePermutation_apply_dataLineEquiv
    (iso : LabeledMoleculeIso source target)
    (labelSetEq : target.labels.labelSet = source.labels.labelSet)
    (permutation : NonrootLinePermutation source)
    (line : source.data.incidence.Line) :
    (iso.transportNonrootLinePermutation labelSetEq permutation).val
        (iso.dataIso.incidenceIso.lineEquiv line) =
      iso.physicalLabelLineEquiv labelSetEq (permutation.val line) := by
  simp [transportNonrootLinePermutation]

/-- The reverse affine transport of a target root-fixing permutation. -/
noncomputable def inverseTransportNonrootLinePermutation
    (iso : LabeledMoleculeIso source target)
    (labelSetEq : target.labels.labelSet = source.labels.labelSet)
    (permutation : NonrootLinePermutation target) :
    NonrootLinePermutation source := by
  let alignment := iso.physicalLabelLineEquiv labelSetEq
  refine ⟨iso.dataIso.incidenceIso.lineEquiv.trans
      (permutation.val.trans alignment.symm), ?_⟩
  intro sourceLine hsourceRoot
  have htargetRoot : target.data.layers.IsRootLine
      (iso.dataIso.incidenceIso.lineEquiv sourceLine) :=
    (iso.dataIso.isRootLine_iff sourceLine).mpr hsourceRoot
  change alignment.symm
      (permutation.val (iso.dataIso.incidenceIso.lineEquiv sourceLine)) =
    sourceLine
  rw [permutation.2 _ htargetRoot]
  exact alignment.symm_apply_eq.mpr
    (iso.physicalLabelLineEquiv_eq_dataLineEquiv_of_isRootLine
      labelSetEq sourceLine hsourceRoot).symm

/-- The exact equivalence between the two finite root-fixing permutation
types which aligns the physical labels of corresponding orbit terms. -/
noncomputable def remark513NonrootLinePermutationEquiv
    (iso : LabeledMoleculeIso source target)
    (labelSetEq : target.labels.labelSet = source.labels.labelSet) :
    NonrootLinePermutation source ≃ NonrootLinePermutation target where
  toFun := iso.transportNonrootLinePermutation labelSetEq
  invFun := iso.inverseTransportNonrootLinePermutation labelSetEq
  left_inv permutation := by
    apply Subtype.ext
    apply Equiv.ext
    intro line
    simp [transportNonrootLinePermutation,
      inverseTransportNonrootLinePermutation]
  right_inv permutation := by
    apply Subtype.ext
    apply Equiv.ext
    intro line
    simp [transportNonrootLinePermutation,
      inverseTransportNonrootLinePermutation]

/-- Corresponding orbit terms are related by a complete
physical-label-preserving molecule isomorphism. -/
def relabeledPhysicalIso
    (iso : LabeledMoleculeIso source target)
    (labelSetEq : target.labels.labelSet = source.labels.labelSet)
    (permutation : NonrootLinePermutation source) :
    PhysicalLabeledMoleculeIso
      (source.relabelByNonrootPermutation permutation)
      (target.relabelByNonrootPermutation
        (iso.remark513NonrootLinePermutationEquiv labelSetEq permutation)) where
  dataIso := iso.dataIso
  label_map line := by
    change target.labels
        ((iso.transportNonrootLinePermutation labelSetEq permutation).val
          (iso.dataIso.incidenceIso.lineEquiv line)) =
      source.labels (permutation.val line)
    rw [iso.transportNonrootLinePermutation_apply_dataLineEquiv
      labelSetEq permutation line,
      iso.physicalLabelLineEquiv_label labelSetEq]

/-! ## Normalized representatives -/

/-- Two normalized representatives related by a Definition-3.3 isomorphism
have equal complete physical-label sets.  The equality of particle-line
numbers supplied by the data isomorphism is essential here. -/
theorem labelSet_eq_of_remark513NormalizedLabelSet
    (iso : LabeledMoleculeIso source target)
    (sourceNormalized : Remark513NormalizedLabelSet source)
    (targetNormalized : Remark513NormalizedLabelSet target) :
    target.labels.labelSet = source.labels.labelSet := by
  rw [targetNormalized, sourceNormalized,
    iso.dataIso.particleLineNumber_eq]

end LabeledMoleculeIso

/-! ## Covariant transport of the finite sum and average -/

/-- A real-valued raw representative term is physically invariant when every
supplied physical-label-preserving isomorphism identifies its two values.
This is a natural sufficient covariance hypothesis for the transport results
below; no claim of logical minimality is intended. -/
def Remark513PhysicalInvariant (rawTerm : LabeledMolecule → ℝ) : Prop :=
  ∀ {source target : LabeledMolecule},
    PhysicalLabeledMoleculeIso source target →
      rawTerm source = rawTerm target

/-- Equality of the complete label sets and physical invariance of the raw
term make the fixed-carrier orbit sum invariant under an arbitrary supplied
Definition-3.3 isomorphism. -/
theorem remark513FixedCarrierOrbitSum_eq_of_iso
    {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target)
    (labelSetEq : target.labels.labelSet = source.labels.labelSet)
    (rawTerm : LabeledMolecule → ℝ)
    (rawInvariant : Remark513PhysicalInvariant rawTerm) :
    remark513FixedCarrierOrbitSum source rawTerm =
      remark513FixedCarrierOrbitSum target rawTerm := by
  rw [remark513FixedCarrierOrbitSum, remark513FixedCarrierOrbitSum]
  calc
    (∑ permutation : NonrootLinePermutation source,
        rawTerm (source.relabelByNonrootPermutation permutation)) =
        ∑ permutation : NonrootLinePermutation source,
          rawTerm (target.relabelByNonrootPermutation
            (iso.remark513NonrootLinePermutationEquiv labelSetEq
              permutation)) := by
      apply Finset.sum_congr rfl
      intro permutation _
      exact rawInvariant (iso.relabeledPhysicalIso labelSetEq permutation)
    _ = ∑ permutation : NonrootLinePermutation target,
          rawTerm (target.relabelByNonrootPermutation permutation) :=
      Equiv.sum_comp
        (iso.remark513NonrootLinePermutationEquiv labelSetEq)
        (fun permutation : NonrootLinePermutation target =>
          rawTerm (target.relabelByNonrootPermutation permutation))

/-- The fixed-carrier orbit sum is invariant across normalized
Definition-3.3 representatives. -/
theorem remark513FixedCarrierOrbitSum_eq_of_normalized_iso
    {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target)
    (sourceNormalized : Remark513NormalizedLabelSet source)
    (targetNormalized : Remark513NormalizedLabelSet target)
    (rawTerm : LabeledMolecule → ℝ)
    (rawInvariant : Remark513PhysicalInvariant rawTerm) :
    remark513FixedCarrierOrbitSum source rawTerm =
      remark513FixedCarrierOrbitSum target rawTerm :=
  remark513FixedCarrierOrbitSum_eq_of_iso iso
    (iso.labelSet_eq_of_remark513NormalizedLabelSet
      sourceNormalized targetNormalized)
    rawTerm rawInvariant

/-- Equality of the complete label sets and physical invariance of the raw
term make the normalized fixed-carrier average invariant under an arbitrary
supplied Definition-3.3 isomorphism. -/
theorem remark513FixedCarrierOrbitAverage_eq_of_iso
    {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target)
    (labelSetEq : target.labels.labelSet = source.labels.labelSet)
    (rawTerm : LabeledMolecule → ℝ)
    (rawInvariant : Remark513PhysicalInvariant rawTerm) :
    remark513FixedCarrierOrbitAverage source rawTerm =
      remark513FixedCarrierOrbitAverage target rawTerm := by
  rw [remark513FixedCarrierOrbitAverage_eq_sum_div_card,
    remark513FixedCarrierOrbitAverage_eq_sum_div_card,
    remark513FixedCarrierOrbitSum_eq_of_iso iso labelSetEq rawTerm
      rawInvariant]
  congr 1
  exact_mod_cast Fintype.card_congr
    (iso.remark513NonrootLinePermutationEquiv labelSetEq)

/-- The fixed-carrier orbit average is invariant across normalized
Definition-3.3 representatives, provided the raw term has the exact physical
isomorphism invariance required by the orbit transport. -/
theorem remark513FixedCarrierOrbitAverage_eq_of_normalized_iso
    {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target)
    (sourceNormalized : Remark513NormalizedLabelSet source)
    (targetNormalized : Remark513NormalizedLabelSet target)
    (rawTerm : LabeledMolecule → ℝ)
    (rawInvariant : Remark513PhysicalInvariant rawTerm) :
    remark513FixedCarrierOrbitAverage source rawTerm =
      remark513FixedCarrierOrbitAverage target rawTerm :=
  remark513FixedCarrierOrbitAverage_eq_of_iso iso
    (iso.labelSet_eq_of_remark513NormalizedLabelSet
      sourceNormalized targetNormalized)
    rawTerm rawInvariant

end

end Boltzmann.Molecule
