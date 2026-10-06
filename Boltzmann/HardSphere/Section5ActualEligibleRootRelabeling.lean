module

public import Boltzmann.HardSphere.Equation587OriginalRootRelabeling
public import Boltzmann.HardSphere.Definition514AnyRootMarkedClassFiberEquiv

/-!
# Actual eligible marked classes under a change of literal roots

An ambient permutation transports the original representative and its entire
previous-label marking together. The existing root-descent predicate and
marked quotient relation are preserved and reflected. Restriction to the
original eligible AnyRoot fiber therefore gives a genuine finite-index
relabeling, with a reader for every displayed representative.

Only the action on the current roots determines the resulting marked class.
This permits a separately constructed order-preserving extension on a
particular representative to read the same class as the chosen root extension.
No weight, integral, or order invariance is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualEligibleRootRelabeling
open Classical Boltzmann.Molecule
open Definition514MarkedExactFAtRootIso
open Equation587OriginalRootRelabeling
noncomputable section

variable {caps : Definition57Parameters} {ell : ℕ} {Q R : Finset ℕ}

/-- Relabel the actual original marked representative. The molecule data are
unchanged and its previous labels are exactly their image under `sigma`. -/
def actualMarkedRelabel (sigma : Equiv.Perm ℕ) (rootImage : Q.image sigma = R)
    (marked : Definition514MarkedExactFAtRoot caps ell Q) :
    Definition514MarkedExactFAtRoot caps ell R where
  molecule := representativeEquiv sigma rootImage marked.molecule
  previousLabels := marked.previousLabels.image sigma
  previousLabels_subset := by
    change marked.previousLabels.image sigma ⊆
      (marked.molecule.1.postcomposeLabels sigma).labels.labelSet
    rw [LabeledMolecule.postcomposeLabels_labelSet]
    exact Finset.image_subset_image marked.previousLabels_subset

/-- The unchanged physical line has its previous marking precisely when the
original line did; this includes all previous-label subsets. -/
theorem actualMarkedRelabel_previous_mem_map (sigma : Equiv.Perm ℕ)
    (rootImage : Q.image sigma = R)
    (marked : Definition514MarkedExactFAtRoot caps ell Q)
    (line : marked.molecule.1.data.incidence.Line) :
    (actualMarkedRelabel sigma rootImage marked).molecule.1.labels line ∈
        (actualMarkedRelabel sigma rootImage marked).previousLabels ↔
      marked.molecule.1.labels line ∈ marked.previousLabels := by
  change sigma (marked.molecule.1.labels line) ∈ marked.previousLabels.image sigma ↔ _
  constructor
  · intro mapped
    obtain ⟨label, belongs, equal⟩ := Finset.mem_image.mp mapped
    exact (sigma.injective equal).symm ▸ belongs
  · intro belongs
    exact Finset.mem_image.mpr ⟨marked.molecule.1.labels line, belongs, rfl⟩

/-- The original Definition-5.14 qualification is transported, including its
literal containment and root-descent clauses. -/
theorem actualMarkedRelabel_qualified_iff (sigma : Equiv.Perm ℕ)
    (rootImage : Q.image sigma = R)
    (marked : Definition514MarkedExactFAtRoot caps ell Q) :
    Definition514RootDescendsIntoLabels
        (actualMarkedRelabel sigma rootImage marked).molecule.1
        (actualMarkedRelabel sigma rootImage marked).previousLabels ↔
      Definition514RootDescendsIntoLabels marked.molecule.1 marked.previousLabels :=
  definition514RootDescendsIntoLabels_postcomposeLabels_image_iff
    marked.molecule.1 marked.previousLabels sigma

private theorem inverse_rootImage (sigma : Equiv.Perm ℕ)
    (rootImage : Q.image sigma = R) : R.image sigma.symm = Q := by
  rw [← rootImage, Finset.image_image, Equiv.symm_comp_self, Finset.image_id]

private theorem marked_ext {first second : Definition514MarkedExactFAtRoot caps ell Q}
    (molecules : first.molecule = second.molecule)
    (previous : first.previousLabels = second.previousLabels) : first = second := by
  cases first
  cases second
  cases molecules
  cases previous
  rfl

private def markedEquiv (sigma : Equiv.Perm ℕ) (rootImage : Q.image sigma = R) :
    Definition514MarkedExactFAtRoot caps ell Q ≃ Definition514MarkedExactFAtRoot caps ell R where
  toFun := actualMarkedRelabel sigma rootImage
  invFun := actualMarkedRelabel sigma.symm (inverse_rootImage sigma rootImage)
  left_inv marked := by
    apply marked_ext
    · exact (representativeEquiv sigma rootImage).symm_apply_apply marked.molecule
    · change (marked.previousLabels.image sigma).image sigma.symm = marked.previousLabels
      rw [Finset.image_image, Equiv.symm_comp_self, Finset.image_id]
  right_inv marked := by
    apply marked_ext
    · exact (representativeEquiv sigma rootImage).apply_symm_apply marked.molecule
    · change (marked.previousLabels.image sigma.symm).image sigma = marked.previousLabels
      rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]

private theorem marked_relation_iff (sigma : Equiv.Perm ℕ) (rootImage : Q.image sigma = R)
    (first second : Definition514MarkedExactFAtRoot caps ell Q) :
    Definition514MarkedExactFAtRootEquivalent
        (actualMarkedRelabel sigma rootImage first) (actualMarkedRelabel sigma rootImage second) ↔
      Definition514MarkedExactFAtRootEquivalent first second := by
  constructor
  · rintro ⟨iso⟩
    refine ⟨⟨⟨iso.moleculeIso.dataIso,
      fun line root => sigma.injective (iso.moleculeIso.rootLabel_map line root)⟩, ?_⟩⟩
    intro line
    exact (actualMarkedRelabel_previous_mem_map sigma rootImage second
      (iso.moleculeIso.dataIso.incidenceIso.lineEquiv line)).symm.trans
        ((iso.previous_mem_map line).trans
          (actualMarkedRelabel_previous_mem_map sigma rootImage first line))
  · rintro ⟨iso⟩
    refine ⟨⟨⟨iso.moleculeIso.dataIso,
      fun line root => congrArg sigma (iso.moleculeIso.rootLabel_map line root)⟩, ?_⟩⟩
    intro line
    exact (actualMarkedRelabel_previous_mem_map sigma rootImage second
      (iso.moleculeIso.dataIso.incidenceIso.lineEquiv line)).trans
        ((iso.previous_mem_map line).trans
          (actualMarkedRelabel_previous_mem_map sigma rootImage first line).symm)

private def markedClassEquiv (sigma : Equiv.Perm ℕ) (rootImage : Q.image sigma = R) :
    Definition514MarkedExactFAtRootClass caps ell Q ≃ Definition514MarkedExactFAtRootClass caps ell R :=
  Quotient.congr (markedEquiv sigma rootImage)
    (fun first second => (marked_relation_iff sigma rootImage first second).symm)

private abbrev RootFiber (caps : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ) :=
  {c : Definition514AnyRootMarkedExactFClass caps ell //
    definition514AnyRootMarkedExactFClassRootLabels caps ell c = Q}

private def fiberEquiv (sigma : Equiv.Perm ℕ) (rootImage : Q.image sigma = R) :
    RootFiber caps ell Q ≃ RootFiber caps ell R :=
  (definition514AnyRootMarkedExactFClassFiberEquiv caps ell Q).trans
    ((markedClassEquiv sigma rootImage).trans
      (definition514AnyRootMarkedExactFClassFiberEquiv caps ell R).symm)

private theorem fiberEquiv_mk (sigma : Equiv.Perm ℕ) (rootImage : Q.image sigma = R)
    (marked : Definition514MarkedExactFAtRoot caps ell Q) :
    fiberEquiv sigma rootImage
        ⟨definition514AnyRootMarkedExactFClass caps ell ⟨Q, marked⟩, rfl⟩ =
      ⟨definition514AnyRootMarkedExactFClass caps ell
        ⟨R, actualMarkedRelabel sigma rootImage marked⟩, rfl⟩ := by
  change (definition514AnyRootMarkedExactFClassFiberEquiv caps ell R).symm
    (markedClassEquiv sigma rootImage
      (definition514AnyRootMarkedExactFClassFiberEquiv caps ell Q
        ⟨definition514AnyRootMarkedExactFClass caps ell ⟨Q, marked⟩, rfl⟩)) = _
  rw [definition514AnyRootMarkedExactFClassFiberEquiv_mk]
  rfl

private theorem fiberEligible_iff (sigma : Equiv.Perm ℕ) (rootImage : Q.image sigma = R)
    (c : RootFiber caps ell Q) :
    Definition514Equation561RetainedClassEligible caps ell (fiberEquiv sigma rootImage c).1 ↔
      Definition514Equation561RetainedClassEligible caps ell c.1 := by
  rw [definition514AnyRootMarkedExactFClassFiberEquiv_eligible_iff,
    definition514AnyRootMarkedExactFClassFiberEquiv_eligible_iff]
  have read : definition514AnyRootMarkedExactFClassFiberEquiv caps ell R
      (fiberEquiv sigma rootImage c) = markedClassEquiv sigma rootImage
        (definition514AnyRootMarkedExactFClassFiberEquiv caps ell Q c) :=
    (definition514AnyRootMarkedExactFClassFiberEquiv caps ell R).apply_symm_apply _
  rw [read]
  constructor
  · rintro ⟨marked, same, qualified⟩
    let old := (markedEquiv sigma rootImage).symm marked
    have recovered : actualMarkedRelabel sigma rootImage old = marked :=
      (markedEquiv sigma rootImage).apply_symm_apply marked
    refine ⟨old, ?_, (actualMarkedRelabel_qualified_iff sigma rootImage old).mp ?_⟩
    · apply (markedClassEquiv sigma rootImage).injective
      change definition514MarkedExactFAtRootClass caps ell R
        (actualMarkedRelabel sigma rootImage old) = _
      rw [recovered]
      exact same
    · rw [recovered]
      exact qualified
  · rintro ⟨marked, same, qualified⟩
    refine ⟨actualMarkedRelabel sigma rootImage marked, ?_,
      (actualMarkedRelabel_qualified_iff sigma rootImage marked).mpr qualified⟩
    exact congrArg (markedClassEquiv sigma rootImage) same

private abbrev Eligible (caps : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ) :=
  {c : Definition514AnyRootMarkedExactFClass caps ell //
    definition514AnyRootMarkedExactFClassRootLabels caps ell c = Q ∧
      Definition514Equation561RetainedClassEligible caps ell c}

private def eligibleReassociate (Q : Finset ℕ) :
    Eligible caps ell Q ≃ {c : RootFiber caps ell Q //
      Definition514Equation561RetainedClassEligible caps ell c.1} where
  toFun c := ⟨⟨c.1, c.2.1⟩, c.2.2⟩
  invFun c := ⟨c.1.1, c.1.2, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The genuine original eligible AnyRoot fibers are equivalent after an
actual root-image permutation. No representative or qualification is lost. -/
def actualEligibleClassEquiv (sigma : Equiv.Perm ℕ) (rootImage : Q.image sigma = R) :
    Eligible caps ell Q ≃ Eligible caps ell R :=
  (eligibleReassociate Q).trans
    ((Equiv.subtypeEquiv (fiberEquiv sigma rootImage)
      (p := fun c => Definition514Equation561RetainedClassEligible caps ell c.1)
      (q := fun c => Definition514Equation561RetainedClassEligible caps ell c.1)
      (fun c => (fiberEligible_iff sigma rootImage c).symm)).trans
        (eligibleReassociate R).symm)

/-- On any displayed qualified original representative, the eligible class
map is exactly simultaneous ambient relabeling of molecule and marking. -/
theorem actualEligibleClassEquiv_mk (sigma : Equiv.Perm ℕ) (rootImage : Q.image sigma = R)
    (marked : Definition514MarkedExactFAtRoot caps ell Q)
    (qualified : Definition514RootDescendsIntoLabels marked.molecule.1 marked.previousLabels) :
    actualEligibleClassEquiv sigma rootImage
        ⟨definition514AnyRootMarkedExactFClass caps ell ⟨Q, marked⟩,
          rfl, ⟨⟨Q, marked⟩, rfl, qualified⟩⟩ =
      ⟨definition514AnyRootMarkedExactFClass caps ell
        ⟨R, actualMarkedRelabel sigma rootImage marked⟩,
        rfl, ⟨⟨R, actualMarkedRelabel sigma rootImage marked⟩, rfl,
          (actualMarkedRelabel_qualified_iff sigma rootImage marked).mpr qualified⟩⟩ := by
  apply Subtype.ext
  change (fiberEquiv sigma rootImage
    ⟨definition514AnyRootMarkedExactFClass caps ell ⟨Q, marked⟩, rfl⟩).1 = _
  exact congrArg (fun c : RootFiber caps ell R => c.1)
    (fiberEquiv_mk sigma rootImage marked)

/-- Two ambient extensions agreeing on every original root yield the same
original marked class, even when their nonroot labels differ. -/
theorem actualMarkedRelabel_class_eq_of_eq_on_roots
    (sigma sigma' : Equiv.Perm ℕ) (rootImage : Q.image sigma = R)
    (rootImage' : Q.image sigma' = R) (same : ∀ label ∈ Q, sigma label = sigma' label)
    (marked : Definition514MarkedExactFAtRoot caps ell Q) :
    definition514AnyRootMarkedExactFClass caps ell
        ⟨R, actualMarkedRelabel sigma rootImage marked⟩ =
      definition514AnyRootMarkedExactFClass caps ell
        ⟨R, actualMarkedRelabel sigma' rootImage' marked⟩ := by
  apply Quotient.sound
  refine ⟨⟨⟨MoleculeDataIso.refl _, ?_⟩, ?_⟩⟩
  · intro line root
    let oldLine : marked.molecule.1.data.incidence.Line := line
    have belongs : marked.molecule.1.labels oldLine ∈ Q := by
      have member := (marked.molecule.1.labels.mem_rootLabelSet marked.molecule.1.data.layers _).mpr
        ⟨oldLine, root, rfl⟩
      exact (Iff.of_eq (congrArg (fun roots : Finset ℕ => marked.molecule.1.labels oldLine ∈ roots)
        (definition57ExactFAtRoot_rootLabelSet_eq marked.molecule))).mp member
    exact (same _ belongs).symm
  · intro line
    exact (actualMarkedRelabel_previous_mem_map sigma' rootImage' marked line).trans
      (actualMarkedRelabel_previous_mem_map sigma rootImage marked line).symm

end
end Boltzmann.HardSphere.Section5ActualEligibleRootRelabeling
