module

public import Boltzmann.HardSphere.Definition514RetainedClassEligibility
public import Boltzmann.HardSphere.Definition514MarkedExactFRelabeling
public import Boltzmann.HardSphere.Remark513Equation532Definition511RegularFinite

/-!
# Finiteness of the original fixed-root marked class carrier

Proposition 5.16, (5.61)--(5.69), printed pp. 52--54, retains a literal
root set and a previous-label marking. The existing regular Definition-5.11
quotient is finite at an initial-interval root set. First, a single ambient
permutation sends an arbitrary fixed root set to that interval. Its action
descends through the actual Definition-3.3 relation and reflects that relation
by injectivity of the same permutation. This gives finiteness at the original
literal root set, including the empty set.

Next, each unmarked class has a chosen actual representative with finitely
many lines. All subsets of those lines supply a finite cover of the ORIGINAL
marked quotient. Surjectivity transports the pulled-back previous-line set
through the actual molecule isomorphism and then takes its actual label
image. Both fields of the original marked isomorphism are proved. No new
quotient, normalized marking, cardinality hypothesis, or legacy/corrected
predicate identification is introduced. This is a finiteness statement, not
an identification of raw orbit weights or a proof of (5.61).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Classical

noncomputable section

private def rootNormalizedRepresentative
    (parameters : Definition57Parameters) (ell : ℕ) (H : Finset ℕ)
    (representative : Definition57ExactFAtRoot parameters ell H) :
    Definition57ExactFAtRoot parameters ell (Finset.Icc 1 H.card) := by
  refine ⟨representative.1.postcomposeLabels
    (definition514RootSetNormalizationPermutation H), ?_⟩
  have normalized := representative.2.postcomposeLabels
    (definition514RootSetNormalizationPermutation H)
  rw [definition514RootSetNormalizationPermutation_image H] at normalized
  exact normalized

private def rootNormalizedClass
    (parameters : Definition57Parameters) (ell : ℕ) (H : Finset ℕ) :
    Definition511FAtRoot parameters ell H →
      Definition511FAtRoot parameters ell (Finset.Icc 1 H.card) :=
  Quotient.lift
    (fun representative ↦ definition511FAtRootClass parameters ell
      (Finset.Icc 1 H.card)
      (rootNormalizedRepresentative parameters ell H representative))
    (by
      intro source target equivalent
      obtain ⟨iso⟩ := equivalent
      apply Quotient.sound
      refine ⟨{
        dataIso := iso.dataIso
        rootLabel_map := ?_ }⟩
      intro line root
      exact congrArg (definition514RootSetNormalizationPermutation H)
        (iso.rootLabel_map line root))

private theorem rootNormalizedClass_injective
    (parameters : Definition57Parameters) (ell : ℕ) (H : Finset ℕ) :
    Function.Injective (rootNormalizedClass parameters ell H) := by
  intro first second
  refine Quotient.inductionOn₂ first second ?_
  intro source target equal
  have equivalent : LabeledMoleculeEquivalent
      (rootNormalizedRepresentative parameters ell H source).1
      (rootNormalizedRepresentative parameters ell H target).1 :=
    Quotient.exact equal
  obtain ⟨iso⟩ := equivalent
  apply Quotient.sound
  refine ⟨{
    dataIso := iso.dataIso
    rootLabel_map := ?_ }⟩
  intro line root
  exact (definition514RootSetNormalizationPermutation H).injective
    (iso.rootLabel_map line root)

/-- The existing arbitrary-literal-root Definition-5.11 quotient is finite.
The proof uses a single exact ambient permutation and reflects genuine
Definition-3.3 isomorphisms; it includes the empty root set. -/
theorem definition511FAtRoot_finite
    {parameters : Definition57Parameters} {ell : ℕ} {H : Finset ℕ} :
    Finite (Definition511FAtRoot parameters ell H) := by
  letI : Finite (Definition511F parameters ell H.card) := definition511F_finite
  letI : Finite
      (Definition511FAtRoot parameters ell (Finset.Icc 1 H.card)) :=
    Finite.of_injective (definition511FAtRootIccEquiv parameters ell H.card)
      (definition511FAtRootIccEquiv parameters ell H.card).injective
  exact Finite.of_injective (rootNormalizedClass parameters ell H)
    (rootNormalizedClass_injective parameters ell H)

private def markedClassFiniteCover
    (parameters : Definition57Parameters) (ell : ℕ) (H : Finset ℕ) :
    (Σ c : Definition511FAtRoot parameters ell H,
      Finset c.out.1.data.incidence.Line) →
      Definition514MarkedExactFAtRootClass parameters ell H :=
  fun indexed ↦ definition514MarkedExactFAtRootClass parameters ell H {
    molecule := indexed.1.out
    previousLabels := indexed.2.image indexed.1.out.1.labels
    previousLabels_subset := by
      intro label member
      obtain ⟨line, _selected, rfl⟩ := Finset.mem_image.mp member
      exact (indexed.1.out.1.labels.mem_labelSet
        (indexed.1.out.1.labels line)).mpr ⟨line, rfl⟩ }

private theorem markedClassFiniteCover_surjective
    (parameters : Definition57Parameters) (ell : ℕ) (H : Finset ℕ) :
    Function.Surjective (markedClassFiniteCover parameters ell H) := by
  intro c
  refine Quotient.inductionOn c ?_
  intro marked
  let unmarked := definition511FAtRootClass parameters ell H marked.molecule
  let representative := unmarked.out
  have sameClass : definition511FAtRootClass parameters ell H
      marked.molecule =
        definition511FAtRootClass parameters ell H representative :=
    (Quotient.out_eq unmarked).symm
  obtain ⟨iso⟩ := (definition511FAtRootClass_eq_iff parameters ell H
    marked.molecule representative).mp sameClass
  let selected : Finset representative.1.data.incidence.Line :=
    (marked.molecule.1.labels.linesLabeledBy marked.previousLabels).image
      iso.dataIso.incidenceIso.lineEquiv
  refine ⟨⟨unmarked, selected⟩, ?_⟩
  symm
  apply Quotient.sound
  refine ⟨{
    moleculeIso := iso
    previous_mem_map := ?_ }⟩
  intro line
  change representative.1.labels (iso.dataIso.incidenceIso.lineEquiv line) ∈
      selected.image representative.1.labels ↔
    marked.molecule.1.labels line ∈ marked.previousLabels
  constructor
  · intro member
    obtain ⟨targetLine, targetMember, labelEq⟩ := Finset.mem_image.mp member
    have targetEq : targetLine = iso.dataIso.incidenceIso.lineEquiv line :=
      representative.1.labels.injective labelEq
    obtain ⟨sourceLine, sourceMember, lineEq⟩ := Finset.mem_image.mp targetMember
    have sourceEq : sourceLine = line :=
      iso.dataIso.incidenceIso.lineEquiv.injective (lineEq.trans targetEq)
    have previous := (marked.molecule.1.labels.mem_linesLabeledBy
      marked.previousLabels sourceLine).mp sourceMember
    exact sourceEq ▸ previous
  · intro previous
    apply Finset.mem_image.mpr
    refine ⟨iso.dataIso.incidenceIso.lineEquiv line, ?_, rfl⟩
    apply Finset.mem_image.mpr
    exact ⟨line, (marked.molecule.1.labels.mem_linesLabeledBy
      marked.previousLabels line).mpr previous, rfl⟩

/-- The ORIGINAL fixed-literal-root marked quotient is finite. Its finite
cover records subsets of the actual line carrier of an unmarked-class
representative, and its surjectivity proves the original simultaneous
marked isomorphism. No finiteness assumption is added. -/
theorem definition514MarkedExactFAtRootClass_finite
    {parameters : Definition57Parameters} {ell : ℕ} {H : Finset ℕ} :
    Finite (Definition514MarkedExactFAtRootClass parameters ell H) := by
  letI : Finite (Definition511FAtRoot parameters ell H) :=
    definition511FAtRoot_finite
  letI : Finite (Σ c : Definition511FAtRoot parameters ell H,
      Finset c.out.1.data.incidence.Line) := inferInstance
  exact Finite.of_surjective (markedClassFiniteCover parameters ell H)
    (markedClassFiniteCover_surjective parameters ell H)

end

end Boltzmann.HardSphere
