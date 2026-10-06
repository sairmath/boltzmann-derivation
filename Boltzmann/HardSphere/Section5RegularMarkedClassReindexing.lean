module

public import Boltzmann.HardSphere.Equation587OriginalSectionRigidity
public import Boltzmann.HardSphere.Definition514CoveredOuterClassEquiv

/-!
# Original regular-class and previous-label sums are the marked-class sum

The actual regular correlation orbit expands into all previous-label subsets
of each chosen regular representative.  The existing finite-cover argument
gives surjectivity onto the ORIGINAL marked quotient.  Existing rooted line
rigidity also gives injectivity, so no fiber multiplicity is discarded.
The resulting finite reindexing is the outer interface needed before the
covered equation-(5.61) decoder.  All literal root labels are retained.

The representative section is the existing one: an actual normalized anchor
can be selected in its present branch and the quotient representative in its
absent branch.  No constancy of individual nonroot-permutation terms, weight
naturality, or pointwise equation-(5.15) certificate is used here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Equation587OriginalClassSections
open scoped BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

private abbrev Choices (selector : RepresentativeSection parameters ell Q) :=
  Σ cls : Definition511FAtRoot parameters ell Q,
    {previous : Finset ℕ // previous ∈ (selector.choose cls).1.labels.labelSet.powerset}

private def markedChoice (selector : RepresentativeSection parameters ell Q)
    (choice : Choices selector) : Definition514MarkedExactFAtRoot parameters ell Q where
  molecule := selector.choose choice.1
  previousLabels := choice.2.1
  previousLabels_subset := Finset.mem_powerset.mp choice.2.2

private def markedClass (selector : RepresentativeSection parameters ell Q)
    (choice : Choices selector) : Definition514MarkedExactFAtRootClass parameters ell Q :=
  definition514MarkedExactFAtRootClass parameters ell Q (markedChoice selector choice)

private theorem markedClass_injective (selector : RepresentativeSection parameters ell Q) :
    Function.Injective (markedClass selector) := by
  rintro ⟨first, firstPrevious⟩ ⟨second, secondPrevious⟩ equal
  obtain ⟨iso⟩ := (definition514MarkedExactFAtRootClass_eq_iff parameters ell Q
    (markedChoice selector ⟨first, firstPrevious⟩)
    (markedChoice selector ⟨second, secondPrevious⟩)).mp equal
  have representativeClass :
      definition511FAtRootClass parameters ell Q (selector.choose first) =
        definition511FAtRootClass parameters ell Q (selector.choose second) :=
    (definition511FAtRootClass_eq_iff parameters ell Q _ _).mpr ⟨iso.moleculeIso⟩
  have sameClass : first = second :=
    (selector.class_choose first).symm.trans
      (representativeClass.trans (selector.class_choose second))
  subst second
  have membership (line : (selector.choose first).1.data.incidence.Line) :
      (selector.choose first).1.labels line ∈ secondPrevious.1 ↔
        (selector.choose first).1.labels line ∈ firstPrevious.1 := by
    have mapped := iso.previous_mem_map line
    change (selector.choose first).1.labels
        (iso.moleculeIso.dataIso.incidenceIso.lineEquiv line) ∈ secondPrevious.1 ↔
      (selector.choose first).1.labels line ∈ firstPrevious.1 at mapped
    have fixed := Equation587OriginalSectionRigidity.regular_line_fixed
      (selector.choose first) iso.moleculeIso line
    exact (congrArg (fun mappedLine =>
      (selector.choose first).1.labels mappedLine ∈ secondPrevious.1 ↔
        (selector.choose first).1.labels line ∈ firstPrevious.1) fixed).mp mapped
  have samePrevious : firstPrevious = secondPrevious := by
    apply Subtype.ext
    ext label
    constructor
    · intro member
      obtain ⟨line, rfl⟩ := ((selector.choose first).1.labels.mem_labelSet label).mp
        (Finset.mem_powerset.mp firstPrevious.2 member)
      exact (membership line).mpr member
    · intro member
      obtain ⟨line, rfl⟩ := ((selector.choose first).1.labels.mem_labelSet label).mp
        (Finset.mem_powerset.mp secondPrevious.2 member)
      exact (membership line).mp member
  subst secondPrevious
  rfl

private theorem markedClass_surjective (selector : RepresentativeSection parameters ell Q) :
    Function.Surjective (markedClass selector) := by
  intro cls
  refine Quotient.inductionOn cls ?_
  intro marked
  let unmarked := definition511FAtRootClass parameters ell Q marked.molecule
  obtain ⟨iso⟩ := (definition511FAtRootClass_eq_iff parameters ell Q marked.molecule
    (selector.choose unmarked)).mp (selector.class_choose unmarked).symm
  let selected : Finset (selector.choose unmarked).1.data.incidence.Line :=
    (marked.molecule.1.labels.linesLabeledBy marked.previousLabels).image
      iso.dataIso.incidenceIso.lineEquiv
  let previous := selected.image (selector.choose unmarked).1.labels
  have subset : previous ⊆ (selector.choose unmarked).1.labels.labelSet := by
    intro label member
    obtain ⟨line, _selected, rfl⟩ := Finset.mem_image.mp member
    exact ((selector.choose unmarked).1.labels.mem_labelSet _).mpr ⟨line, rfl⟩
  refine ⟨⟨unmarked, ⟨previous, Finset.mem_powerset.mpr subset⟩⟩, ?_⟩
  symm
  apply Quotient.sound
  refine ⟨{ moleculeIso := iso, previous_mem_map := ?_ }⟩
  intro line
  change (selector.choose unmarked).1.labels (iso.dataIso.incidenceIso.lineEquiv line) ∈
      selected.image (selector.choose unmarked).1.labels ↔
    marked.molecule.1.labels line ∈ marked.previousLabels
  constructor
  · intro member
    obtain ⟨targetLine, targetMember, labelEq⟩ := Finset.mem_image.mp member
    have targetEq : targetLine = iso.dataIso.incidenceIso.lineEquiv line :=
      (selector.choose unmarked).1.labels.injective labelEq
    obtain ⟨sourceLine, sourceMember, lineEq⟩ := Finset.mem_image.mp targetMember
    have sourceEq : sourceLine = line :=
      iso.dataIso.incidenceIso.lineEquiv.injective (lineEq.trans targetEq)
    have previousMember := (marked.molecule.1.labels.mem_linesLabeledBy
      marked.previousLabels sourceLine).mp sourceMember
    exact sourceEq ▸ previousMember
  · intro previousMember
    apply Finset.mem_image.mpr
    refine ⟨iso.dataIso.incidenceIso.lineEquiv line, ?_, rfl⟩
    exact Finset.mem_image.mpr
      ⟨line, (marked.molecule.1.labels.mem_linesLabeledBy
        marked.previousLabels line).mpr previousMember, rfl⟩

/-- Each original regular class and each actual previous-label subset give
exactly one original marked class. The existing section and literal root set
are unchanged. -/
def section5RegularMarkedClassEquiv (selector : RepresentativeSection parameters ell Q) :
    (Σ cls : Definition511FAtRoot parameters ell Q,
      {previous : Finset ℕ // previous ∈ (selector.choose cls).1.labels.labelSet.powerset}) ≃
      Definition514MarkedExactFAtRootClass parameters ell Q :=
  Equiv.ofBijective (markedClass selector)
    ⟨markedClass_injective selector, markedClass_surjective selector⟩

/-- The forward equivalence uses the displayed representative and the
displayed literal previous-label set. -/
@[simp]
theorem section5RegularMarkedClassEquiv_apply
    (selector : RepresentativeSection parameters ell Q)
    (cls : Definition511FAtRoot parameters ell Q)
    (previous : {previous : Finset ℕ // previous ∈ (selector.choose cls).1.labels.labelSet.powerset}) :
    section5RegularMarkedClassEquiv selector ⟨cls, previous⟩ =
      definition514MarkedExactFAtRootClass parameters ell Q
        { molecule := selector.choose cls
          previousLabels := previous.1
          previousLabels_subset := Finset.mem_powerset.mp previous.2 } := rfl

/-- Reindex the original outer class sum and finite previous-label sum.
The weight can itself be a full nonconstant permutation average. -/
theorem section5RegularMarkedClass_tsum
    (selector : RepresentativeSection parameters ell Q)
    (term : ∀ cls : Definition511FAtRoot parameters ell Q,
      {previous : Finset ℕ // previous ∈ (selector.choose cls).1.labels.labelSet.powerset} → ℝ) :
    (∑' cls : Definition511FAtRoot parameters ell Q,
      ∑ previous : {previous : Finset ℕ // previous ∈ (selector.choose cls).1.labels.labelSet.powerset},
        term cls previous) =
      ∑' marked : Definition514MarkedExactFAtRootClass parameters ell Q,
        let choice := (section5RegularMarkedClassEquiv selector).symm marked
        term choice.1 choice.2 := by
  letI : Finite (Definition511FAtRoot parameters ell Q) := definition511FAtRoot_finite
  let weight : Choices selector → ℝ := fun choice => term choice.1 choice.2
  have summable : Summable weight := Summable.of_finite
  have reindex := ((section5RegularMarkedClassEquiv selector).symm.tsum_eq weight).symm
  simpa only [weight, tsum_fintype] using summable.tsum_sigma.symm.trans reindex

/-- Restrict exactly the same equivalence to the existing covered marked
carrier consumed by the equation-(5.61) decoder, including layer one. -/
def section5RegularCoveredMarkedClassEquiv
    (selector : RepresentativeSection parameters ell Q) :
    {choice : (Σ cls : Definition511FAtRoot parameters ell Q,
      {previous : Finset ℕ // previous ∈ (selector.choose cls).1.labels.labelSet.powerset}) //
      Definition514MarkedInitialLinksCoveredClass parameters ell Q
        (section5RegularMarkedClassEquiv selector choice)} ≃
      Definition514CoveredMarkedExactFAtRootClass parameters ell Q :=
  Equiv.subtypeEquivOfSubtype
    (p := Definition514MarkedInitialLinksCoveredClass parameters ell Q)
    (section5RegularMarkedClassEquiv selector)

/-- The covered source sum is literally the original covered marked-class
sum; its next consumer is `section5Equation561CoveredDecodedClassSum`. -/
theorem section5RegularCoveredMarkedClass_tsum
    (selector : RepresentativeSection parameters ell Q)
    (weight : Definition514CoveredMarkedExactFAtRootClass parameters ell Q → ℝ) :
    (∑' choice, weight (section5RegularCoveredMarkedClassEquiv selector choice)) =
      ∑' marked : Definition514CoveredMarkedExactFAtRootClass parameters ell Q, weight marked :=
  (section5RegularCoveredMarkedClassEquiv selector).tsum_eq weight

end

end Boltzmann.HardSphere
