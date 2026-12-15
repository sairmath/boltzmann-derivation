module

public import Boltzmann.HardSphere.Definition514MarkedPenroseWeightFactorization

/-!
# Raw-term provenance for marked Penrose component averages

The component algebra behind equation (5.69) consumes a raw function on
unmarked `LabeledMolecule` representatives.  The equation-(5.42) term used
in Definition 5.14 has strictly more data: a literal marked-label set and a
joint cumulant on that dependent carrier.  This module records the exact
pointwise provenance needed to compare those two interfaces.

The provenance condition below identifies the raw function on every member
of the genuine finite non-root relabeling orbit.  It is intentionally
stronger than an equality of two scalar averages, so it cannot be filled by
choosing an unrelated constant function.  The resulting theorem identifies
the Definition-5.11 class average with the actual normalized marked
equation-(5.42) orbit average.

The actual marked term is covariant under marked order-preserving
isomorphisms by equation (5.15).  This does not by itself produce a global
`Remark513PhysicalInvariant` function: forgetting the marking loses the
literal cumulant carrier, while the coarse Remark-5.13 orbit contains every
non-root permutation, including permutations which need not preserve the
within-component order.  Accordingly, global physical invariance remains an
explicit field of the pointwise provenance package.  No unconditional claim
that the normalized orbit average equals one selected representative term,
and no claim of equation (5.61), is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Classical
open scoped BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell d s : ℕ}
variable {Q : Finset ℕ}

/-! ## The actual fine-carrier covariance -/

/-- The unchecked marked equation-(5.42) weight is genuinely natural under
the marked order-preserving isomorphisms allowed by Definition 5.7(2c), once
integrability is known at the source.  The target integrability and the
cumulant pullback are derived, not supplied as equality hypotheses. -/
theorem definition514MarkedEquation542UncheckedPenroseWeight_natural
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedOrderPreservingIso source target)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (sourceIntegrable : Definition514MarkedEquation542Integrable penrose
      source fA (cumulant.value source.previousLabels))
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542UncheckedPenroseWeight penrose target
        epsilon fA (cumulant.value target.previousLabels) z =
      definition514MarkedEquation542UncheckedPenroseWeight penrose source
        epsilon fA (cumulant.value source.previousLabels) z := by
  have hcumulant := cumulant.value_eq_pullback iso
  have targetIntegrable : Definition514MarkedEquation542Integrable penrose
      target fA (cumulant.value target.previousLabels) := by
    rw [hcumulant]
    exact iso.markedEquation542Integrable_natural equation515 fA
      (cumulant.value source.previousLabels) sourceIntegrable
  rw [definition514MarkedEquation542UncheckedPenroseWeight_eq_checked
    penrose target epsilon fA (cumulant.value target.previousLabels)
      targetIntegrable]
  rw [definition514MarkedEquation542UncheckedPenroseWeight_eq_checked
    penrose source epsilon fA (cumulant.value source.previousLabels)
      sourceIntegrable]
  simpa only [hcumulant] using
    iso.markedEquation542PenroseWeight_natural equation515 epsilon fA
      (cumulant.value source.previousLabels) sourceIntegrable z

/-! ## Pointwise provenance on the genuine marked orbit -/

/-- Exact provenance of an unmarked raw term on one genuine marked
Remark-5.13 orbit.

The equality is required for every root-fixing line permutation and retains
the permutation-dependent marked-label set in the equation-(5.42) term.
`physicalInvariant` is separate because an unmarked molecule does not
determine that marked set. -/
structure Definition514MarkedPenroseRawTermProvenance
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q) where
  rawTerm : LabeledMolecule → ℝ
  physicalInvariant : Remark513PhysicalInvariant rawTerm
  orbitIntegrable : Definition514MarkedOrbitIntegrable penrose marked fA
    cumulant
  orbit_value : ∀ permutation : NonrootLinePermutation marked.molecule.1,
    rawTerm
        (marked.molecule.1.relabelByNonrootPermutation permutation) =
      definition514MarkedEquation542PenroseWeight penrose
        (definition514MarkedRelabelByNonrootPermutation marked permutation)
        epsilon fA
        (cumulant.value
          (definition514MarkedRelabelByNonrootPermutation marked
            permutation).previousLabels)
        (orbitIntegrable permutation)
        z

/-- Pointwise provenance turns the unmarked fixed-carrier average into the
literal marked equation-(5.42) orbit average.  Both sides use the same
finite permutation carrier and the same factorial denominator. -/
theorem definition514Remark513Average_eq_markedEquation542OrbitAverage
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q)
    (provenance : Definition514MarkedPenroseRawTermProvenance penrose marked
      epsilon fA cumulant z) :
    remark513FixedCarrierOrbitAverage marked.molecule.1
        provenance.rawTerm =
      definition514MarkedEquation542OrbitAverage penrose marked epsilon fA
        cumulant z := by
  unfold remark513FixedCarrierOrbitAverage
  unfold remark513FixedCarrierOrbitSum
  unfold definition514MarkedEquation542OrbitAverage
  unfold definition514MarkedEquation542OrbitSum
  congr 1
  apply Finset.sum_congr rfl
  intro permutation _
  calc
    provenance.rawTerm
        (marked.molecule.1.relabelByNonrootPermutation permutation) =
      definition514MarkedEquation542PenroseWeight penrose
        (definition514MarkedRelabelByNonrootPermutation marked permutation)
        epsilon fA
        (cumulant.value
          (definition514MarkedRelabelByNonrootPermutation marked
            permutation).previousLabels)
        (provenance.orbitIntegrable permutation) z :=
      provenance.orbit_value permutation
    _ = definition514MarkedEquation542UncheckedPenroseWeight penrose
        (definition514MarkedRelabelByNonrootPermutation marked permutation)
        epsilon fA
        (cumulant.value
          (definition514MarkedRelabelByNonrootPermutation marked
            permutation).previousLabels) z :=
      congrFun
        (definition514MarkedEquation542UncheckedPenroseWeight_eq_checked
          penrose
          (definition514MarkedRelabelByNonrootPermutation marked permutation)
          epsilon fA
          (cumulant.value
            (definition514MarkedRelabelByNonrootPermutation marked
              permutation).previousLabels)
        (provenance.orbitIntegrable permutation)).symm z

/-- A deliberately strong conditional premise for replacing a normalized
marked orbit by one selected scalar: every genuine root-fixing permutation
term has that value.  This is orbit constancy, not equation-(5.15) order
covariance, and it is not supplied by physical invariance of an unmarked raw
function. -/
def Definition514MarkedPenroseOrbitCollapsesToScalar
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (integrable : Definition514MarkedOrbitIntegrable penrose marked fA
      cumulant)
    (z : Definition514RootLabelConfiguration d Q) (selected : ℝ) : Prop :=
  ∀ permutation : NonrootLinePermutation marked.molecule.1,
    definition514MarkedEquation542PenroseWeight penrose
        (definition514MarkedRelabelByNonrootPermutation marked permutation)
        epsilon fA
        (cumulant.value
          (definition514MarkedRelabelByNonrootPermutation marked
            permutation).previousLabels)
        (integrable permutation) z =
      selected

/-- The exact factorial normalization turns pointwise orbit collapse into
equality of the marked orbit average with the selected scalar. -/
theorem definition514MarkedEquation542OrbitAverage_eq_of_collapsesToScalar
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (integrable : Definition514MarkedOrbitIntegrable penrose marked fA
      cumulant)
    (z : Definition514RootLabelConfiguration d Q) (selected : ℝ)
    (collapses : Definition514MarkedPenroseOrbitCollapsesToScalar penrose
      marked epsilon fA cumulant integrable z selected) :
    definition514MarkedEquation542OrbitAverage penrose marked epsilon fA
        cumulant z =
      selected := by
  unfold definition514MarkedEquation542OrbitAverage
  unfold definition514MarkedEquation542OrbitSum
  have hchecked : ∀ permutation : NonrootLinePermutation marked.molecule.1,
      definition514MarkedEquation542UncheckedPenroseWeight penrose
          (definition514MarkedRelabelByNonrootPermutation marked permutation)
          epsilon fA
          (cumulant.value
            (definition514MarkedRelabelByNonrootPermutation marked
              permutation).previousLabels) z =
        definition514MarkedEquation542PenroseWeight penrose
          (definition514MarkedRelabelByNonrootPermutation marked permutation)
          epsilon fA
          (cumulant.value
            (definition514MarkedRelabelByNonrootPermutation marked
              permutation).previousLabels)
          (integrable permutation) z := by
    intro permutation
    exact congrFun
      (definition514MarkedEquation542UncheckedPenroseWeight_eq_checked
        penrose
        (definition514MarkedRelabelByNonrootPermutation marked permutation)
        epsilon fA
        (cumulant.value
          (definition514MarkedRelabelByNonrootPermutation marked
            permutation).previousLabels)
        (integrable permutation)) z
  rw [show
      (∑ permutation : NonrootLinePermutation marked.molecule.1,
        definition514MarkedEquation542UncheckedPenroseWeight penrose
          (definition514MarkedRelabelByNonrootPermutation marked permutation)
          epsilon fA
          (cumulant.value
            (definition514MarkedRelabelByNonrootPermutation marked
              permutation).previousLabels) z) =
        ∑ _permutation : NonrootLinePermutation marked.molecule.1,
          selected by
    apply Finset.sum_congr rfl
    intro permutation _
    exact (hchecked permutation).trans (collapses permutation)]
  rw [show (∑ _ : NonrootLinePermutation marked.molecule.1, selected) =
      (marked.molecule.1.data.layers.nonrootLineNumber.factorial : ℝ) *
        selected by
    simp [NonrootLinePermutation.card]]
  exact mul_div_cancel_left₀ selected (by
    exact_mod_cast Nat.factorial_ne_zero
      marked.molecule.1.data.layers.nonrootLineNumber)

/-! ## Descent to an actual Definition-5.11 class -/

/-- Forget the marking from a paper-root marked representative while keeping
the exact regular proof on the identical labeled molecule. -/
def definition514PaperRootMarkedExactFToExactF
    (marked : Definition514MarkedExactFAtRoot parameters ell
      (Finset.Icc 1 s)) :
    Definition57ExactF parameters ell s :=
  definition57ExactFAtRootIccEquiv parameters ell s marked.molecule

@[simp]
theorem definition514PaperRootMarkedExactFToExactF_molecule
    (marked : Definition514MarkedExactFAtRoot parameters ell
      (Finset.Icc 1 s)) :
    (definition514PaperRootMarkedExactFToExactF marked).1 =
      marked.molecule.1 :=
  rfl

/-- For a normalized marked representative at the literal paper root set,
pointwise provenance identifies the Definition-5.11 quotient average with
the actual marked orbit average.  This is the class-level conclusion which
does not require an unjustified orbit-collapse assertion. -/
theorem definition514Definition511FRemark513Average_eq_markedOrbitAverage
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell
      (Finset.Icc 1 s))
    (normalized : Definition514QNormalizedLabelSet marked)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d (Finset.Icc 1 s))
    (provenance : Definition514MarkedPenroseRawTermProvenance penrose marked
      epsilon fA cumulant z) :
    definition511FRemark513Average parameters ell s provenance.rawTerm
        provenance.physicalInvariant
        (definition511FClass parameters ell s
          (definition514PaperRootMarkedExactFToExactF marked)) =
      definition514MarkedEquation542OrbitAverage penrose marked epsilon fA
        cumulant z := by
  let exactF := definition514PaperRootMarkedExactFToExactF marked
  have normalizedLabels : Remark513NormalizedLabelSet marked.molecule.1 :=
    (definition514QNormalizedLabelSet_iff_remark513_of_Icc marked).mp
      normalized
  calc
    definition511FRemark513Average parameters ell s provenance.rawTerm
        provenance.physicalInvariant
        (definition511FClass parameters ell s exactF) =
      remark513FixedCarrierOrbitAverage marked.molecule.1
        provenance.rawTerm := by
      simpa only [exactF,
        definition514PaperRootMarkedExactFToExactF_molecule] using
        definition511FRemark513Average_class_eq_of_normalized_iso
          parameters ell s provenance.rawTerm provenance.physicalInvariant
          exactF exactF (LabeledMoleculeIso.refl exactF.1) normalizedLabels
    _ = _ :=
      definition514Remark513Average_eq_markedEquation542OrbitAverage
        penrose marked epsilon fA cumulant z provenance

/-! ## Canonical retained and normalized-single component carriers -/

/-- The retained component in the exact paper-root carrier used by the
Definition-5.11 class of equation (5.69).  Root labels and the previous-label
marking are transported by the same explicit permutation. -/
def definition514CanonicalRetainedPaperRootMarkedComponent
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition514MarkedExactFAtRoot parameters ell
      (Finset.Icc 1 (definition514Equation569RetainedRootCount
        marked.molecule marked.previousLabels)) where
  molecule :=
    (definition57ExactFAtRootIccEquiv parameters ell
      (definition514Equation569RetainedRootCount marked.molecule
        marked.previousLabels)).symm
      (definition514Equation569NormalizedRetainedExactF marked.molecule
        marked.previousLabels)
  previousLabels :=
    definition514Equation569NormalizedPreviousLabels marked.molecule
      marked.previousLabels
  previousLabels_subset :=
    (definition514Equation569NormalizedRetained_rootDescends marked.molecule
      marked.previousLabels marked.previousLabels_subset).1

@[simp]
theorem definition514CanonicalRetainedPaperRootMarkedComponent_molecule
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (definition514CanonicalRetainedPaperRootMarkedComponent marked).molecule.1 =
      (definition514Equation569NormalizedRetainedExactF marked.molecule
        marked.previousLabels).1 :=
  rfl

/-- The discarded component in the syntactic paper-root carrier `[1]`.  It
is the actual normalized single component with the literal empty marking. -/
def definition514CanonicalSinglePaperRootMarkedComponent
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 1) := by
  simpa only [Finset.Icc_self] using
    definition514CanonicalSingleEmptyMarkedComponent marked root

@[simp]
theorem definition514CanonicalSinglePaperRootMarkedComponent_molecule
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    (definition514CanonicalSinglePaperRootMarkedComponent marked root
      ).molecule.1 =
      (definition514NormalizedSingleComponentExactT marked.molecule
        marked.previousLabels root).1 :=
  rfl

/-- Non-root normalization of the retained paper-root marked component does
not change its Definition-5.11 quotient class. -/
theorem definition514CanonicalRetainedNormalizedMarked_class_eq
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    definition511FClass parameters ell
        (definition514Equation569RetainedRootCount marked.molecule
          marked.previousLabels)
        (definition514PaperRootMarkedExactFToExactF
          (definition514QNormalizedMarkedExactFAtRoot
            (definition514CanonicalRetainedPaperRootMarkedComponent marked))) =
      definition514Equation569NormalizedRetainedClass marked.molecule
        marked.previousLabels := by
  rw [definition514Equation569NormalizedRetainedClass]
  apply (definition511FClass_eq_iff parameters ell
    (definition514Equation569RetainedRootCount marked.molecule
      marked.previousLabels)
    (definition514PaperRootMarkedExactFToExactF
      (definition514QNormalizedMarkedExactFAtRoot
        (definition514CanonicalRetainedPaperRootMarkedComponent marked)))
    (definition514Equation569NormalizedRetainedExactF marked.molecule
      marked.previousLabels)).mpr
  exact ⟨(definition514QNormalizationMarkedIso
    (definition514CanonicalRetainedPaperRootMarkedComponent marked)
      ).moleculeIso.symm⟩

/-- Non-root normalization of an actual normalized single component does not
change its one-root Definition-5.11 quotient class. -/
theorem definition514CanonicalSingleNormalizedMarked_class_eq
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    definition511FClass parameters ell 1
        (definition514PaperRootMarkedExactFToExactF
          (definition514QNormalizedMarkedExactFAtRoot
            (definition514CanonicalSinglePaperRootMarkedComponent marked
              root))) =
      definition514CanonicalSingleDefinition511TClass marked root := by
  rw [definition514CanonicalSingleDefinition511TClass]
  apply (definition511FClass_eq_iff parameters ell 1
    (definition514PaperRootMarkedExactFToExactF
      (definition514QNormalizedMarkedExactFAtRoot
        (definition514CanonicalSinglePaperRootMarkedComponent marked root)))
    (definition514NormalizedSingleComponentExactT marked.molecule
      marked.previousLabels root)).mpr
  exact ⟨(definition514QNormalizationMarkedIso
    (definition514CanonicalSinglePaperRootMarkedComponent marked root)
      ).moleculeIso.symm⟩

/-! ## Exact component-average endpoints -/

/-- Pointwise retained-orbit provenance identifies the retained canonical
component class average with the actual normalized marked equation-(5.42)
orbit average.  The conclusion is an orbit average, not the value at one
selected retained representative. -/
theorem definition514CanonicalRetainedComponentClassAverage_eq_actualOrbitAverage
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d
      (Finset.Icc 1 (definition514Equation569RetainedRootCount
        marked.molecule marked.previousLabels)))
    (provenance : Definition514MarkedPenroseRawTermProvenance penrose
      (definition514QNormalizedMarkedExactFAtRoot
        (definition514CanonicalRetainedPaperRootMarkedComponent marked))
      epsilon fA cumulant z) :
    definition514CanonicalMarkedEquation569ComponentClassAverage marked
        provenance.rawTerm provenance.physicalInvariant
        (fun _ _ ↦ 0) (fun _ _ _ _ ↦ rfl) none
        (definition514CanonicalMarkedEquation569ComponentClasses marked none) =
      definition514MarkedEquation542NormalizedOrbitAverage penrose
        (definition514CanonicalRetainedPaperRootMarkedComponent marked)
        epsilon fA cumulant z := by
  rw [definition514CanonicalMarkedEquation569ComponentClassAverage_none]
  rw [definition514CanonicalMarkedEquation569ComponentClasses_none]
  change definition511FRemark513Average parameters ell
      (definition514Equation569RetainedRootCount marked.molecule
        marked.previousLabels)
      provenance.rawTerm provenance.physicalInvariant
      (definition514Equation569NormalizedRetainedClass marked.molecule
        marked.previousLabels) = _
  rw [← definition514CanonicalRetainedNormalizedMarked_class_eq marked]
  exact definition514Definition511FRemark513Average_eq_markedOrbitAverage
    penrose
    (definition514QNormalizedMarkedExactFAtRoot
      (definition514CanonicalRetainedPaperRootMarkedComponent marked))
    (definition514QNormalizedMarkedExactFAtRoot_isNormalized
      (definition514CanonicalRetainedPaperRootMarkedComponent marked))
    epsilon fA cumulant z provenance

/-- Pointwise provenance for one discarded normalized single identifies its
canonical component class average with the actual empty-marked normalized
equation-(5.42) orbit average. -/
theorem definition514CanonicalSingleComponentClassAverage_eq_actualOrbitAverage
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels)
    (z : Definition514RootLabelConfiguration d (Finset.Icc 1 1))
    (provenance : Definition514MarkedPenroseRawTermProvenance penrose
      (definition514QNormalizedMarkedExactFAtRoot
        (definition514CanonicalSinglePaperRootMarkedComponent marked root))
      epsilon fA cumulant z) :
    definition514CanonicalMarkedEquation569ComponentClassAverage marked
        (fun _ ↦ 0) (fun {_ _} _ ↦ rfl)
        (fun candidateRoot ↦ if candidateRoot = root then
          provenance.rawTerm else fun _ ↦ 0)
        (fun candidateRoot ↦ by
          by_cases hroot : candidateRoot = root
          · subst candidateRoot
            simpa using provenance.physicalInvariant
          · simp [hroot])
        (some root)
        (definition514CanonicalMarkedEquation569ComponentClasses marked
          (some root)) =
      definition514MarkedEquation542NormalizedOrbitAverage penrose
        (definition514CanonicalSinglePaperRootMarkedComponent marked root)
        epsilon fA cumulant z := by
  rw [definition514CanonicalMarkedEquation569ComponentClassAverage_some]
  rw [definition514CanonicalMarkedEquation569ComponentClasses_some]
  simp only [ite_eq_left]
  change definition511FRemark513Average parameters ell 1
      provenance.rawTerm provenance.physicalInvariant
      (definition514CanonicalSingleDefinition511TClass marked root) = _
  rw [← definition514CanonicalSingleNormalizedMarked_class_eq marked root]
  exact definition514Definition511FRemark513Average_eq_markedOrbitAverage
    penrose
    (definition514QNormalizedMarkedExactFAtRoot
      (definition514CanonicalSinglePaperRootMarkedComponent marked root))
    (definition514QNormalizedMarkedExactFAtRoot_isNormalized
      (definition514CanonicalSinglePaperRootMarkedComponent marked root))
    epsilon fA cumulant z provenance

/-! ## Honest constructor for the existing factorization bridge -/

/-- Exact equivalence between intrinsic root-line configurations and
configurations on the displayed literal root-label set.  This is the
representation bridge used below; it is induced by the injective physical
labeling and the proved exact root-label-set equation. -/
noncomputable def definition514MarkedRootConfigurationLabelEquiv
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    MoleculeRootConfiguration d marked.molecule.1.data ≃
      Definition514RootLabelConfiguration d Q where
  toFun rootConfiguration label :=
    rootConfiguration
      ((LineLabeling.rootLineEquivRootLabelSet marked.molecule.1).symm
        ⟨label.1, by
          rw [definition57ExactFAtRoot_rootLabelSet_eq marked.molecule]
          exact label.2⟩)
  invFun labelConfiguration root :=
    labelConfiguration
      ⟨(LineLabeling.rootLineEquivRootLabelSet marked.molecule.1 root).1, by
        have hmem :=
          (LineLabeling.rootLineEquivRootLabelSet marked.molecule.1 root).2
        simpa only [definition57ExactFAtRoot_rootLabelSet_eq marked.molecule]
          using hmem⟩
  left_inv rootConfiguration := by
    funext root
    apply congrArg rootConfiguration
    apply (LineLabeling.rootLineEquivRootLabelSet marked.molecule.1).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
  right_inv labelConfiguration := by
    funext label
    apply congrArg labelConfiguration
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]

/-- The explicit root-label chart is inverse to the equation-(5.42) pullback
from literal root labels. -/
@[simp]
theorem definition514RootConfigurationOfLabels_markedRootConfigurationLabelEquiv
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (rootConfiguration : MoleculeRootConfiguration d marked.molecule.1.data) :
    definition514RootConfigurationOfLabels d marked
        (definition514MarkedRootConfigurationLabelEquiv marked
          rootConfiguration) =
      rootConfiguration := by
  change
    (definition514MarkedRootConfigurationLabelEquiv marked).symm
        (definition514MarkedRootConfigurationLabelEquiv marked
          rootConfiguration) =
      rootConfiguration
  exact (definition514MarkedRootConfigurationLabelEquiv marked).symm_apply_apply
    rootConfiguration

/-- The selected retained root configuration expressed on the exact
root-normalized label carrier used by its Remark-5.13 orbit. -/
noncomputable def definition514CanonicalRetainedNormalizedRootLabels
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (roots : Definition514CanonicalMarkedComponentRootConfiguration d marked) :
    Definition514RootLabelConfiguration d
      (Finset.Icc 1 (definition514Equation569RetainedRootCount
        marked.molecule marked.previousLabels)) :=
  definition514MarkedRootConfigurationLabelEquiv
    (definition514QNormalizedMarkedExactFAtRoot
      (definition514CanonicalRetainedPaperRootMarkedComponent marked))
    roots.1

/-- One selected discarded root configuration expressed on the exact
root-normalized singleton label carrier used by its Remark-5.13 orbit. -/
noncomputable def definition514CanonicalSingleNormalizedRootLabels
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (roots : Definition514CanonicalMarkedComponentRootConfiguration d marked)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    Definition514RootLabelConfiguration d (Finset.Icc 1 1) :=
  definition514MarkedRootConfigurationLabelEquiv
    (definition514QNormalizedMarkedExactFAtRoot
      (definition514CanonicalSinglePaperRootMarkedComponent marked root))
    (roots.2 root)

/-- Pointwise raw-term provenance for every canonical component, together
with the remaining exact selected-term identifications.

The selected root coordinates are first transported through the explicit
root-line-to-label equivalences above.  The final two fields are strong local
adapter premises: every arbitrary non-root orbit term must equal the selected
summand, although such a permutation need not preserve the within-component
order.  They are strictly more informative than the old bare class-average
equalities and cannot be discharged merely by choosing unrelated constant
raw functions.  They are not a paper hypothesis or a route to equation
(5.61), whose genuine proof must reindex the generally nonconstant orbit. -/
structure Definition514CanonicalMarkedPenroseRawTermBridgeData
    (d : ℕ) (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (retainedIntegrable : Definition514MarkedEquation542Integrable penrose
      (definition514CanonicalRetainedMarkedExactFAtRoot marked) fA
      (cumulant.coherent.value marked.previousLabels))
    (singleIntegrable : ∀ root :
      Definition514SingleRoot marked.molecule marked.previousLabels,
      Definition514MarkedEquation542Integrable penrose
        (definition514CanonicalSingleEmptyMarkedComponent marked root) fA
        (cumulant.coherent.value ∅))
    (roots : Definition514CanonicalMarkedComponentRootConfiguration d marked) where
  retained : Definition514MarkedPenroseRawTermProvenance penrose
    (definition514QNormalizedMarkedExactFAtRoot
      (definition514CanonicalRetainedPaperRootMarkedComponent marked))
    epsilon fA cumulant.coherent
      (definition514CanonicalRetainedNormalizedRootLabels marked roots)
  single : ∀ root :
    Definition514SingleRoot marked.molecule marked.previousLabels,
    Definition514MarkedPenroseRawTermProvenance penrose
      (definition514QNormalizedMarkedExactFAtRoot
        (definition514CanonicalSinglePaperRootMarkedComponent marked root))
      epsilon fA cumulant.coherent
        (definition514CanonicalSingleNormalizedRootLabels marked roots root)
  retained_orbitTerm_eq_selectedSummand :
    Definition514MarkedPenroseOrbitCollapsesToScalar penrose
      (definition514QNormalizedMarkedExactFAtRoot
        (definition514CanonicalRetainedPaperRootMarkedComponent marked))
      epsilon fA cumulant.coherent retained.orbitIntegrable
      (definition514CanonicalRetainedNormalizedRootLabels marked roots)
      (definition514CanonicalMarkedRetainedPenroseSummand d penrose marked
        epsilon fA cumulant retainedIntegrable roots.1)
  single_orbitTerm_eq_selectedSummand : ∀ root :
    Definition514SingleRoot marked.molecule marked.previousLabels,
    Definition514MarkedPenroseOrbitCollapsesToScalar penrose
      (definition514QNormalizedMarkedExactFAtRoot
        (definition514CanonicalSinglePaperRootMarkedComponent marked root))
      epsilon fA cumulant.coherent (single root).orbitIntegrable
      (definition514CanonicalSingleNormalizedRootLabels marked roots root)
      (definition514CanonicalMarkedSinglePenroseSummand d penrose marked
        epsilon fA cumulant root (singleIntegrable root) (roots.2 root))

/-- The retained raw term selected by the pointwise provenance data. -/
def Definition514CanonicalMarkedPenroseRawTermBridgeData.retainedRawTerm
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    {marked : Definition514MarkedExactFAtRoot parameters ell Q}
    {epsilon : ℝ} {fA : Boltzmann.PhasePoint d → ℝ}
    {cumulant : Definition514NormalizedRelabelingCoherentCumulant d}
    {retainedIntegrable : Definition514MarkedEquation542Integrable penrose
      (definition514CanonicalRetainedMarkedExactFAtRoot marked) fA
      (cumulant.coherent.value marked.previousLabels)}
    {singleIntegrable : ∀ root :
      Definition514SingleRoot marked.molecule marked.previousLabels,
      Definition514MarkedEquation542Integrable penrose
        (definition514CanonicalSingleEmptyMarkedComponent marked root) fA
        (cumulant.coherent.value ∅)}
    {roots : Definition514CanonicalMarkedComponentRootConfiguration d marked}
    (data : Definition514CanonicalMarkedPenroseRawTermBridgeData d penrose
      marked epsilon fA cumulant retainedIntegrable singleIntegrable roots) :
    LabeledMolecule → ℝ :=
  data.retained.rawTerm

/-- The discarded raw-term family selected componentwise by the pointwise
provenance data. -/
def Definition514CanonicalMarkedPenroseRawTermBridgeData.singleRawTerm
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    {marked : Definition514MarkedExactFAtRoot parameters ell Q}
    {epsilon : ℝ} {fA : Boltzmann.PhasePoint d → ℝ}
    {cumulant : Definition514NormalizedRelabelingCoherentCumulant d}
    {retainedIntegrable : Definition514MarkedEquation542Integrable penrose
      (definition514CanonicalRetainedMarkedExactFAtRoot marked) fA
      (cumulant.coherent.value marked.previousLabels)}
    {singleIntegrable : ∀ root :
      Definition514SingleRoot marked.molecule marked.previousLabels,
      Definition514MarkedEquation542Integrable penrose
        (definition514CanonicalSingleEmptyMarkedComponent marked root) fA
        (cumulant.coherent.value ∅)}
    {roots : Definition514CanonicalMarkedComponentRootConfiguration d marked}
    (data : Definition514CanonicalMarkedPenroseRawTermBridgeData d penrose
      marked epsilon fA cumulant retainedIntegrable singleIntegrable roots)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    LabeledMolecule → ℝ :=
  (data.single root).rawTerm

/-- Pointwise provenance plus two explicitly strong pointwise orbit-collapse
premises construct the older class-average bridge as a diagnostic local
adapter.  This construction does not promote orbit collapse to a paper
assumption and is not the route to equation (5.61). -/
def Definition514CanonicalMarkedPenroseRawTermBridgeData.toClassAverageBridge
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    {marked : Definition514MarkedExactFAtRoot parameters ell Q}
    {epsilon : ℝ} {fA : Boltzmann.PhasePoint d → ℝ}
    {cumulant : Definition514NormalizedRelabelingCoherentCumulant d}
    {retainedIntegrable : Definition514MarkedEquation542Integrable penrose
      (definition514CanonicalRetainedMarkedExactFAtRoot marked) fA
      (cumulant.coherent.value marked.previousLabels)}
    {singleIntegrable : ∀ root :
      Definition514SingleRoot marked.molecule marked.previousLabels,
      Definition514MarkedEquation542Integrable penrose
        (definition514CanonicalSingleEmptyMarkedComponent marked root) fA
        (cumulant.coherent.value ∅)}
    {roots : Definition514CanonicalMarkedComponentRootConfiguration d marked}
    (data : Definition514CanonicalMarkedPenroseRawTermBridgeData d penrose
      marked epsilon fA cumulant retainedIntegrable singleIntegrable roots) :
    Definition514CanonicalMarkedPenroseClassAverageBridge d penrose marked
      epsilon fA cumulant retainedIntegrable singleIntegrable roots where
  retainedRawTerm := data.retainedRawTerm
  retainedInvariant := data.retained.physicalInvariant
  singleRawTerm := data.singleRawTerm
  singleInvariant := fun root ↦ (data.single root).physicalInvariant
  retained_average_eq := by
    rw [definition514CanonicalMarkedEquation569ComponentClassAverage_none]
    rw [definition514CanonicalMarkedEquation569ComponentClasses_none]
    change definition511FRemark513Average parameters ell
        (definition514Equation569RetainedRootCount marked.molecule
          marked.previousLabels)
        data.retained.rawTerm data.retained.physicalInvariant
        (definition514Equation569NormalizedRetainedClass marked.molecule
          marked.previousLabels) = _
    rw [← definition514CanonicalRetainedNormalizedMarked_class_eq marked]
    calc
      definition511FRemark513Average parameters ell
          (definition514Equation569RetainedRootCount marked.molecule
            marked.previousLabels)
          data.retained.rawTerm data.retained.physicalInvariant
          (definition511FClass parameters ell
            (definition514Equation569RetainedRootCount marked.molecule
              marked.previousLabels)
            (definition514PaperRootMarkedExactFToExactF
              (definition514QNormalizedMarkedExactFAtRoot
                (definition514CanonicalRetainedPaperRootMarkedComponent
                  marked)))) =
        definition514MarkedEquation542NormalizedOrbitAverage penrose
          (definition514CanonicalRetainedPaperRootMarkedComponent marked)
          epsilon fA cumulant.coherent
            (definition514CanonicalRetainedNormalizedRootLabels marked roots) :=
        definition514Definition511FRemark513Average_eq_markedOrbitAverage
          penrose
          (definition514QNormalizedMarkedExactFAtRoot
            (definition514CanonicalRetainedPaperRootMarkedComponent marked))
          (definition514QNormalizedMarkedExactFAtRoot_isNormalized
            (definition514CanonicalRetainedPaperRootMarkedComponent marked))
          epsilon fA cumulant.coherent
          (definition514CanonicalRetainedNormalizedRootLabels marked roots)
          data.retained
      _ = _ :=
        definition514MarkedEquation542OrbitAverage_eq_of_collapsesToScalar
          penrose
          (definition514QNormalizedMarkedExactFAtRoot
            (definition514CanonicalRetainedPaperRootMarkedComponent marked))
          epsilon fA cumulant.coherent data.retained.orbitIntegrable
          (definition514CanonicalRetainedNormalizedRootLabels marked roots)
          (definition514CanonicalMarkedRetainedPenroseSummand d penrose marked
            epsilon fA cumulant retainedIntegrable roots.1)
          data.retained_orbitTerm_eq_selectedSummand
  single_average_eq := by
    intro root
    rw [definition514CanonicalMarkedEquation569ComponentClassAverage_some]
    rw [definition514CanonicalMarkedEquation569ComponentClasses_some]
    change definition511FRemark513Average parameters ell 1
        (data.single root).rawTerm
        (data.single root).physicalInvariant
        (definition514CanonicalSingleDefinition511TClass marked root) = _
    rw [← definition514CanonicalSingleNormalizedMarked_class_eq marked root]
    calc
      definition511FRemark513Average parameters ell 1
          (data.single root).rawTerm
          (data.single root).physicalInvariant
          (definition511FClass parameters ell 1
            (definition514PaperRootMarkedExactFToExactF
              (definition514QNormalizedMarkedExactFAtRoot
                (definition514CanonicalSinglePaperRootMarkedComponent marked
                  root)))) =
        definition514MarkedEquation542NormalizedOrbitAverage penrose
          (definition514CanonicalSinglePaperRootMarkedComponent marked root)
          epsilon fA cumulant.coherent
            (definition514CanonicalSingleNormalizedRootLabels marked roots root) :=
        definition514Definition511FRemark513Average_eq_markedOrbitAverage
          penrose
          (definition514QNormalizedMarkedExactFAtRoot
            (definition514CanonicalSinglePaperRootMarkedComponent marked root))
          (definition514QNormalizedMarkedExactFAtRoot_isNormalized
            (definition514CanonicalSinglePaperRootMarkedComponent marked root))
          epsilon fA cumulant.coherent
          (definition514CanonicalSingleNormalizedRootLabels marked roots root)
          (data.single root)
      _ = _ :=
        definition514MarkedEquation542OrbitAverage_eq_of_collapsesToScalar
          penrose
          (definition514QNormalizedMarkedExactFAtRoot
            (definition514CanonicalSinglePaperRootMarkedComponent marked root))
          epsilon fA cumulant.coherent (data.single root).orbitIntegrable
          (definition514CanonicalSingleNormalizedRootLabels marked roots root)
          (definition514CanonicalMarkedSinglePenroseSummand d penrose marked
            epsilon fA cumulant root (singleIntegrable root) (roots.2 root))
          (data.single_orbitTerm_eq_selectedSummand root)

end

end Boltzmann.HardSphere
