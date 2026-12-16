module

public import Boltzmann.HardSphere.Definition514Equation559FromDefinition57
public import Boltzmann.HardSphere.Definition514MarkedPenroseWeightFactorization

/-!
# The equation-(5.59) certificate from Definition 5.7(2b)

Locked source: Definition 5.7(2b) and Remark 5.8, printed page 41; Part 2 of
the proof of Proposition 5.16, printed page 52, equations (5.58)-(5.60).

`Definition514CanonicalMarkedEquation559Certificate` is the pointwise product
law that the proved equation-(5.60) integral factorization consumes.  It was
an explicit hypothesis with no stated provenance.

This file derives it from the disconnected-union law of Definition 5.7(2b),
in the form `Definition514AmbientPenroseIsComponentComposition`: the ambient
Penrose operator is the ordered composition of the lifted component operators,
singles first and the retained component last.  Nothing else is assumed.  The
two remaining ingredients are already theorems: the bracketed input of (5.42)
factors over the canonical components, and each component reads the canonical
ambient assembly as its own assembly.

The bridge in between is that the ambient input is literally the lifted
component multiplier product of the component inputs.  The canonical assembly
is surjective onto configurations, so the pointwise factorization upgrades to
an equality of functions, which is what an operator may be applied to.

What this achieves is a reduction, not a discharge.  The pointwise
certificate is replaced by the single component-composition hypothesis, so
`definition514CanonicalMarkedEquation560_fixedRoot_integral_factorization`
rests on that hypothesis plus componentwise integrability instead of on an
unexplained assumption.  The hypothesis itself is not established for any
actual Lean Penrose family.  Remark 5.8 permits downstream proofs to use the
listed properties, but the paper discharges them through the construction
(5.29); transporting the paper's literal disconnected decomposition to the
canonical marked decomposition, and establishing the property for a
constructed operator family, are separate obligations.

Not claimed: no Penrose family is constructed, (5.12), (5.13) and (5.15) are
not proved, and neither (5.61) nor Proposition 5.16 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical MeasureTheory
open scoped BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-- The canonical ambient assembly is surjective, so a pointwise identity at
assembled configurations is an identity of functions. -/
theorem definition514CanonicalMarkedAssembleAmbient_surjective
    (d : ℕ) (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (z : Boltzmann.Configuration d marked.molecule.1.data.incidence.lineCount) :
    ∃ (roots : Definition514CanonicalMarkedComponentRootConfiguration d marked)
      (nonroots : Definition514CanonicalMarkedComponentNonrootConfiguration d marked),
      definition514CanonicalMarkedAssembleAmbient d marked roots nonroots = z := by
  refine ⟨(definition514RootConfigurationMeasurableEquiv marked.molecule
      marked.previousLabels d).symm
      (splitMoleculeConfiguration
        (MoleculeDataIso.canonicalNormalizedLineLabeling marked.molecule.1.data) z).1,
    (definition514NormalizedComponentNonrootConfigurationMeasurableEquiv marked.molecule
      marked.previousLabels d).symm
      (splitMoleculeConfiguration
        (MoleculeDataIso.canonicalNormalizedLineLabeling marked.molecule.1.data) z).2, ?_⟩
  unfold definition514CanonicalMarkedAssembleAmbient
  rw [MeasurableEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply]
  exact assemble_split_moleculeConfiguration _ z

/-- The component coordinate reader of the lifted-operator development agrees
with the canonical component assembly on the canonical ambient assembly. -/
theorem definition514ComponentConfigurationAt_canonicalMarkedAssembleAmbient
    (d : ℕ) (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (roots : Definition514CanonicalMarkedComponentRootConfiguration d marked)
    (nonroots : Definition514CanonicalMarkedComponentNonrootConfiguration d marked)
    (part : Option (Definition514SingleRoot marked.molecule marked.previousLabels)) :
    definition514ComponentConfigurationAt marked.molecule marked.previousLabels d
        (MoleculeDataIso.canonicalNormalizedLineLabeling marked.molecule.1.data) part
        (definition514CanonicalMarkedComponentLabels marked part)
        (definition514CanonicalMarkedAssembleAmbient d marked roots nonroots) =
      definition514CanonicalMarkedAssembleComponent d marked roots nonroots part := by
  rw [← definition514CanonicalMarkedAssembleAmbient_readComponent d marked roots nonroots part]
  rfl

/-- **The ambient input of (5.42) is the lifted component multiplier product.**
This is the function-level form of the already proved pointwise factorization,
obtained from surjectivity of the canonical assembly. -/
theorem definition514MarkedEquation542Input_eq_liftedComponentMultiplierProduct
    (d : ℕ) (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d) :
    definition514MarkedEquation542Input d marked fA
        (cumulant.coherent.value marked.previousLabels) =
      definition514LiftedComponentMultiplierProduct marked.molecule marked.previousLabels d
        (MoleculeDataIso.canonicalNormalizedLineLabeling marked.molecule.1.data)
        (definition514CanonicalMarkedComponentLabels marked)
        (definition514CanonicalMarkedComponentEquation542Input d marked fA cumulant)
        (definition514PaperComponentOrder marked.molecule marked.previousLabels) := by
  funext z
  obtain ⟨roots, nonroots, rfl⟩ :=
    definition514CanonicalMarkedAssembleAmbient_surjective d marked z
  rw [definition514LiftedComponentMultiplierProduct_paperComponentOrder]
  simp_rw [definition514ComponentConfigurationAt_canonicalMarkedAssembleAmbient
    d marked roots nonroots]
  rw [definition514CanonicalMarkedEquation542Input_factorization]
  exact mul_comm _ _

/-- The component Penrose operators of the canonical decomposition, typed on
the actual component carriers. -/
def definition514CanonicalMarkedComponentPenroseOperator
    (d : ℕ) (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    ∀ part : Option (Definition514SingleRoot marked.molecule marked.previousLabels),
      Definition57LinearOperator (Boltzmann.Configuration d
        (definition514ComponentPart marked.molecule marked.previousLabels
          part).data.incidence.lineCount)
  | none => penrose (definition514MarkedOneLayerMolecule
      (definition514CanonicalRetainedMarkedExactFAtRoot marked))
  | some root => penrose (definition514MarkedOneLayerMolecule
      (definition514CanonicalSingleEmptyMarkedComponent marked root))

/-- **Equation (5.14) at the canonical marked decomposition.**  Definition
5.7(2b) for the ambient marked molecule and its canonical components. -/
abbrev Definition514CanonicalMarkedPenroseIsComponentComposition
    (d : ℕ) (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) : Prop :=
  Definition514AmbientPenroseIsComponentComposition marked.molecule
    marked.previousLabels
    (MoleculeDataIso.canonicalNormalizedLineLabeling marked.molecule.1.data) d
    (definition514CanonicalMarkedComponentLabels marked)
    (definition514CanonicalMarkedComponentPenroseOperator d penrose marked)
    (penrose (definition514MarkedOneLayerMolecule marked))

/-- **The equation-(5.59) certificate follows from Definition 5.7(2b).**
The pointwise product law consumed by the proved equation-(5.60) integral
factorization is a consequence of the disconnected-union property alone. -/
theorem definition514CanonicalMarkedEquation559Certificate_of_penroseIsComponentComposition
    (d : ℕ) (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (h514 : Definition514CanonicalMarkedPenroseIsComponentComposition d penrose marked) :
    Definition514CanonicalMarkedEquation559Certificate d penrose marked fA cumulant where
  pointwise roots nonroots := by
    have key := definition514Equation559_retained_mul_singles marked.molecule
      marked.previousLabels
      (MoleculeDataIso.canonicalNormalizedLineLabeling marked.molecule.1.data) d
      (definition514CanonicalMarkedComponentLabels marked)
      (definition514CanonicalMarkedComponentPenroseOperator d penrose marked)
      (penrose (definition514MarkedOneLayerMolecule marked)) h514
      (definition514CanonicalMarkedComponentEquation542Input d marked fA cumulant)
      (definition514CanonicalMarkedAssembleAmbient d marked roots nonroots)
    rw [← definition514MarkedEquation542Input_eq_liftedComponentMultiplierProduct
      d marked fA cumulant] at key
    simp_rw [definition514ComponentConfigurationAt_canonicalMarkedAssembleAmbient
      d marked roots nonroots] at key
    exact key

/-- **Equation (5.60) from Definition 5.7(2b).**  With componentwise
integrability, the ambient nonroot integral factors over the genuine component
product carrier, and the ambient integrand is integrable.  The only Penrose
input is the disconnected-union property. -/
theorem definition514CanonicalMarkedEquation560_of_penroseIsComponentComposition
    (d : ℕ) (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (h514 : Definition514CanonicalMarkedPenroseIsComponentComposition d penrose marked)
    (roots : Definition514CanonicalMarkedComponentRootConfiguration d marked)
    (hretained : Integrable
      (definition514CanonicalMarkedRetainedPenroseIntegrand d penrose marked
        fA cumulant roots.1))
    (hsingle : ∀ root :
      Definition514SingleRoot marked.molecule marked.previousLabels,
      Integrable
        (definition514CanonicalMarkedSinglePenroseIntegrand d penrose marked
          fA cumulant root (roots.2 root))) :
    Integrable
        (definition514CanonicalMarkedAmbientPenroseIntegrand d penrose marked
          fA cumulant roots) ∧
      (∫ nonroot,
        definition514CanonicalMarkedAmbientPenroseIntegrand d penrose marked
          fA cumulant roots nonroot) =
        (∫ nonroot,
          definition514CanonicalMarkedRetainedPenroseIntegrand d penrose
            marked fA cumulant roots.1 nonroot) *
      ∏ root :
              Definition514SingleRoot marked.molecule marked.previousLabels,
            ∫ nonroot,
              definition514CanonicalMarkedSinglePenroseIntegrand d penrose
                marked fA cumulant root (roots.2 root) nonroot :=
  definition514CanonicalMarkedEquation560_fixedRoot_integral_factorization d penrose
    marked fA cumulant
    (definition514CanonicalMarkedEquation559Certificate_of_penroseIsComponentComposition
      d penrose marked fA cumulant h514)
    roots hretained hsingle

end

end Boltzmann.HardSphere
