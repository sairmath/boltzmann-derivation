module

public import Boltzmann.HardSphere.Remark513Definition511SubtypeAverage
public import Boltzmann.HardSphere.Remark513Equation532Definition511

/-!
# Physical-coordinate equation (5.32) on Definition-5.11 classes

This file gives a conditional Definition-5.11 descent of the literal
normalized physical-coordinate equation-(5.32) term.  On a representative
whose complete physical label set is `[1, |M|_p]`, the line carrying physical
label `j` is placed in finite coordinate `j - 1`.  The root argument is the
paper configuration on `[1, s]`.  On a non-normalized representative the raw
term is defined to be zero.

A physical labeled-molecule isomorphism preserves the complete label set and
the particle-line number, so normalization is invariant in both directions.
On the normalized branch, covariance requires an explicit hypothesis saying
that the two physical charts are compatible with the supplied molecule-data
isomorphism.  Carrier-exact equation (5.15) and density covariance then
transport the signed integral.  Proof irrelevance identifies the transported
integrability certificate with the certificate selected by the target-side
integrability family.

Regular and error integrability families are required only on normalized
exact representatives.  The chart-compatibility families, integrability
families, carrier-exact equation (5.15), and density covariance all remain
explicit inputs.  This file does not construct any of those inputs, prove
summability, or assert equation (5.34).
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

/-! ## Invariance of the normalized physical label set -/

/-- The literal normalization `p(M) = [1, |M|_p]` is invariant in both
directions under every physical-label-preserving molecule isomorphism. -/
theorem remark513NormalizedLabelSet_physicalIso_iff
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) :
    Remark513NormalizedLabelSet target ↔
      Remark513NormalizedLabelSet source := by
  unfold Remark513NormalizedLabelSet
  rw [iso.labelSet_eq, iso.dataIso.particleLineNumber_eq]

/-- Signed integrability in the literal physical chart for every normalized
exact regular representative.  No certificate is requested for a
non-normalized representative. -/
def Definition57ExactFEquation532PhysicalSignedIntegrableFamily
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d) : Prop :=
  ∀ (M : Definition57ExactF parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1),
    Definition57Equation532SignedIntegrable penrose
      (definition57ExactFToOneLayerMolecule parameters ell s M)
      tau density
      (remark513PhysicalNormalizedLineLabeling M.1 normalized)

/-- Signed integrability in the literal physical chart for every normalized
exact error representative. -/
def Definition57ExactFErrorEquation532PhysicalSignedIntegrableFamily
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d) : Prop :=
  ∀ (M : Definition57ExactFError parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1),
    Definition57Equation532SignedIntegrable penrose
      (definition57ExactFErrorToOneLayerMolecule parameters ell s M)
      tau density
      (remark513PhysicalNormalizedLineLabeling M.1 normalized)

/-! ## Normalized-branch raw equation-(5.32) terms -/

/-- The regular physical-coordinate equation-(5.32) raw term.  It is the
literal paper-coordinate term on a normalized representative and zero on a
non-normalized representative. -/
noncomputable def definition57ExactFEquation532PhysicalSignedRawTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density) :
    Definition57ExactF parameters ell s → PaperConfiguration d s → ℝ := by
  classical
  exact fun M z ↦
    if normalized : Remark513NormalizedLabelSet M.1 then
      definition57Equation532PaperSignedTerm penrose
        (definition57ExactFToOneLayerMolecule parameters ell s M) s
        normalized
        (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
          parameters ell s M)
        epsilon tau density (integrableFamily M normalized) z
    else 0

/-- The error-family physical-coordinate raw term, with the same normalized
branch and zero extension. -/
noncomputable def definition57ExactFErrorEquation532PhysicalSignedRawTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFErrorEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density) :
    Definition57ExactFError parameters ell s →
      PaperConfiguration d s → ℝ := by
  classical
  exact fun M z ↦
    if normalized : Remark513NormalizedLabelSet M.1 then
      definition57Equation532PaperSignedTerm penrose
        (definition57ExactFErrorToOneLayerMolecule parameters ell s M) s
        normalized
        (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
          parameters ell s M)
        epsilon tau density (integrableFamily M normalized) z
    else 0

/-- On a normalized regular representative, the dependent raw term unfolds
to the literal physical-coordinate paper term. -/
theorem definition57ExactFEquation532PhysicalSignedRawTerm_eq_of_normalized
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density)
    (M : Definition57ExactF parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1)
    (z : PaperConfiguration d s) :
    definition57ExactFEquation532PhysicalSignedRawTerm parameters s penrose
        epsilon tau density integrableFamily M z =
      definition57Equation532PaperSignedTerm penrose
        (definition57ExactFToOneLayerMolecule parameters ell s M) s
        normalized
        (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
          parameters ell s M)
        epsilon tau density (integrableFamily M normalized) z := by
  classical
  unfold definition57ExactFEquation532PhysicalSignedRawTerm
  rw [dite_eq_left normalized]

/-- On a non-normalized regular representative, the dependent raw term is
zero. -/
theorem definition57ExactFEquation532PhysicalSignedRawTerm_eq_zero
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density)
    (M : Definition57ExactF parameters ell s)
    (notNormalized : ¬ Remark513NormalizedLabelSet M.1)
    (z : PaperConfiguration d s) :
    definition57ExactFEquation532PhysicalSignedRawTerm parameters s penrose
        epsilon tau density integrableFamily M z = 0 := by
  classical
  unfold definition57ExactFEquation532PhysicalSignedRawTerm
  rw [dite_eq_right notNormalized]

/-- On a normalized error representative, the dependent raw term unfolds to
the literal physical-coordinate paper term. -/
theorem
    definition57ExactFErrorEquation532PhysicalSignedRawTerm_eq_of_normalized
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFErrorEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density)
    (M : Definition57ExactFError parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1)
    (z : PaperConfiguration d s) :
    definition57ExactFErrorEquation532PhysicalSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily M z =
      definition57Equation532PaperSignedTerm penrose
        (definition57ExactFErrorToOneLayerMolecule parameters ell s M) s
        normalized
        (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
          parameters ell s M)
        epsilon tau density (integrableFamily M normalized) z := by
  classical
  unfold definition57ExactFErrorEquation532PhysicalSignedRawTerm
  rw [dite_eq_left normalized]

/-- On a non-normalized error representative, the dependent raw term is
zero. -/
theorem definition57ExactFErrorEquation532PhysicalSignedRawTerm_eq_zero
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFErrorEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density)
    (M : Definition57ExactFError parameters ell s)
    (notNormalized : ¬ Remark513NormalizedLabelSet M.1)
    (z : PaperConfiguration d s) :
    definition57ExactFErrorEquation532PhysicalSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily M z = 0 := by
  classical
  unfold definition57ExactFErrorEquation532PhysicalSignedRawTerm
  rw [dite_eq_right notNormalized]

end

end Boltzmann.HardSphere
