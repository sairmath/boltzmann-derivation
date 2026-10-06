module

public import Boltzmann.HardSphere.Remark513Equation532Integral
public import Boltzmann.Molecule.CumulantFormula

/-!
# Paper coordinates for equation (5.32)

This file identifies the literal positive particle labels used in the paper
with the finite coordinate carriers of the equation-(5.32) integral.  A
normalized physical labeling gives an equivalence from the molecule's exact
line carrier to `[1, |M|_p]`; composing it with the standard one-based to
zero-based equivalence gives a `NormalizedLineLabeling` whose coordinate for
physical label `j` is `j - 1`.

When the root-label set is `[1, s]`, the same construction identifies the
exact root-line carrier with `PaperParticleLabel s`.  Hence a
`PaperConfiguration d s` supplies exactly the root argument of the signed
equation-(5.32) term.  Integrability remains an explicit premise throughout.

The final comparison specializes these coordinates to the canonical
Remark-5.13 normalization and uses carrier-exact equation (5.15).  No change
of arbitrary coordinate chart, construction of a Penrose family, summability,
or equation (5.34) is asserted.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## The complete normalized physical coordinate chart -/

/-- A normalized physical labeling identifies the exact particle-line
carrier with the paper's literal interval `[1, |M|_p]`. -/
noncomputable def remark513NormalizedLineEquivPaperParticleLabel
    (M : LabeledMolecule) (normalized : Remark513NormalizedLabelSet M) :
    M.data.incidence.Line ≃
      PaperParticleLabel M.data.incidence.particleLineNumber :=
  Equiv.ofBijective
    (fun line ↦ ⟨M.labels line, by
      change M.labels line ∈
        Finset.Icc 1 M.data.incidence.particleLineNumber
      rw [← normalized]
      exact (M.labels.mem_labelSet (M.labels line)).2 ⟨line, rfl⟩⟩)
    ⟨by
      intro first second same
      exact M.labels.injective (congrArg Subtype.val same),
    by
      intro label
      have labelMem : label.1 ∈ M.labels.labelSet := by
        rw [normalized]
        exact label.2
      obtain ⟨line, same⟩ :=
        (M.labels.mem_labelSet label.1).1 labelMem
      refine ⟨line, ?_⟩
      exact Subtype.ext same⟩

@[simp]
theorem remark513NormalizedLineEquivPaperParticleLabel_apply_val
    (M : LabeledMolecule) (normalized : Remark513NormalizedLabelSet M)
    (line : M.data.incidence.Line) :
    (remark513NormalizedLineEquivPaperParticleLabel M normalized line).1 =
      M.labels line :=
  rfl

/-- The canonical finite chart determined by normalized physical labels.
The last equivalence is the exact cast
`|M|_p = M.data.incidence.lineCount`. -/
noncomputable def remark513PhysicalNormalizedLineLabeling
    (M : LabeledMolecule) (normalized : Remark513NormalizedLabelSet M) :
    NormalizedLineLabeling M.data.incidence :=
  (remark513NormalizedLineEquivPaperParticleLabel M normalized).trans
    ((paperParticleLabelEquivFin
      M.data.incidence.particleLineNumber).trans
      (finCongr M.data.incidence.particleLineNumber_eq_lineCount))

/-- Physical label `j` occupies zero-based coordinate `j - 1` in the
canonical normalized chart. -/
@[simp]
theorem remark513PhysicalNormalizedLineLabeling_apply_val
    (M : LabeledMolecule) (normalized : Remark513NormalizedLabelSet M)
    (line : M.data.incidence.Line) :
    (remark513PhysicalNormalizedLineLabeling M normalized line).1 =
      M.labels line - 1 := by
  rfl

/-! ## The root paper-coordinate chart -/

/-- If the physical root-label set is `[1, s]`, root particle lines are
equivalent to the paper's literal positive label carrier `[1, s]`. -/
noncomputable def remark513RootLineEquivPaperParticleLabel
    (M : LabeledMolecule) (s : ℕ)
    (rootLabels :
      M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s) :
    RootLine M.data.layers ≃ PaperParticleLabel s :=
  Equiv.ofBijective
    (fun line ↦ ⟨M.labels line.1, by
      change M.labels line.1 ∈ Finset.Icc 1 s
      rw [← rootLabels]
      exact (M.labels.mem_rootLabelSet M.data.layers
        (M.labels line.1)).2 ⟨line.1, line.2, rfl⟩⟩)
    ⟨by
      intro first second same
      apply Subtype.ext
      exact M.labels.injective (congrArg Subtype.val same),
    by
      intro label
      have labelMem :
          label.1 ∈ M.labels.rootLabelSet M.data.layers := by
        rw [rootLabels]
        exact label.2
      obtain ⟨line, root, same⟩ :=
        (M.labels.mem_rootLabelSet M.data.layers label.1).1 labelMem
      refine ⟨⟨line, root⟩, ?_⟩
      exact Subtype.ext same⟩

@[simp]
theorem remark513RootLineEquivPaperParticleLabel_apply_val
    (M : LabeledMolecule) (s : ℕ)
    (rootLabels :
      M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    (line : RootLine M.data.layers) :
    (remark513RootLineEquivPaperParticleLabel M s rootLabels line).1 =
      M.labels line.1 :=
  rfl

/-- Read a paper configuration on `[1, s]` as a configuration on the exact
root-line carrier of `M`. -/
def remark513PaperConfigurationToMoleculeRoot
    {d : ℕ} (M : LabeledMolecule) (s : ℕ)
    (rootLabels :
      M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    (z : PaperConfiguration d s) :
    MoleculeRootConfiguration d M.data :=
  fun line ↦ z (remark513RootLineEquivPaperParticleLabel
    M s rootLabels line)

@[simp]
theorem remark513PaperConfigurationToMoleculeRoot_apply
    {d : ℕ} (M : LabeledMolecule) (s : ℕ)
    (rootLabels :
      M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    (z : PaperConfiguration d s) (line : RootLine M.data.layers) :
    remark513PaperConfigurationToMoleculeRoot M s rootLabels z line =
      z (remark513RootLineEquivPaperParticleLabel M s rootLabels line) :=
  rfl

/-! ## The signed term in paper root coordinates -/

/-- The signed equation-(5.32) term evaluated in the canonical coordinate
chart supplied by normalized physical labels and on a paper root
configuration.  Convergence is still the explicit carrier-exact
`Definition57Equation532SignedIntegrable` premise. -/
noncomputable def definition57Equation532PaperSignedTerm
    {d ell : ℕ} (penrose : Definition57CarrierExactPenroseFamily d ell)
    (M : Definition57OneLayerMolecule ell) (s : ℕ)
    (normalized : Remark513NormalizedLabelSet M.molecule)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrable : Definition57Equation532SignedIntegrable
      penrose M tau density
        (remark513PhysicalNormalizedLineLabeling M.molecule normalized))
    (z : PaperConfiguration d s) : ℝ :=
  definition57Equation532SignedTerm penrose M epsilon tau density
    (remark513PhysicalNormalizedLineLabeling M.molecule normalized)
    integrable
    (remark513PaperConfigurationToMoleculeRoot
      M.molecule s rootLabels z)

/-- Definitional expansion of the paper-coordinate signed term. -/
theorem definition57Equation532PaperSignedTerm_eq
    {d ell : ℕ} (penrose : Definition57CarrierExactPenroseFamily d ell)
    (M : Definition57OneLayerMolecule ell) (s : ℕ)
    (normalized : Remark513NormalizedLabelSet M.molecule)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrable : Definition57Equation532SignedIntegrable
      penrose M tau density
        (remark513PhysicalNormalizedLineLabeling M.molecule normalized))
    (z : PaperConfiguration d s) :
    definition57Equation532PaperSignedTerm penrose M s normalized rootLabels
        epsilon tau density integrable z =
      definition57Equation532SignedTerm penrose M epsilon tau density
        (remark513PhysicalNormalizedLineLabeling M.molecule normalized)
        integrable
        (remark513PaperConfigurationToMoleculeRoot
          M.molecule s rootLabels z) :=
  rfl

/-! ## Canonical Remark-5.13 normalization -/

/-- The canonical Remark-5.13 representative has the complete normalized
physical label set required by the paper chart. -/
theorem remark513CanonicalOneLayerNormalizedLabelSet
    {ell : ℕ} (M : Definition57OneLayerMolecule ell) (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s) :
    Remark513NormalizedLabelSet
      (remark513NormalizedOneLayerMolecule M s rootLabels).molecule := by
  exact remark513NormalizedRepresentative_isNormalized
    M.molecule s rootLabels

/-- Canonical normalization leaves the root-label interval literally equal
to `[1, s]`. -/
theorem remark513CanonicalOneLayerRootLabelSet
    {ell : ℕ} (M : Definition57OneLayerMolecule ell) (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s) :
    (remark513NormalizedOneLayerMolecule M s rootLabels).molecule.labels.rootLabelSet
        (remark513NormalizedOneLayerMolecule M s rootLabels).molecule.data.layers =
      Finset.Icc 1 s := by
  exact remark513NormalizedRepresentative_rootLabelSet
    M.molecule s rootLabels

/-- The normalized physical chart, regarded on the unchanged source line
carrier. -/
noncomputable def remark513CanonicalPhysicalNormalizedLineLabeling
    {ell : ℕ} (M : Definition57OneLayerMolecule ell) (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s) :
    NormalizedLineLabeling M.molecule.data.incidence :=
  remark513PhysicalNormalizedLineLabeling
    (remark513NormalizedOneLayerMolecule M s rootLabels).molecule
    (remark513CanonicalOneLayerNormalizedLabelSet M s rootLabels)

/-- In the canonical physical chart, a source line occupies coordinate one
less than its normalized physical label. -/
@[simp]
theorem remark513CanonicalPhysicalNormalizedLineLabeling_apply_val
    {ell : ℕ} (M : Definition57OneLayerMolecule ell) (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s)
    (line : M.molecule.data.incidence.Line) :
    (remark513CanonicalPhysicalNormalizedLineLabeling
      M s rootLabels line).1 =
      remark513NormalizedLabeling M.molecule s rootLabels line - 1 := by
  rfl

/-- Canonical normalization induces the same paper root configuration as
the source representative because it fixes every root physical label. -/
theorem remark513PaperConfigurationToMoleculeRoot_normalized
    {d ell : ℕ} (M : Definition57OneLayerMolecule ell) (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s)
    (z : PaperConfiguration d s) :
    remark513PaperConfigurationToMoleculeRoot
        (remark513NormalizedOneLayerMolecule M s rootLabels).molecule s
        (remark513CanonicalOneLayerRootLabelSet M s rootLabels) z =
      remark513PaperConfigurationToMoleculeRoot
        M.molecule s rootLabels z := by
  funext line
  apply congrArg z
  apply Subtype.ext
  change remark513NormalizedLabeling M.molecule s rootLabels line.1 =
    M.molecule.labels line.1
  exact remark513NormalizedLabeling_apply_root
    M.molecule s rootLabels line.1 line.2

/-- Under carrier-exact equation (5.15), the paper-coordinate signed term of
the canonical normalized representative is exactly the source term in the
same finite coordinate chart.  The normalized-side convergence proof is the
one transferred from the explicit source-side hypothesis. -/
theorem definition57Equation532PaperSignedTerm_remark513Normalized
    {d ell : ℕ} {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (M : Definition57OneLayerMolecule ell) (s : ℕ)
    (rootLabels :
      M.molecule.labels.rootLabelSet M.molecule.data.layers =
        Finset.Icc 1 s)
    (positive : Definition57PhysicalLabelsPositive M.molecule)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrable : Definition57Equation532SignedIntegrable
      penrose M tau density
        (remark513CanonicalPhysicalNormalizedLineLabeling
          M s rootLabels))
    (z : PaperConfiguration d s) :
    definition57Equation532PaperSignedTerm penrose
        (remark513NormalizedOneLayerMolecule M s rootLabels) s
        (remark513CanonicalOneLayerNormalizedLabelSet M s rootLabels)
        (remark513CanonicalOneLayerRootLabelSet M s rootLabels)
        epsilon tau density
        (definition57Equation532SignedIntegrable_remark513Normalized
          equation515 M s rootLabels positive tau density
          (remark513CanonicalPhysicalNormalizedLineLabeling M s rootLabels)
          integrable)
        z =
      definition57Equation532SignedTerm penrose M epsilon tau density
        (remark513CanonicalPhysicalNormalizedLineLabeling M s rootLabels)
        integrable
        (remark513PaperConfigurationToMoleculeRoot
          M.molecule s rootLabels z) := by
  rw [definition57Equation532PaperSignedTerm_eq,
    remark513PaperConfigurationToMoleculeRoot_normalized]
  exact definition57Equation532SignedTerm_remark513Normalized
    equation515 M s rootLabels positive epsilon tau density
      (remark513CanonicalPhysicalNormalizedLineLabeling M s rootLabels)
      integrable
      (remark513PaperConfigurationToMoleculeRoot
        M.molecule s rootLabels z)

end

end Boltzmann.HardSphere
