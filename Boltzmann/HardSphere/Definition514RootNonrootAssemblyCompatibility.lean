module

public import Boltzmann.HardSphere.Definition514RootNonrootCoordinateEvaluation

/-!
# Root/nonroot assembly and the Definition 5.14 input tensor

The actual root predicate, rather than an identification of subtype proofs
or normalized labels, joins the two blocks of a molecule configuration.
The C484 restricted-coordinate formulas and the C481 full-coordinate formula
show that this assembly commutes with the actual component decomposition.
The resulting fixed-root input product retains the inverse label swap on
every normalized single component.  No Penrose operator locality, integral
factorization, (5.58), (5.59), or Proposition 5.16 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open Classical
open scoped BigOperators

noncomputable section

namespace Boltzmann.Molecule

/-- Join root and nonroot phases on the literal raw line carrier, using the
actual root predicate of the supplied molecule. -/
def moleculeLineConfigurationOfRootNonroot {d : ℕ} (data : MoleculeData)
    (roots : MoleculeRootConfiguration d data)
    (nonroots : MoleculeNonrootConfiguration d data) :
    data.incidence.Line → PhasePoint d :=
  fun line => if h : data.layers.IsRootLine line then roots ⟨line, h⟩
    else nonroots ⟨line, h⟩

/-- The raw assembly reads the supplied root phase at an actual root. -/
theorem moleculeLineConfigurationOfRootNonroot_apply_root {d : ℕ}
    (data : MoleculeData) (roots : MoleculeRootConfiguration d data)
    (nonroots : MoleculeNonrootConfiguration d data)
    (line : RootLine data.layers) :
    moleculeLineConfigurationOfRootNonroot data roots nonroots line.1 = roots line := by
  simp only [moleculeLineConfigurationOfRootNonroot, dite_eq_left line.2]

/-- The raw assembly reads the supplied nonroot phase at an actual nonroot. -/
theorem moleculeLineConfigurationOfRootNonroot_apply_nonroot {d : ℕ}
    (data : MoleculeData) (roots : MoleculeRootConfiguration d data)
    (nonroots : MoleculeNonrootConfiguration d data)
    (line : NonrootLine data.layers) :
    moleculeLineConfigurationOfRootNonroot data roots nonroots line.1 =
      nonroots line := by
  simp only [moleculeLineConfigurationOfRootNonroot, dite_eq_right line.2]

/-- The normalized assembly has exactly this raw representation through
the supplied labeling's inverse, not through an assumed label identity. -/
theorem assembleMoleculeConfiguration_eq_raw_assembly {d : ℕ} {data : MoleculeData}
    (labels : NormalizedLineLabeling data.incidence)
    (roots : MoleculeRootConfiguration d data)
    (nonroots : MoleculeNonrootConfiguration d data) :
    assembleMoleculeConfiguration labels (roots, nonroots) =
      fun label => moleculeLineConfigurationOfRootNonroot data roots nonroots
        (labels.symm label) := rfl

end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

private abbrev residual := canonicalComponentRestrictionLabeledMolecule M.1
  (definition514CanonicalResidualComponents M.1 Hprev)

private abbrev normalizedSingle (root : Definition514SingleRoot M Hprev) :=
  definition514NormalizedSingleComponent M Hprev root

/-- Assembling each actual component and then reconstructing all raw lines
equals reconstructing roots and nonroots separately and assembling the
original molecule.  Both branches use the same C461 raw-line decoder. -/
theorem definition514_rootNonrootAssembly_commutes (d : ℕ)
    (roots : MoleculeRootConfiguration d (residual M Hprev).data ×
      (∀ root : Definition514SingleRoot M Hprev,
        MoleculeRootConfiguration d (normalizedSingle M Hprev root).data))
    (nonroots : MoleculeNonrootConfiguration d (residual M Hprev).data ×
      (∀ root : Definition514SingleRoot M Hprev,
        MoleculeNonrootConfiguration d (normalizedSingle M Hprev root).data)) :
    definition514NormalizedComponentConfigurationMeasurableEquiv M Hprev d
      (moleculeLineConfigurationOfRootNonroot (residual M Hprev).data
        roots.1 nonroots.1,
       fun root => moleculeLineConfigurationOfRootNonroot
         (normalizedSingle M Hprev root).data (roots.2 root) (nonroots.2 root)) =
      moleculeLineConfigurationOfRootNonroot M.1.data
        (definition514RootConfigurationMeasurableEquiv M Hprev d roots)
        (definition514NormalizedComponentNonrootConfigurationMeasurableEquiv
          M Hprev d nonroots) := by
  funext line
  obtain ⟨part, rfl⟩ :=
    (definition514LineEquivResidualAndSingleComponents M Hprev).symm.surjective line
  rw [definition514NormalizedComponentConfigurationMeasurableEquiv_apply_inverseLine]
  rcases part with line | ⟨root, line⟩
  · change moleculeLineConfigurationOfRootNonroot (residual M Hprev).data
        roots.1 nonroots.1 line = _
    by_cases h : (residual M Hprev).data.layers.IsRootLine line
    · have hsource :=
        (definition514LineEquivResidualAndSingleComponents_symm_isRootLine
          M Hprev (Sum.inl line)).mpr h
      have hline :
          (⟨_, hsource⟩ : RootLine M.1.data.layers) =
            (definition514RootLineEquivResidualAndNormalizedSingleComponents
              M Hprev).symm (Sum.inl ⟨line, h⟩) := by
        apply Subtype.ext
        exact (definition514RootLineEquivResidualAndNormalizedSingleComponents_symm_val
          M Hprev (Sum.inl ⟨line, h⟩)).symm
      simp only [moleculeLineConfigurationOfRootNonroot,
        dite_eq_left h, dite_eq_left hsource]
      rw [hline, definition514RootConfigurationMeasurableEquiv_apply_inverseRootLine]
      rfl
    · have hsource := fun hx => h
        ((definition514LineEquivResidualAndSingleComponents_symm_isRootLine
          M Hprev (Sum.inl line)).mp hx)
      have hline :
          (⟨_, hsource⟩ : NonrootLine M.1.data.layers) =
            (definition514NonrootLineEquivResidualAndSingleComponents
              M Hprev).symm (Sum.inl ⟨line, h⟩) := by
        apply Subtype.ext
        exact (definition514NonrootLineEquivResidualAndSingleComponents_symm_val
          M Hprev (Sum.inl ⟨line, h⟩)).symm
      simp only [moleculeLineConfigurationOfRootNonroot,
        dite_eq_right h, dite_eq_right hsource]
      rw [hline,
        definition514NormalizedComponentNonrootConfigurationMeasurableEquiv_apply_inverseNonrootLine]
      rfl
  · change moleculeLineConfigurationOfRootNonroot (normalizedSingle M Hprev root).data
        (roots.2 root) (nonroots.2 root) line = _
    by_cases h : (normalizedSingle M Hprev root).data.layers.IsRootLine line
    · have hsource :=
        (definition514LineEquivResidualAndSingleComponents_symm_isRootLine
          M Hprev (Sum.inr ⟨root, line⟩)).mpr h
      have hline :
          (⟨_, hsource⟩ : RootLine M.1.data.layers) =
            (definition514RootLineEquivResidualAndNormalizedSingleComponents
              M Hprev).symm (Sum.inr ⟨root, ⟨line, h⟩⟩) := by
        apply Subtype.ext
        exact (definition514RootLineEquivResidualAndNormalizedSingleComponents_symm_val
          M Hprev (Sum.inr ⟨root, ⟨line, h⟩⟩)).symm
      simp only [moleculeLineConfigurationOfRootNonroot,
        dite_eq_left h, dite_eq_left hsource]
      rw [hline, definition514RootConfigurationMeasurableEquiv_apply_inverseRootLine]
      rfl
    · have hsource := fun hx => h
        ((definition514LineEquivResidualAndSingleComponents_symm_isRootLine
          M Hprev (Sum.inr ⟨root, line⟩)).mp hx)
      have hline :
          (⟨_, hsource⟩ : NonrootLine M.1.data.layers) =
            (definition514NonrootLineEquivResidualAndSingleComponents
              M Hprev).symm (Sum.inr ⟨root, ⟨line, h⟩⟩) := by
        apply Subtype.ext
        exact (definition514NonrootLineEquivResidualAndSingleComponents_symm_val
          M Hprev (Sum.inr ⟨root, ⟨line, h⟩⟩)).symm
      simp only [moleculeLineConfigurationOfRootNonroot,
        dite_eq_right h, dite_eq_right hsource]
      rw [hline,
        definition514NormalizedComponentNonrootConfigurationMeasurableEquiv_apply_inverseNonrootLine]
      rfl

/-- The phase-dependent outside-`Hprev` input tensor, in the paper-shaped
fixed-root coordinates from C483.  A single root phase is expanded through
the genuine C480 inverse, and every single label through its inverse swap.
This is a pointwise input identity, not Penrose operator factorization. -/
theorem definition514_paperRootNonroot_inputProduct_outsidePrevious
    (d : ℕ) {A : Type*} [CommMonoid A] (factor : ℕ → PhasePoint d → A)
    (roots : MoleculeRootConfiguration d (residual M Hprev).data ×
      (Definition514SingleRoot M Hprev → PhasePoint d))
    (nonroots : MoleculeNonrootConfiguration d (residual M Hprev).data ×
      (∀ root : Definition514SingleRoot M Hprev,
        MoleculeNonrootConfiguration d (normalizedSingle M Hprev root).data)) :
    let original := definition514PaperRootNonrootComponentMeasurableEquiv
      M Hprev d (roots, nonroots)
    let singleRoots := (definition514SingleRootPhasesMeasurableEquiv M Hprev d).symm roots.2
    (∏ line : M.1.data.incidence.Line,
      if M.1.labels line ∈ Hprev then 1 else factor (M.1.labels line)
        (moleculeLineConfigurationOfRootNonroot M.1.data original.1 original.2 line)) =
      (∏ line : (residual M Hprev).data.incidence.Line,
        if (residual M Hprev).labels line ∈ Hprev then 1
        else factor ((residual M Hprev).labels line)
          (moleculeLineConfigurationOfRootNonroot (residual M Hprev).data
            roots.1 nonroots.1 line)) *
      ∏ root : Definition514SingleRoot M Hprev,
        ∏ line : (normalizedSingle M Hprev root).data.incidence.Line,
          factor ((Equiv.swap (M.1.labels root.1) 1).symm
            ((normalizedSingle M Hprev root).labels line))
            (moleculeLineConfigurationOfRootNonroot (normalizedSingle M Hprev root).data
              (singleRoots root) (nonroots.2 root) line) := by
  let expandedRoots := (roots.1,
    (definition514SingleRootPhasesMeasurableEquiv M Hprev d).symm roots.2)
  let z := (moleculeLineConfigurationOfRootNonroot (residual M Hprev).data
      roots.1 nonroots.1,
    fun root => moleculeLineConfigurationOfRootNonroot (normalizedSingle M Hprev root).data
      (expandedRoots.2 root) (nonroots.2 root))
  have hsplit := definition514_configurationLabelProduct_outsidePrevious_eq_normalized
    M Hprev d factor z
  have hassemble := definition514_rootNonrootAssembly_commutes
    M Hprev d expandedRoots nonroots
  change definition514NormalizedComponentConfigurationMeasurableEquiv M Hprev d z = _
    at hassemble
  dsimp only at hsplit
  rw [hassemble] at hsplit
  exact hsplit

end Boltzmann.HardSphere

end
