module

public import Boltzmann.HardSphere.Definition514RootNonrootAssemblyCompatibility
public import Boltzmann.HardSphere.Definition514ActualLabeledAssociatedIntegralTransport

/-!
# Fixed-root locality of the Definition 5.14 component reader

The full ambient configuration assembled from the genuine residual/single
root and nonroot coordinates is read by each component as that component's
own root/nonroot assembly.  Both sides use their explicitly supplied
normalized charts.  The proof passes through the root/nonroot assembly-compatibility module's raw-line assembly square
and the actual the canonical component decomposition line decoder, rather than identifying configuration
carriers by cardinality.

This supplies the missing coordinate-locality step after the actual associated integral transport.  It contains
no flow, signed-series, Fubini, or integral-factorization assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
  Classical

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

private abbrev c591Residual :=
  canonicalComponentRestrictionLabeledMolecule M.1
    (definition514CanonicalResidualComponents M.1 Hprev)

private abbrev c591NormalizedSingle
    (root : Definition514SingleRoot M Hprev) :=
  definition514NormalizedSingleComponent M Hprev root

/-- Select the literal root-coordinate block belonging to one component. -/
def definition514ComponentRootCoordinateFamily {d : ℕ}
    (roots : MoleculeRootConfiguration d (c591Residual M Hprev).data ×
      (∀ root : Definition514SingleRoot M Hprev,
        MoleculeRootConfiguration d
          (c591NormalizedSingle M Hprev root).data))
    (part : Option (Definition514SingleRoot M Hprev)) :
    MoleculeRootConfiguration d
      (definition514ComponentPart M Hprev part).data :=
  match part with
  | none => roots.1
  | some root => roots.2 root

/-- Select the literal nonroot-coordinate block belonging to one component. -/
def definition514ComponentNonrootCoordinateFamily {d : ℕ}
    (nonroots : MoleculeNonrootConfiguration d (c591Residual M Hprev).data ×
      (∀ root : Definition514SingleRoot M Hprev,
        MoleculeNonrootConfiguration d
          (c591NormalizedSingle M Hprev root).data))
    (part : Option (Definition514SingleRoot M Hprev)) :
    MoleculeNonrootConfiguration d
      (definition514ComponentPart M Hprev part).data :=
  match part with
  | none => nonroots.1
  | some root => nonroots.2 root

/-- Reading a component from the ambient root/nonroot assembly returns the
same component assembled from its own selected root and nonroot blocks. -/
theorem definition514ComponentConfigurationFamilyEquiv_assemble_componentCoordinates
    {d : ℕ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (roots : MoleculeRootConfiguration d (c591Residual M Hprev).data ×
      (∀ root : Definition514SingleRoot M Hprev,
        MoleculeRootConfiguration d
          (c591NormalizedSingle M Hprev root).data))
    (nonroots : MoleculeNonrootConfiguration d (c591Residual M Hprev).data ×
      (∀ root : Definition514SingleRoot M Hprev,
        MoleculeNonrootConfiguration d
          (c591NormalizedSingle M Hprev root).data)) :
    definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
        componentLabels
        (assembleMoleculeConfiguration ambientLabels
          (definition514RootConfigurationMeasurableEquiv M Hprev d roots,
            definition514NormalizedComponentNonrootConfigurationMeasurableEquiv
              M Hprev d nonroots)) =
      fun part =>
        assembleMoleculeConfiguration (componentLabels part)
          (definition514ComponentRootCoordinateFamily M Hprev roots part,
            definition514ComponentNonrootCoordinateFamily M Hprev nonroots part) := by
  let localRaw :
      ((c591Residual M Hprev).data.incidence.Line → PhasePoint d) ×
        (∀ root : Definition514SingleRoot M Hprev,
          (c591NormalizedSingle M Hprev root).data.incidence.Line →
            PhasePoint d) :=
    (moleculeLineConfigurationOfRootNonroot (c591Residual M Hprev).data
      roots.1 nonroots.1,
     fun root => moleculeLineConfigurationOfRootNonroot
      (c591NormalizedSingle M Hprev root).data
        (roots.2 root) (nonroots.2 root))
  have hassembly := definition514_rootNonrootAssembly_commutes
    M Hprev d roots nonroots
  change definition514NormalizedComponentConfigurationMeasurableEquiv
      M Hprev d localRaw = _ at hassembly
  funext part i
  rw [definition514ComponentConfigurationFamilyEquiv_apply]
  rw [definition514ReadNormalizedComponentConfiguration_eq_projectedInitial]
  change assembleMoleculeConfiguration ambientLabels
      (definition514RootConfigurationMeasurableEquiv M Hprev d roots,
        definition514NormalizedComponentNonrootConfigurationMeasurableEquiv
          M Hprev d nonroots)
      (ambientLabels (definition514ComponentLineEmbedding M Hprev part
        ((componentLabels part).symm i))) = _
  rw [assembleMoleculeConfiguration_eq_raw_assembly]
  change moleculeLineConfigurationOfRootNonroot M.1.data
      (definition514RootConfigurationMeasurableEquiv M Hprev d roots)
      (definition514NormalizedComponentNonrootConfigurationMeasurableEquiv
        M Hprev d nonroots)
      (ambientLabels.symm (ambientLabels
        (definition514ComponentLineEmbedding M Hprev part
          ((componentLabels part).symm i)))) = _
  rw [ambientLabels.symm_apply_apply]
  rw [← hassembly]
  cases part with
  | none =>
      let labels : NormalizedLineLabeling (c591Residual M Hprev).data.incidence :=
        componentLabels none
      let localIndex : Fin (c591Residual M Hprev).data.incidence.lineCount := i
      change definition514NormalizedComponentConfigurationMeasurableEquiv
          M Hprev d localRaw
          ((definition514LineEquivResidualAndSingleComponents M Hprev).symm
            (Sum.inl (labels.symm localIndex))) =
        assembleMoleculeConfiguration labels (roots.1, nonroots.1) localIndex
      calc
        _ = localRaw.1 (labels.symm localIndex) :=
          definition514NormalizedComponentConfigurationMeasurableEquiv_apply_inverseLine
            M Hprev d localRaw (Sum.inl (labels.symm localIndex))
        _ = assembleMoleculeConfiguration labels
            (roots.1, nonroots.1) localIndex := by
          change moleculeLineConfigurationOfRootNonroot
              (c591Residual M Hprev).data roots.1 nonroots.1
                (labels.symm localIndex) = _
          rw [← labels.apply_symm_apply localIndex]
          rfl
  | some root =>
      let labels : NormalizedLineLabeling
          (c591NormalizedSingle M Hprev root).data.incidence :=
        componentLabels (some root)
      let localIndex : Fin
          (c591NormalizedSingle M Hprev root).data.incidence.lineCount := i
      change definition514NormalizedComponentConfigurationMeasurableEquiv
          M Hprev d localRaw
          ((definition514LineEquivResidualAndSingleComponents M Hprev).symm
            (Sum.inr ⟨root, labels.symm localIndex⟩)) =
        assembleMoleculeConfiguration labels
          (roots.2 root, nonroots.2 root) localIndex
      calc
        _ = localRaw.2 root (labels.symm localIndex) :=
          definition514NormalizedComponentConfigurationMeasurableEquiv_apply_inverseLine
            M Hprev d localRaw (Sum.inr ⟨root, labels.symm localIndex⟩)
        _ = assembleMoleculeConfiguration labels
            (roots.2 root, nonroots.2 root) localIndex := by
          change moleculeLineConfigurationOfRootNonroot
              (c591NormalizedSingle M Hprev root).data
              (roots.2 root) (nonroots.2 root)
              (labels.symm localIndex) = _
          rw [← labels.apply_symm_apply localIndex]
          rfl

end

end Boltzmann.HardSphere
