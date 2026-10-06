module

public import Boltzmann.HardSphere.Definition514MarkedExactFRelabeling

/-!
# Marked component-decoder naturality for Definition 5.14

This file proves that the dependent component-line equivalence constructed
for a simultaneously marked exact-F relabeling commutes with the literal
ambient line decoder.  The statement retains both the residual and every
single-root branch of the canonical decomposition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open Classical

noncomputable section

namespace Definition514MarkedExactFAtRootIso

/-- Read the literal ambient line represented by a canonically named line in
a complete-component restriction. -/
def restrictionAmbientLine
    (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent) :
    (canonicalComponentRestrictionLabeledMolecule source components).data.incidence.Line →
      source.data.incidence.Line :=
  fun line => ((componentRestrictionLineNaming source.data source.wellFormed
    components).symm line).1

/-- Canonical line naming is inverse to the literal ambient-line reader. -/
@[simp] theorem restrictionAmbientLine_naming
    (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    (line : ComponentRestrictionLine source.data
      source.wellFormed.lineEndWellFormed components) :
    restrictionAmbientLine source components
        (componentRestrictionLineNaming source.data source.wellFormed
          components line) = line.1 := by
  simp [restrictionAmbientLine]

private abbrev c603AlignedTarget
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    LabeledMolecule where
  data := target.molecule.1.data
  wellFormed := target.molecule.1.wellFormed
  labels := iso.moleculeIso.dataIso.transportLabeling source.molecule.1.labels

private def c603AlignedPhysicalIso
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    PhysicalLabeledMoleculeIso source.molecule.1 (c603AlignedTarget iso) where
  dataIso := iso.moleculeIso.dataIso
  label_map line :=
    iso.moleculeIso.dataIso.transportLabeling_apply_map
      source.molecule.1.labels line

/-- The generic canonical-restriction isomorphism from C599 sends a local
line to the canonical name of its transported literal ambient line. -/
theorem canonicalRestrictionIsoOfMapEq_ambientLine
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (sourceComponents :
      Finset source.molecule.1.data.incidence.MoleculeComponent)
    (targetComponents :
      Finset target.molecule.1.data.incidence.MoleculeComponent)
    (hcomponents : sourceComponents.map iso.componentEquiv.toEmbedding =
      targetComponents)
    (line : (canonicalComponentRestrictionLabeledMolecule source.molecule.1
      sourceComponents).data.incidence.Line) :
    restrictionAmbientLine target.molecule.1 targetComponents
        ((iso.canonicalRestrictionIsoOfMapEq sourceComponents targetComponents
          hcomponents).dataIso.incidenceIso.lineEquiv line) =
      iso.moleculeIso.dataIso.incidenceIso.lineEquiv
        (restrictionAmbientLine source.molecule.1 sourceComponents line) := by
  cases hcomponents
  let retained :=
    (componentRestrictionLineNaming source.molecule.1.data
      source.molecule.1.wellFormed sourceComponents).symm line
  have hname : componentRestrictionLineNaming source.molecule.1.data
      source.molecule.1.wellFormed sourceComponents retained = line :=
    (componentRestrictionLineNaming source.molecule.1.data
      source.molecule.1.wellFormed sourceComponents).apply_symm_apply line
  rw [← hname]
  unfold restrictionAmbientLine
  rw [Equiv.symm_apply_apply]
  have hlineMap :
      (iso.canonicalRestrictionIsoOfMapEq sourceComponents
          (sourceComponents.map iso.componentEquiv.toEmbedding) rfl).dataIso.incidenceIso.lineEquiv
            (componentRestrictionLineNaming source.molecule.1.data
              source.molecule.1.wellFormed sourceComponents retained) =
        (c603AlignedPhysicalIso iso).componentRestrictionLineEquiv
          sourceComponents
          (componentRestrictionLineNaming source.molecule.1.data
            source.molecule.1.wellFormed sourceComponents retained) := by
    rfl
  rw [hlineMap]
  rw [(c603AlignedPhysicalIso iso).componentRestrictionLineEquiv_naming]
  change
    ((componentRestrictionLineNaming target.molecule.1.data
      target.molecule.1.wellFormed
        (sourceComponents.map iso.componentEquiv.toEmbedding)).symm
      (componentRestrictionLineNaming target.molecule.1.data
        target.molecule.1.wellFormed
          (sourceComponents.map iso.componentEquiv.toEmbedding)
        ((c603AlignedPhysicalIso iso).retainedLineEquiv
          sourceComponents retained))).1 =
      iso.moleculeIso.dataIso.incidenceIso.lineEquiv retained.1
  rw [Equiv.symm_apply_apply]
  rfl

/-- On the residual branch, the global Definition-5.14 line decoder is the
literal ambient-line reader of the canonical restriction. -/
@[simp] theorem componentLinesEquiv_none
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (line : (definition514ComponentPart M Hprev none).data.incidence.Line) :
    definition514ComponentLinesEquiv M Hprev ⟨none, line⟩ =
      restrictionAmbientLine M.1
        (definition514CanonicalResidualComponents M.1 Hprev) line := by
  rfl

/-- On a discarded single-root branch, the global Definition-5.14 line
decoder is the literal ambient-line reader of that component restriction. -/
@[simp] theorem componentLinesEquiv_some
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (root : Definition514SingleRoot M Hprev)
    (line : (definition514ComponentPart M Hprev (some root)).data.incidence.Line) :
    definition514ComponentLinesEquiv M Hprev ⟨some root, line⟩ =
      restrictionAmbientLine M.1
        {definition57ExactComponentOfLine M.1 root.1} line := by
  rfl

/-- Evaluation of the dependent family equivalence on the residual branch. -/
@[simp] theorem componentLineFamilyEquiv_none
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (line : (definition514ComponentPart source.molecule
      source.previousLabels none).data.incidence.Line) :
    iso.componentLineFamilyEquiv ⟨none, line⟩ =
      ⟨none, iso.canonicalResidualRestrictionIso.dataIso.incidenceIso.lineEquiv
        line⟩ := by
  rfl

/-- Evaluation of the dependent family equivalence on a discarded
single-root branch. -/
@[simp] theorem componentLineFamilyEquiv_some
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (root : Definition514SingleRoot source.molecule source.previousLabels)
    (line : (definition514ComponentPart source.molecule
      source.previousLabels (some root)).data.incidence.Line) :
    iso.componentLineFamilyEquiv ⟨some root, line⟩ =
      ⟨some (iso.singleRootEquiv root),
        (iso.singleComponentRestrictionIso root).dataIso.incidenceIso.lineEquiv
          line⟩ := by
  rfl

/-- Forward commuting square: transport through the entire dependent
component-line family and then decode is exactly ambient line transport after
decoding.  Both the residual and every discarded single-root branch are
included. -/
theorem componentLineFamilyEquiv_decoder
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (entry :
      Σ part : Option
          (Definition514SingleRoot source.molecule source.previousLabels),
        (definition514ComponentPart source.molecule source.previousLabels
          part).data.incidence.Line) :
    definition514ComponentLinesEquiv target.molecule target.previousLabels
        (iso.componentLineFamilyEquiv entry) =
      iso.moleculeIso.dataIso.incidenceIso.lineEquiv
        (definition514ComponentLinesEquiv source.molecule
          source.previousLabels entry) := by
  rcases entry with ⟨part, line⟩
  cases part with
  | none =>
      have hnat := iso.canonicalRestrictionIsoOfMapEq_ambientLine
        (definition514CanonicalResidualComponents source.molecule.1
          source.previousLabels)
        (definition514CanonicalResidualComponents target.molecule.1
          target.previousLabels)
        iso.canonicalResidualComponents_map line
      rw [iso.componentLineFamilyEquiv_none line,
        componentLinesEquiv_none, componentLinesEquiv_none]
      simpa [canonicalResidualRestrictionIso] using hnat
  | some root =>
      have hcomponents :
          ({definition57ExactComponentOfLine source.molecule.1 root.1} :
              Finset source.molecule.1.data.incidence.MoleculeComponent).map
              iso.componentEquiv.toEmbedding =
            {definition57ExactComponentOfLine target.molecule.1
              (iso.singleRootEquiv root).1} := by
        simp only [Finset.map_singleton]
        change
          {iso.componentEquiv
            (definition57ExactComponentOfLine source.molecule.1 root.1)} =
          {definition57ExactComponentOfLine target.molecule.1
            (iso.singleRootEquiv root).1}
        rw [iso.componentEquiv_componentOfLine]
        rfl
      have hnat := iso.canonicalRestrictionIsoOfMapEq_ambientLine
        {definition57ExactComponentOfLine source.molecule.1 root.1}
        {definition57ExactComponentOfLine target.molecule.1
          (iso.singleRootEquiv root).1}
        hcomponents line
      rw [iso.componentLineFamilyEquiv_some root line,
        componentLinesEquiv_some, componentLinesEquiv_some]
      simpa [singleComponentRestrictionIso] using hnat

/-- Equality of the two forward composites in the marked component-decoder
square. -/
theorem componentLineFamilyEquiv_trans_decoder
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    iso.componentLineFamilyEquiv.trans
        (definition514ComponentLinesEquiv target.molecule
          target.previousLabels) =
      (definition514ComponentLinesEquiv source.molecule
        source.previousLabels).trans
          iso.moleculeIso.dataIso.incidenceIso.lineEquiv := by
  ext entry
  exact iso.componentLineFamilyEquiv_decoder entry

/-- Inverse commuting square, derived by applying the inverse ambient line
equivalence to the proved forward square. -/
theorem componentLineFamilyEquiv_symm_decoder
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (entry :
      Σ part : Option
          (Definition514SingleRoot target.molecule target.previousLabels),
        (definition514ComponentPart target.molecule target.previousLabels
          part).data.incidence.Line) :
    definition514ComponentLinesEquiv source.molecule source.previousLabels
        (iso.componentLineFamilyEquiv.symm entry) =
      iso.moleculeIso.dataIso.incidenceIso.lineEquiv.symm
        (definition514ComponentLinesEquiv target.molecule
          target.previousLabels entry) := by
  have hforward := iso.componentLineFamilyEquiv_decoder
    (iso.componentLineFamilyEquiv.symm entry)
  have hpulled := congrArg
    iso.moleculeIso.dataIso.incidenceIso.lineEquiv.symm hforward
  simpa using hpulled.symm

/-- Equality of the two inverse composites in the marked component-decoder
square. -/
theorem componentLineFamilyEquiv_symm_trans_decoder
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    iso.componentLineFamilyEquiv.symm.trans
        (definition514ComponentLinesEquiv source.molecule
          source.previousLabels) =
      (definition514ComponentLinesEquiv target.molecule
        target.previousLabels).trans
          iso.moleculeIso.dataIso.incidenceIso.lineEquiv.symm := by
  ext entry
  exact iso.componentLineFamilyEquiv_symm_decoder entry

end Definition514MarkedExactFAtRootIso

end

end Boltzmann.HardSphere
