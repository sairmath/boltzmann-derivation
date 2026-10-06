module

public import Boltzmann.HardSphere.Remark513Equation532PaperCoordinates
public import Boltzmann.Molecule.AssociatedIntegralNaturality
public import Boltzmann.Molecule.PhysicalLabelIsomorphism

/-!
# Criterion for compatibility of the physical equation-(5.32) charts

The normalized physical chart sends the line with physical label `j` to the
zero-based coordinate `j - 1`.  A physical-label-preserving molecule
isomorphism therefore transports these chart coordinates without changing
their underlying natural-number values.

Compatibility with `MoleculeDataIso.lineFinEquiv` is more restrictive: it
holds exactly when the finite-coordinate equivalence induced by the stored
internal line equivalence is the value-preserving cast between the equal line
counts.  This is a criterion on the chosen exact carrier isomorphism, not an
automatic property of every physical-label-preserving isomorphism.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Pointwise transport of physical coordinates -/

/-- A physical-label-preserving isomorphism carries the physical chart of a
source line to the same raw finite index in the target count. -/
theorem remark513PhysicalNormalizedLineLabeling_map_eq_finCongr
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (sourceNormalized : Remark513NormalizedLabelSet source)
    (targetNormalized : Remark513NormalizedLabelSet target)
    (line : source.data.incidence.Line) :
    remark513PhysicalNormalizedLineLabeling target targetNormalized
        (iso.dataIso.incidenceIso.lineEquiv line) =
      finCongr iso.dataIso.lineCount_eq.symm
        (remark513PhysicalNormalizedLineLabeling source
          sourceNormalized line) := by
  apply Fin.ext
  simpa only [
    remark513PhysicalNormalizedLineLabeling_apply_val,
    finCongr_apply_coe] using
      congrArg (fun label : ℕ ↦ label - 1) (iso.label_map line)

/-! ## Exact compatibility criterion -/

/-- The normalized physical charts are compatible with the stored exact
carrier isomorphism if and only if its induced finite-coordinate equivalence
preserves every raw finite index.

The right-hand side is an equality of equivalences from the source finite
coordinate carrier to the target carrier.  It is an additional criterion on
`iso`; physical-label preservation alone does not assert this equality. -/
theorem remark513PhysicalNormalizedLineLabelingCompatible_iff_lineFinEquiv_eq_finCongr
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (sourceNormalized : Remark513NormalizedLabelSet source)
    (targetNormalized : Remark513NormalizedLabelSet target) :
    iso.dataIso.NormalizedLineLabelingCompatible
        (remark513PhysicalNormalizedLineLabeling source sourceNormalized)
        (remark513PhysicalNormalizedLineLabeling target targetNormalized) ↔
      iso.dataIso.lineFinEquiv =
        finCongr iso.dataIso.lineCount_eq.symm := by
  constructor
  · intro compatible
    apply Equiv.ext
    intro index
    obtain ⟨line, rfl⟩ :=
      (remark513PhysicalNormalizedLineLabeling source
        sourceNormalized).surjective index
    exact (compatible line).symm.trans
      (remark513PhysicalNormalizedLineLabeling_map_eq_finCongr
        iso sourceNormalized targetNormalized line)
  · intro preservesRawIndices line
    rw [preservesRawIndices]
    exact remark513PhysicalNormalizedLineLabeling_map_eq_finCongr
      iso sourceNormalized targetNormalized line

/-- Explicit preservation of every raw finite coordinate index supplies the
compatibility premise required by the equation-(5.32) chart-covariance
theorems.  This corollary exposes the pointwise form of the extra criterion. -/
theorem remark513PhysicalNormalizedLineLabelingCompatible_of_rawIndexPreserving
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (sourceNormalized : Remark513NormalizedLabelSet source)
    (targetNormalized : Remark513NormalizedLabelSet target)
    (preservesRawIndices : ∀ index,
      iso.dataIso.lineFinEquiv index =
        finCongr iso.dataIso.lineCount_eq.symm index) :
    iso.dataIso.NormalizedLineLabelingCompatible
      (remark513PhysicalNormalizedLineLabeling source sourceNormalized)
      (remark513PhysicalNormalizedLineLabeling target targetNormalized) := by
  apply (remark513PhysicalNormalizedLineLabelingCompatible_iff_lineFinEquiv_eq_finCongr
    iso sourceNormalized targetNormalized).2
  apply Equiv.ext
  exact preservesRawIndices

end

end Boltzmann.HardSphere
