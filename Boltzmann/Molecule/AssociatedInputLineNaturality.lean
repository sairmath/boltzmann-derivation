module

public import Boltzmann.Molecule.AssociatedIntegralNaturality

/-!
# Naturality of the actual line factors in associated input Q

Source: locked arXiv:2408.07818v3, complete printed pages 32--34,
Definition 3.23 and the literal line product in equation (3.13).

An exact molecule-data isomorphism preserves each numerical start layer
and the lowest layer. Consequently it preserves both the actual evaluation
time `(ell1[p]-1)*tau` and the spatial-shift duration `(ell1[p]-ellLo)*tau`.
Compatible normalized charts then identify the actual shifted phase points,
and a genuine finite-carrier reindexing proves covariance of the full fA
line product. Source and target charts need not be canonical.

The target positive-lowest-layer proof is derived from the source proof
through the existing exact layer equality. The SAME tau and fA are used;
no desired weight equality, analytic integrability, sign, scaling or
well-formedness premise is introduced. This does not compare initial-link
factors or claim full Q/transport/integral covariance.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeDataIso

open scoped BigOperators NNReal

noncomputable section

/-- The literal start time is unchanged on the corresponding particle line;
the target source-domain proof is transported from the original one. -/
theorem associatedInputStartTime_map
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (hLo : 1 ≤ source.layers.bounds.ellLo) (tau : PositiveLayerWidth)
    (line : source.incidence.Line) :
    associatedInputStartTime (iso.ellLo_eq ▸ hLo) tau (iso.incidenceIso.lineEquiv line) =
      associatedInputStartTime hLo tau line := by
  unfold associatedInputStartTime
  rw [iso.startLayer_map]

/-- The literal spatial free-flight duration is preserved, with its original
lowest-layer subtraction and layer width. -/
theorem associatedInputSpatialShiftDuration_map
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (tau : PositiveLayerWidth) (line : source.incidence.Line) :
    associatedInputSpatialShiftDuration tau (iso.incidenceIso.lineEquiv line) =
      associatedInputSpatialShiftDuration tau line := by
  unfold associatedInputSpatialShiftDuration
  rw [iso.startLayer_map, ← iso.ellLo_eq]

/-- Compatible charts and the actual configuration equivalence identify
the full shifted phase point for each corresponding line. -/
theorem associatedInputShiftedPhase_eq_of_compatible
    (d : ℕ) {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    (tau : PositiveLayerWidth)
    (z : Boltzmann.Configuration d target.incidence.lineCount)
    (line : source.incidence.Line) :
    associatedInputShiftedPhase sourceLabels tau (iso.configurationEquiv d z) line =
      associatedInputShiftedPhase targetLabels tau z (iso.incidenceIso.lineEquiv line) := by
  simp only [associatedInputShiftedPhase, iso.configurationEquiv_apply,
    ← compatible line, iso.associatedInputSpatialShiftDuration_map]

/-- The finite product over ALL actual particle-line identities is covariant
under the exact configuration transport, using arbitrary compatible charts. -/
theorem associatedInputLineProduct_eq_of_compatible
    (d : ℕ) {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (hLo : 1 ≤ source.layers.bounds.ellLo)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (z : Boltzmann.Configuration d target.incidence.lineCount) :
    (∏ line : source.incidence.Line,
      fA (associatedInputStartTime hLo tau line)
        (associatedInputShiftedPhase sourceLabels tau (iso.configurationEquiv d z) line)) =
      ∏ line : target.incidence.Line,
        fA (associatedInputStartTime (iso.ellLo_eq ▸ hLo) tau line)
          (associatedInputShiftedPhase targetLabels tau z line) := by
  apply Fintype.prod_equiv iso.incidenceIso.lineEquiv
  intro line
  rw [iso.associatedInputStartTime_map hLo tau line,
    iso.associatedInputShiftedPhase_eq_of_compatible d sourceLabels targetLabels compatible tau z line]

end

end Boltzmann.Molecule.MoleculeDataIso
