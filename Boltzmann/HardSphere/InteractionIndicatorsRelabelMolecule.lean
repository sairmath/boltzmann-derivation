import Boltzmann.HardSphere.InteractionIndicators
import Boltzmann.HardSphere.PartialDynamicsRelabelCovariance

/-!
# Relabeling a one-layer C-molecule by an ambient permutation

An ambient label permutation acts on a one-layer C-molecule by carrying
its particle set onto the image and composing its line labeling with the
subset-label correspondence; the abstract carrier and every certificate
are unchanged.  The restriction of an ambient configuration to the image
set is the relabeling of the restriction of the pulled-back
configuration, which is the elementary exchange law feeding the
trajectory covariance of relabeled molecules.

Everything here is proved; no boundary is consumed.
-/

namespace Boltzmann.HardSphere

open scoped NNReal

noncomputable section

variable {d N ell : ℕ}

/-- The relabeled one-layer C-molecule: same carrier, particle set carried
onto the image, line labeling composed with the correspondence. -/
def definition53RelabelOneLayerCMolecule
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (M : Definition53OneLayerCMolecule N ell) :
    Definition53OneLayerCMolecule N ell where
  data := M.data
  wellFormed := M.wellFormed
  isCMolecule := M.isCMolecule
  layer_positive := M.layer_positive
  lowestLayer_eq := M.lowestLayer_eq
  highestLayer_eq := M.highestLayer_eq
  particleSet := M.particleSet.image sigma
  lineLabelEquiv := M.lineLabelEquiv.trans
    (definition51SubsetLabelRelabelEquiv sigma M.particleSet)

/-- The relabeled molecule's particle labels are the permuted labels. -/
@[simp]
theorem definition53RelabelOneLayerCMolecule_particleLabel
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (M : Definition53OneLayerCMolecule N ell)
    (line : M.data.incidence.Line) :
    (definition53RelabelOneLayerCMolecule sigma M).particleLabel line =
      sigma (M.particleLabel line) :=
  rfl

/-- Restriction to the image subset is the relabeling of the restriction
of the pulled-back ambient configuration. -/
theorem definition51RestrictConfiguration_image
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (lambda : Definition51ParticleSubset N)
    (z0 : Definition51FullConfiguration d N) :
    definition51RestrictConfiguration (lambda.image sigma) z0 =
      definition51RelabelPartialConfiguration sigma
        (definition51RestrictConfiguration lambda
          (fun label => z0 (sigma label))) := by
  funext label
  show z0 label.1 =
    z0 (sigma ((definition51SubsetLabelRelabelEquiv sigma
      lambda).symm label).1)
  exact congrArg z0 (sigma.apply_symm_apply label.1).symm

end

end Boltzmann.HardSphere
