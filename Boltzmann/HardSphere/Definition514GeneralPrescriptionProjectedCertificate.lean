module

public import Boltzmann.HardSphere.Definition514GeneralPrescriptionNoCrossComponentCollisions
public import Boltzmann.HardSphere.Definition514GenericProjectedDynamicsCertificate

/-!
# Actual component certificates for general molecule prescriptions

The proved exclusion of cross-component collisions supplies the complete
internal-collision law for the ORIGINAL Definition-5.14 components of a
general prescribed molecule, including a source with O-atoms. The generic
projection construction therefore gives an actual modified-dynamics
certificate for every projected component, without assuming containment.

The local governing property still reads the supplied certified GLOBAL
history. This is not a separately prescribed component flow, and does not
prove complement independence or general component-flow conjugacy.
All-O-deletion/component compatibility and actual local oracle agreement
remain distinct obligations. No source C-molecule context is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : GeneralMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (generalMoleculePrescribedGoverningProperty context ambientLabels) z0)

/-- Every actual collision of the general prescribed trajectory belongs to
one original residual/single-root component. The internal law is proved,
not supplied as an additional hypothesis. -/
theorem definition514GeneralPrescription_internalCollisionLaw :
    Definition514InternalCollisionLaw M Hprev (epsilon := epsilon)
      ambientLabels certificate.trajectory := by
  intro terminal i j omega hcollision
  obtain ⟨firstPart, first, hfirst⟩ := definition514ComponentLineSupport_cover
    M Hprev (ambientLabels.symm i)
  obtain ⟨secondPart, second, hsecond⟩ := definition514ComponentLineSupport_cover
    M Hprev (ambientLabels.symm j)
  have hfirstIndex :
      ambientLabels (definition514ComponentLineEmbedding M Hprev firstPart first) = i :=
    (congrArg ambientLabels hfirst).trans (ambientLabels.apply_symm_apply i)
  have hsecondIndex :
      ambientLabels (definition514ComponentLineEmbedding M Hprev secondPart second) = j :=
    (congrArg ambientLabels hsecond).trans (ambientLabels.apply_symm_apply j)
  have hparts : firstPart = secondPart := by
    by_contra hne
    have hno := definition514GeneralPrescription_noCrossComponentCollisionAtPair
      M Hprev context ambientLabels z0 certificate
        firstPart secondPart hne first second terminal
    apply hno
    refine ⟨omega, ?_⟩
    simpa only [hfirstIndex, hsecondIndex] using hcollision
  subst secondPart
  have hlocal : first ≠ second := by
    intro heq
    apply hcollision.precollisional.1
    rw [← hfirstIndex, ← hsecondIndex, heq]
  exact ⟨firstPart, first, second, hfirstIndex, hsecondIndex, hlocal⟩

/-- The actual component projection of a general prescribed certificate
carries a genuine certificate for the explicit global-history pullback rule.
No C-only source premise or extra internal-collision assumption occurs. -/
def definition514GeneralPrescriptionProjectedDynamicsCertificate
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence) :
    ModifiedDynamicsCertificate epsilon
      (definition514GenericProjectedGoverningProperty M Hprev ambientLabels
        certificate part componentLabels)
      (definition514ProjectedInitialConfiguration M Hprev ambientLabels part
        componentLabels z0) :=
  definition514GenericProjectedDynamicsCertificate M Hprev ambientLabels
    certificate
      (definition514GeneralPrescription_internalCollisionLaw M Hprev context
        ambientLabels z0 certificate) part componentLabels

/-- The constructed trajectory is literally the original component
projection, with its actual line injection and original normalized charts. -/
theorem definition514GeneralPrescriptionProjectedDynamicsCertificate_trajectory
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence) :
    (definition514GeneralPrescriptionProjectedDynamicsCertificate M Hprev
        context ambientLabels z0 certificate part componentLabels).trajectory =
      definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels certificate.trajectory :=
  rfl

end

end Boltzmann.HardSphere
