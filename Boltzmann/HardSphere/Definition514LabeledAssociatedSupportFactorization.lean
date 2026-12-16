module

public import Boltzmann.HardSphere.Definition514AssociatedForwardEventData
public import Boltzmann.HardSphere.Definition514LabeledAssociatedReverseReduction

/-!
# Exact pointwise Definition 5.14 associated-support factorization

For fixed ambient and component normalized charts, label-compatible associated
support of the ambient exact F-molecule is equivalent to ambient admissibility
on the shifted horizon together with label-compatible associated support of
every literal residual/single-root projected component trajectory.

The ambient admissibility conjunct is essential: separate component
certificates do not by themselves control cross-component trajectory events.
This is a pointwise reduction-support equivalence, not the product of
indicators in equation (5.59), the integral identity (5.60), or Proposition
5.16.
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
    {d : ℕ} {epsilon : ℝ}
    (layerWidth : PositiveLayerWidth)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)

/-- Exact forward-and-reverse pointwise decomposition of the corrected,
coordinate-aware associated-reduction support. -/
theorem definition514LabeledAssociatedSupport_iff_ambientAdmissible_and_componentSupports :
    reducesByLabeledAssociatedTopologicalReductionCertificate d M.1.data
        epsilon layerWidth ambientLabels trajectory ↔
      AdmissibleTrajectoryOn epsilon trajectory
          (associatedReductionTimeWindow M.1.data layerWidth.1) ∧
        ∀ part : Option (Definition514SingleRoot M Hprev),
          reducesByLabeledAssociatedTopologicalReductionCertificate d
            (definition514ComponentPart M Hprev part).data epsilon layerWidth
            (componentLabels part)
            (definition514ProjectedComponentTrajectory M Hprev ambientLabels
              part (componentLabels part) trajectory) := by
  constructor
  · rintro ⟨ambientReduction⟩
    refine ⟨ambientReduction.reduction.trajectoryAdmissible, ?_⟩
    exact definition514LabeledAssociatedSupport_components_of_ambient M Hprev
      layerWidth ambientLabels componentLabels trajectory ⟨ambientReduction⟩
  · rintro ⟨ambientAdmissible, componentSupports⟩
    exact
      definition514LabeledAssociatedSupport_of_ambientAdmissible_and_componentSupports
        M Hprev layerWidth ambientLabels componentLabels trajectory
          ambientAdmissible componentSupports

end

end Boltzmann.HardSphere
