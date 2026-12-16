module

public import Boltzmann.Molecule.Section14ZeroOrderCarriers
public import Boltzmann.Molecule.CumulantFormula
public import Boltzmann.HardSphere.ParticleInitialFreeFlight

/-!
# The original prescribed flow of a zero-order leading molecule

For any supplied original AssociatedIntegralRealization, the actual T
clauses force one physical particle. A collision requires two distinct
labels, so the original modified-dynamics certificate gives global free
transport. Its actual flow fiber has exactly one element, namely inverse
free transport. These are the physical flow facts needed for the zero-order
input in (14.6), without changing the original prescription predicate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical HardSphere
open scoped NNReal
noncomputable section

variable {parameters : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
  (exactT : MoleculeData.ExactIsTRepresentative parameters M)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (atoms : M.data.incidence.atomCount = 0)
  {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth} {fA : ApproximateOneParticleDensity d}
  (realization : AssociatedIntegralRealization d epsilon tau fA M)

include exactT rhoZero atoms

/-- The actual supplied prescribed trajectory is free transport at every
time and every initial configuration of the original zero-order molecule. -/
theorem section14_zeroOrder_prescribed_trajectory
    (initial : Configuration d M.data.incidence.lineCount) (time : ℝ≥0)
    (particle : Fin M.data.incidence.lineCount) :
    realization.flow.trajectory initial time particle =
      Kinetic.freeTransport (time : ℝ) (initial particle) := by
  letI : Subsingleton (Fin M.data.incidence.lineCount) :=
    Fintype.card_le_one_iff_subsingleton.mp (by
      simpa only [Fintype.card_fin] using (section14_zeroOrder_line_count exactT rhoZero atoms).le)
  apply (realization.flow.dynamics.realization.certificate initial).particle_eq_freeTransport_initial_of_no_prior_collision particle time
  rintro earlier _ ⟨other, normal, collision⟩
  exact collision.discontinuities.distinct (Subsingleton.elim _ _)

/-- Every original prescribed-flow fiber consists of the single inverse
free-transport configuration. This is the actual equation-(3.4) carrier. -/
abbrev section14_zeroOrder_flowPreimageUnique (time : ℝ≥0)
    (target : Configuration d M.data.incidence.lineCount) :
    Unique (ModifiedFlowPreimage realization.flow.dynamics.realization time target) := by
  let incoming : Configuration d M.data.incidence.lineCount :=
    fun particle => Kinetic.freeTransport (-(time : ℝ)) (target particle)
  have inverse : modifiedFlowMap realization.flow.dynamics.realization time incoming = target := by
    funext particle
    change realization.flow.trajectory incoming time particle = target particle
    rw [section14_zeroOrder_prescribed_trajectory exactT rhoZero atoms realization]
    dsimp only [incoming]
    rw [← Kinetic.freeTransport_add, add_neg_cancel, Kinetic.freeTransport_zero]
  refine { default := ⟨incoming, inverse⟩, uniq := ?_ }
  intro source
  apply Subtype.ext
  funext particle
  have forward := congrFun source.property particle
  change realization.flow.trajectory source.val time particle = target particle at forward
  rw [section14_zeroOrder_prescribed_trajectory exactT rhoZero atoms realization] at forward
  have backward := congrArg (Kinetic.freeTransport (-(time : ℝ))) forward
  rw [← Kinetic.freeTransport_add, neg_add_cancel, Kinetic.freeTransport_zero] at backward
  exact backward

end
end Boltzmann.Molecule
