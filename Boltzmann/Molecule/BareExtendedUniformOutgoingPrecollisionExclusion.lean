module

public import Boltzmann.HardSphere.BareExtendedOutgoingPrecollisionExclusion
public import Boltzmann.Molecule.BareExtendedEventThirdContactExclusion

/-!
# Full outgoing pre-collision exclusion at every finite actual E-event

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 4.1 and the
complete proof of Proposition 4.5 in Appendix A, printed pages 27, 35
and 186--188. The initial full-volume set for bare finite histories
excludes third-particle contacts at every actual event. This discharges
the pointwise premise of the full physical outgoing exclusion theorem.

ONE initial AE quantifier precedes every supplied E-certificate, actual
event, finite-horizon witness, active pair and candidate pair/normal.
No associated molecule reduction, separation, initial no-collision,
trajectory selection, total realization or new Alexander input is used.
The raw incidence supplies only a finite line carrier. This theorem
does not construct trajectories or assert a global separation law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open HardSphere MeasureTheory
open scoped NNReal

noncomputable section

/-- The real full outgoing configuration at every finite actual E-event
has no pre-collisional distinct pair, including the non-strict convention.
The third-particle exclusion is derived, not retained as a hypothesis. -/
theorem ae_bareExtended_allFiniteEvents_outgoing_not_precollisional
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ (certificate : ExtendedDynamicsCertificate epsilon initial)
        (time : ℝ≥0) (_regular : RegularTrajectoryOn epsilon certificate.trajectory time)
        (first second : Fin M.lineCount) (normal : Velocity d),
        CollisionAtPair epsilon certificate.trajectory time first second normal →
        ∀ (left right : Fin M.lineCount), left ≠ right →
          ∀ candidateNormal : Velocity d,
            ¬ PrecollisionalAtNormal epsilon
              (configurationCollisionUpdate (certificate.trajectory time)
                first second normal left)
              (configurationCollisionUpdate (certificate.trajectory time)
                first second normal right) candidateNormal := by
  filter_upwards [ae_bareExtended_allFiniteEvents_noThirdContact (M := M) hd he]
    with initial generic
  intro certificate time regular first second normal collision
  apply certificate.configurationCollisionUpdate_not_precollisional_of_noThirdContact collision
  intro third notFirst notSecond
  let labels : NormalizedLineLabeling M := Identity.equivFin
  have collisionInLabels : CollisionAtPair epsilon certificate.trajectory time
      (labels (labels.symm first)) (labels (labels.symm second)) normal := by
    simpa only [Equiv.apply_symm_apply] using collision
  have firstThird : labels.symm first ≠ labels.symm third :=
    fun equal => notFirst (labels.symm.injective equal).symm
  have secondThird : labels.symm second ≠ labels.symm third :=
    fun equal => notSecond (labels.symm.injective equal).symm
  constructor
  · simpa [Boltzmann.position] using
      generic certificate time regular labels (labels.symm first) (labels.symm second)
        (labels.symm third) normal true collisionInLabels firstThird secondThird
  · simpa [Boltzmann.position] using
      generic certificate time regular labels (labels.symm first) (labels.symm second)
        (labels.symm third) normal false collisionInLabels firstThird secondThird

end

end Boltzmann.Molecule
