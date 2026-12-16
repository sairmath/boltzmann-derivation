module

public import Boltzmann.HardSphere.Section15ExtendedWordIdentity
public import Boltzmann.Molecule.Section15CausalWordRigidityAE

/-!
# One initial AE set identifies every genuine E word event by event

Source: Definitions 3.7 and 4.1 and Appendix A of arXiv:2408.07818v3.
The previously proved generic finite-event contact exclusion discharges
exactly the boundary conditions of pointwise E-word identity. The initial
AE quantifier precedes ALL E certificates, finite queries, labelings and
candidate words. No time-dependent exceptional-set union is taken.

The conclusion retains original list positions and repeated-pair events,
forgetting only orientation. It is not merely a count/output identity,
and neither trajectory existence nor universal finiteness is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open HardSphere MeasureTheory
open scoped NNReal
noncomputable section

/-- Every admitted E word is the actual original unordered history on
ONE initial full-volume set, uniformly in all finite-history choices. -/
theorem section15_ae_extended_allFiniteQueries_word_unordered
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ (certificate : ExtendedDynamicsCertificate epsilon initial)
        (query : ℝ≥0) (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
        (labels : NormalizedLineLabeling M)
        (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}),
        definition73ActualCollisionWordOpenGapGate he word 0 (query : ℝ)
          (fun line => initial (labels line)) →
        Section15SameUnorderedLineWord word (regular.strictPastCanonicalCollisionLineWord labels) := by
  filter_upwards [HardSphere.ae_initialConfiguration_noContact (d := d) (N := M.lineCount) he,
    section15_ae_bareModified_allFiniteEvents_outgoing_not_precollisional (M := M) hd he]
    with initial noContact noOutgoing
  intro certificate query regular labels word admitted
  apply certificate.section15_extended_word_unordered_of_boundaryExclusion
    labels regular ?_ ?_ word admitted
  · intro first second _different
    exact noContact first second
  · intro time timeIn first second normal collision
    exact noOutgoing _ certificate time (regular.mono timeIn) first second normal collision

end
end Boltzmann.Molecule
