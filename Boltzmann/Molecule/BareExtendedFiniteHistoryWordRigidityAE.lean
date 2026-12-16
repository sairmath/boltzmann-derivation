module

public import Boltzmann.HardSphere.BareExtendedFiniteHistoryWordRigidity
public import Boltzmann.Molecule.BareExtendedUniformOutgoingPrecollisionExclusion
public import Boltzmann.HardSphere.UniformInitialCollisionExclusion

/-!
# Uniform bare finite E-history word rigidity almost everywhere

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 4.1 and the
complete Appendix A proof of Proposition 4.5, printed pages 27, 35
and 186--188. ONE initial full-volume set excludes initial radius contact
and every pre-collisional pair in actual finite-event outgoing states.
The pointwise finite-history word-rigidity theorem therefore applies to
ALL supplied E-certificates, finite regular horizons, labelings and words
after that same AE quantifier.

The length is the EXACT actual strict-past collision count. The SAME
full original-line word output is the physical query's inverse-clock
chart, including its incoming value when the query is a collision time.
No word-length bound, phase alignment, associated reduction, Alexander
input, total realization, word-code uniqueness or branch disjointness is
assumed or asserted. This result does not construct any trajectory or
derive measurability or an integral law for a selected flow.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open HardSphere MeasureTheory
open scoped NNReal

noncomputable section

/-- One initial AE set controls the length and full output of EVERY
admitted word for every actual finite E-history, with no retained
initial or outgoing boundary-exclusion premise. -/
theorem ae_bareExtended_allFiniteQueries_openGapWord_length_and_output
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ (certificate : ExtendedDynamicsCertificate epsilon initial)
        (query : ℝ≥0) (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
        (labels : NormalizedLineLabeling M)
        (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}),
        definition73ActualCollisionWordOpenGapGate he word
          0 (query : ℝ) (fun line => initial (labels line)) →
        word.length = regular.strictPastCollisionTimeFinset.card ∧
          definition73ActualCollisionWordBranch he word (fun line => initial (labels line)) =
            definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)
              (certificate.trajectory query) := by
  filter_upwards [HardSphere.ae_initialConfiguration_noContact
      (d := d) (N := M.lineCount) he,
    ae_bareExtended_allFiniteEvents_outgoing_not_precollisional (M := M) hd he]
    with initial noContact noOutgoing
  intro certificate query regular labels word admitted
  apply certificate.openGapWord_length_and_output_of_boundaryExclusion
    labels query regular ?_ ?_ word admitted
  · intro first second _different
    exact noContact first second
  · intro time timeIn first second normal collision
    exact noOutgoing certificate time (regular.mono timeIn) first second normal collision

end

end Boltzmann.Molecule
