module

public import Boltzmann.Molecule.Section15ModifiedEventContactExclusion
public import Boltzmann.HardSphere.Section15CausalOutgoingExclusion
public import Boltzmann.HardSphere.Section15CausalWordRigidity
public import Boltzmann.HardSphere.UniformInitialCollisionExclusion

/-!
# One initial full-volume set gives actual causal word rigidity

Source: arXiv:2408.07818v3, Definitions 3.7, 3.15 and 4.3,
and the Appendix A proof of Proposition 4.5, printed pages 27, 29--30,
35 and 187--188. Actual finite-word contact nullity is independent of
the governing property. Its ONE initial full-volume set therefore excludes
every other pair's radius contact at every supplied finite actual event,
including pairs disjoint from the active pair. The generic actual outgoing
lemma then discharges the full post-collision pre-collision exclusion.

Intersecting with initial radius-contact nullity discharges exactly both
explicit boundary hypotheses of the proved pointwise causal word rigidity.
ALL governing properties occur after the first AE quantifier; in the causal
specialization ALL size readings, caps, certificates, finite regular
horizons, original labelings and candidate words also occur after it.
No uncountable union of time- or trajectory-dependent exceptional sets is
used. Candidate pair orientations are not forced to agree.

This is uniform finite-history word rigidity, not trajectory existence,
AE regularity for a selected dynamics, all-admissible finiteness, a total
flow realization, branch disjointness, or the physical error in (3.20).
The actual regular witness is explicit for each supplied finite horizon.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open HardSphere MeasureTheory
open scoped NNReal
noncomputable section

/-- The SAME initial AE set works for every governing property and every
finite actual event. Other-pair exclusion includes disjoint pairs, so no
E-specific collision trigger is used for this generic modified conclusion. -/
theorem section15_ae_bareModified_allFiniteEvents_outgoing_not_precollisional
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ (Pro : ModifiedGoverningProperty d M.lineCount epsilon)
        (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
        (time : ℝ≥0) (_regular : RegularTrajectoryOn epsilon certificate.trajectory time)
        (first second : Fin M.lineCount) (normal : Velocity d),
        CollisionAtPair epsilon certificate.trajectory time first second normal →
        ∀ (left right : Fin M.lineCount), left ≠ right → ∀ candidateNormal : Velocity d,
          ¬ PrecollisionalAtNormal epsilon
            (configurationCollisionUpdate (certificate.trajectory time) first second normal left)
            (configurationCollisionUpdate (certificate.trajectory time) first second normal right)
            candidateNormal := by
  filter_upwards [section15_ae_bareModified_allFiniteEvents_noOtherContact (M := M) hd he]
    with initial noOther
  intro Pro certificate time regular first second normal collision
  exact certificate.section15_outgoing_not_precollisional_of_noOtherContact collision
    (noOther Pro certificate time regular first second normal collision)

/-- Uniform actual length and physical output for EVERY causally admitted
word, with initial and outgoing exclusions proved rather than retained as
premises. Time zero and incoming query-time collision values are included. -/
theorem section15_ae_causal_allFiniteQueries_word_length_and_output
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
        (certificate : ModifiedDynamicsCertificate epsilon
          (section15CausalHistoryGoverning reading Lambda Gamma) initial)
        (query : ℝ≥0) (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
        (labels : NormalizedLineLabeling M)
        (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}),
        section15CausalWordGate he reading Lambda Gamma word [] 0 (query : ℝ)
          (fun line => initial (labels line)) →
        word.length = regular.strictPastCollisionCount ∧
          definition73ActualCollisionWordBranch he word (fun line => initial (labels line)) =
            definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)
              (certificate.trajectory query) := by
  filter_upwards [HardSphere.ae_initialConfiguration_noContact (d := d) (N := M.lineCount) he,
    section15_ae_bareModified_allFiniteEvents_outgoing_not_precollisional (M := M) hd he]
    with initial noContact noOutgoing
  intro reading Lambda Gamma certificate query regular labels word admitted
  apply certificate.section15_causal_word_length_output_of_boundaryExclusion
    reading Lambda Gamma labels regular ?_ ?_ word admitted
  · intro first second _different
    exact noContact first second
  · intro time timeIn first second normal collision
    exact noOutgoing _ certificate time (regular.mono timeIn) first second normal collision

end
end Boltzmann.Molecule
