module

public import Boltzmann.HardSphere.AlexanderOriginalRealTimeNullImages
public import Boltzmann.HardSphere.AlexanderSignedRepresentativeCongruence
public import Boltzmann.HardSphere.AlexanderExtendedNullImages

/-!
# Actual E/O agreement for signed transport on the nonoverlap carrier

The ordinary operator is the literal actual backward group flow on the
physical nonoverlap carrier, extended by zero. The E operator remains the
all-preimage sum of its SAME invariant raw flow on full configuration
space. The input support restriction is essential and explicit.

Agreement of trajectories on a conull source is combined with proved null
images of BOTH raw maps before comparing fibers. Hence no false rule that
AE equality alone preserves preimage sums is used. No total certified
realization at singular states is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

/-- The signed ordinary transport representative on the exact non-strict
nonoverlap carrier, zero-extended to ambient configuration space. -/
def alexanderOriginalAmbientFlowOperatorReal
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (T : ℝ≥0)
    (f : Boltzmann.Configuration d N → ℝ) : Boltzmann.Configuration d N → ℝ :=
  (Boltzmann.nonoverlapSet d N ε).indicator
    (fun W => f (alexanderOriginalRealTimeFlow hε (-(T : ℝ)) W))

/-- The actual all-real-time original representative has exactly its
actual inverse as preimage, not merely a singleton fiber cardinality. -/
theorem phaseFiberSumReal_alexanderOriginalRealTimeFlow
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (f : Boltzmann.Configuration d N → ℝ) (W : Boltzmann.Configuration d N) :
    phaseFiberSumReal (alexanderOriginalRealTimeFlow hε t) f W =
      f (alexanderOriginalRealTimeFlow hε (-t) W) := by
  have reaches : alexanderOriginalRealTimeFlow hε t
      (alexanderOriginalRealTimeFlow hε (-t) W) = W := by
    simpa only [neg_neg] using alexanderOriginalRealTimeFlow_inverse hε (-t) W
  unfold phaseFiberSumReal
  rw [tsum_eq_single (⟨alexanderOriginalRealTimeFlow hε (-t) W, reaches⟩ :
    {Z : Boltzmann.Configuration d N // alexanderOriginalRealTimeFlow hε t Z = W})]
  intro Z different
  apply False.elim
  apply different
  apply Subtype.ext
  calc
    Z.1 = alexanderOriginalRealTimeFlow hε (-t)
        (alexanderOriginalRealTimeFlow hε t Z.1) :=
      (alexanderOriginalRealTimeFlow_inverse hε t Z.1).symm
    _ = _ := congrArg (alexanderOriginalRealTimeFlow hε (-t)) Z.2

/-- Alexander.tex (2), signed operator part, for the constructed actual
representatives: every real input supported on the literal nonoverlap
carrier has equal E and zero-extended O transport almost everywhere in
AMBIENT volume. Integrability is not a premise, since actual E fibers are
finite. Dimension, diameter, support and observation time remain explicit. -/
theorem alexanderExtendedOriginalFlowOperatorReal_ae_eq
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0)
    (f : Boltzmann.Configuration d N → ℝ)
    (supported : ∀ Z, ¬ Boltzmann.Nonoverlap ε Z → f Z = 0) :
    (alexanderExtendedInvariantRegularRealization hd hε).flowOperatorReal T f =ᵐ[volume]
      alexanderOriginalAmbientFlowOperatorReal hε T f := by
  let E := (alexanderExtendedInvariantRegularRealization (N := N) hd hε).flowMap T
  let O := alexanderOriginalRealTimeFlow (d := d) (N := N) hε (T : ℝ)
  let D := Boltzmann.nonoverlapSet d N ε
  have sameOnD : E =ᵐ[volume.restrict D] O := by
    have extended : E =ᵐ[volume.restrict D]
        (alexanderModifiedDynamicsRegularRealization hd hε
          (extendedGoverningProperty d N ε)).flowMap T := ae_restrict_of_ae
      (alexanderExtendedInvariantFlowMap_ae_eq (N := N) hd hε T)
    have original := (alexanderOriginalRealTimeFlow_coe_ae (N := N) hd hε T).trans
      (alexanderOriginalFlow_ae_eq_regularExtendedFlow (N := N) hd hε T)
    exact extended.trans original.symm
  have localSame := localPhaseFiberSumReal_ae_eq_of_maps_ae_eq volume volume E O D
    ((ae_restrict_iff' (Boltzmann.measurableSet_nonoverlapSet d N ε)).mp sameOnD)
    (fun {bad} null => volume_image_alexanderExtendedInvariantFlow_of_null hd hε T (bad := bad) null)
    (fun {bad} null => volume_image_alexanderOriginalRealTimeFlow_of_null hd hε (T : ℝ) (bad := bad) null) f
  filter_upwards [localSame] with W equality
  change phaseFiberSumReal E f W = alexanderOriginalAmbientFlowOperatorReal hε T f W
  calc
    phaseFiberSumReal E f W = localPhaseFiberSumReal E D f W :=
      (localPhaseFiberSumReal_eq_full_of_supported E D f supported W).symm
    _ = localPhaseFiberSumReal O D f W := equality
    _ = phaseFiberSumReal O f W := localPhaseFiberSumReal_eq_full_of_supported O D f supported W
    _ = f (alexanderOriginalRealTimeFlow hε (-(T : ℝ)) W) :=
      phaseFiberSumReal_alexanderOriginalRealTimeFlow hε (T : ℝ) f W
    _ = alexanderOriginalAmbientFlowOperatorReal hε T f W := by
      by_cases physical : W ∈ D
      · change f (alexanderOriginalRealTimeFlow hε (-(T : ℝ)) W) =
          D.indicator (fun Z => f (alexanderOriginalRealTimeFlow hε (-(T : ℝ)) Z)) W
        rw [Set.indicator_of_mem physical]
      · have inverseOutside : ¬ Boltzmann.Nonoverlap ε
            (alexanderOriginalRealTimeFlow hε (-(T : ℝ)) W) := by
          intro inversePhysical
          have imagePhysical := alexanderOriginalRealTimeFlow_mapsTo_nonoverlap hε (T : ℝ) inversePhysical
          have inverse := alexanderOriginalRealTimeFlow_inverse hε (-(T : ℝ)) W
          rw [neg_neg] at inverse
          rw [inverse] at imagePhysical
          exact physical imagePhysical
        rw [supported _ inverseOutside, alexanderOriginalAmbientFlowOperatorReal,
          Set.indicator_of_notMem physical]

end Boltzmann.HardSphere
