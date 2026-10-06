module

public import Boltzmann.Main.Section14ActualFullSourceNativeBudget
public import Boltzmann.Main.Section14ActualCompleteNativeRecursion
public import Boltzmann.Main.BlueprintActualTerminalContext

/-!
# The whole-Q budget on the actual physical layer grid

The original positive-time constructor supplies the actual natural caps and
their qualification. The complete native recursion supplies its own preceding
Meas/L1 factor, and its successor agrees with the original actual measurable
layer on the whole phase measure. Restriction to the measurable test set then
transports the existing complete-source budget to that actual physical grid.

The finite tree uses the same natural cutoff as this actual recursion. No
equality with the unrounded real scale is claimed. Both original whole-Q
sums are retained, including the leading residual coefficient and the complete
subleading weights. Their numerical rates and the Bol induction are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualNativeLayerWholeQBudget

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Section5ActualAE.Topological Section5ActualMeasurableLayerApproximation
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open Section14ActualLeadingFullSourceBridge Section14ActualMixedAbsoluteJointBound
open Section14ActualCompleteNativeRecursion Section14ActualFullSourceNativeBudget
open scoped NNReal ENNReal BigOperators

noncomputable section

/-- The actual constructor and native recursion produce every cap, preceding
Meas/L1 and whole-source AE qualification used by the grid budget. Consumer:
the leading/subleading numerical budget and strictly earlier-layer P6.1
induction, then the actual Theorem 1 terminal consumer. -/
theorem actualNativeLayerGrid_setIntegral_sub_le_wholeQBudget
    {d : ℕ} (scales : BlueprintTheoremOneScales) (hd : 2 ≤ d)
    {epsilon time : ℝ} (positiveEpsilon : 0 < epsilon)
    (small : epsilon ≤ Real.exp (-2)) (positiveTime : 0 < time)
    (timeBound : time.toNNReal ≤ (scales.L : ℝ≥0) * scales.tauMax.1)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (previous : ℕ) (inRange : previous + 1 ≤ scales.L)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    let ctx := BlueprintActualTerminalContext.ofFixedScales d scales hd epsilon time
      positiveEpsilon small positiveTime timeBound
    let p := ctx.parameters
    let current : PositiveCumulantLayerIndex p.L :=
      ⟨previous + 1, Finset.mem_Icc.mpr ⟨by omega, by simpa only [p, ctx.layerCount_eq] using inRange⟩⟩
    let earlier := p.tParameters current
    let g := (actualCompleteNativeLayerFactors p hd ctx.two f0 finite previous).1
    ENNReal.ofReal |(∫ phase in s,
      actualMeasurableLayerApproximation p hd ctx.two f0 finite
        (((previous + 1 : ℕ) : ℝ≥0) * p.tau.1) phase ∂volume) -
      ∫ phase in s,
        section14FinitePositiveTreeApproximation
          (section14PaperTreeOrderCount (p.Lambda (previous + 1) : ℝ))
          p.epsilon p.tau p.tau.val g (Kinetic.freeTransport (-(p.tau.val : ℝ)) phase) ∂volume| ≤
      (4 * (earlier.exactTAtomBound + 1) : ℝ≥0∞) *
        Section14ActualContactOClassSumMajorant.errorWholeQClassSum earlier p.epsilon p.tau g s +
      ∑' cls : Definition511T ⟨p.Lambda (previous + 1), p.Gamma⟩ (previous + 1),
        if support : (Quotient.out cls).1.data.IsFull ∧
            (Quotient.out cls).1.data.incidence.linkCount = 0 then
          if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
            if Section14ActualLeadingRepresentative earlier (Quotient.out cls).1.data.incidence.atomCount
                (actualLeadingFullSourceBoundary (Quotient.out cls) support hasAtom) then 0 else
              let M := Quotient.out cls
              ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data p.epsilon) *
                ∫⁻ state, ENNReal.ofReal (actualMixedOrbitAbsoluteRootInput M p.tau g s state)
                  ∂(M.1.wellFormed.parentAcyclic.definition73AtomLinearization.definition73ScheduledRegularJointMeasure
                    (d := d) M.1.wellFormed.definition73AtomBranchPresentationFamily p.epsilon).restrict
                      {state | state.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers p.tau}
          else 0
        else 0 := by
  intro ctx p current earlier g
  have bounded : previous + 1 ≤ p.L := by
    simpa only [p, ctx.layerCount_eq] using inRange
  have two : 2 ≤ p.Lambda (previous + 1) := ctx.two _ (by omega) bounded
  have agreement : Definition57320ExactTParameterAgreement
      ⟨p.Lambda (previous + 1), p.Gamma⟩ (previous + 1) earlier := ⟨rfl, rfl, rfl⟩
  have cap : earlier.clusterCap = ⌈(p.Lambda (previous + 1) : ℝ)⌉₊ := by
    change p.Lambda (previous + 1) = ⌈(p.Lambda (previous + 1) : ℝ)⌉₊
    exact (Nat.ceil_natCast _).symm
  have large : 1 < (p.Lambda (previous + 1) : ℝ) := by
    exact_mod_cast (show 1 < p.Lambda (previous + 1) by omega)
  have gMeasurable : Measurable g :=
    (actualCompleteNativeLayerFactors p hd ctx.two f0 finite previous).2.1
  have gIntegrable : Integrable g volume :=
    (actualCompleteNativeLayerFactors p hd ctx.two f0 finite previous).2.2
  have native := (actualCompleteNativeLayerFactors_recursion p hd ctx.two f0 finite).2
    previous bounded
  have grid := (actualCompleteNativeLayerFactors_spec p hd ctx.two f0 finite
    (previous + 1) bounded).2.2
  have actualSource :
      actualMeasurableLayerApproximation p hd ctx.two f0 finite
          (((previous + 1 : ℕ) : ℝ≥0) * p.tau.1) =ᵐ[volume]
        actualNextLayerFactor ⟨p.Lambda (previous + 1), p.Gamma⟩ (previous + 1)
          two hd p.epsilon_positive p.tau g := grid.symm.trans native
  have actualIntegral := integral_congr_ae (ae_restrict_of_ae (s := s) actualSource)
  rw [actualIntegral]
  exact actualNextLayerFactor_setIntegral_sub_le_wholeQBudget
    agreement (p.Lambda (previous + 1) : ℝ) cap large two hd p.epsilon_positive p.tau
    f0 finite g gMeasurable gIntegrable s hs

end

end Boltzmann.Main.Section14ActualNativeLayerWholeQBudget
