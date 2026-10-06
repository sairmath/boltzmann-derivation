module

public import Boltzmann.Molecule.Definition73ResidualDiracConditionalIntegral
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Exact all-atom time restrictions of the residual-Dirac comparison

Locked source: arXiv:2408.07818v3, Definition 7.3, equation (7.5), and
Proposition 7.5, equations (7.10)--(7.13), printed pages 64--67. The actual
conditional and independent residual-Dirac measures are restricted by the
same arbitrary measurable set of literal real times at every actual atom.
The inverse conditional chart reads those times as `(outputs atom).2`.

The source specialization uses the entire existing real associated domain:
strict numerical layer intervals and the immediate-parent inequalities.
It imposes no extra total ordering, no auxiliary t_min, and no selection
of a chronological sector. Positive physical lowest layer is explicitly
required in the separate lemma deriving positivity of every stored time;
the coordinate transport identities themselves are valid on the literal
real carrier without that additional assumption.

Time restriction can remove mass. The equivalence transports exactly the
restricted measure, including its zero fibers, without normalization.
Every real epsilon, natural dimension, bottom end including empty ends,
and empty atom carrier is retained. Arbitrary nonnegative test functions
are allowed by the measurable-equivalence lower-integral theorem. There
is no ambient endpoint or tie-null substitution, all-schedule partition,
physical indicator identification, or full associated-operator claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The original strict domain yields positive stored real times when
the physical lowest layer is positive. The layer hypothesis is explicit. -/
theorem definition73ResidualHistoryTimes_pos_of_realAssociatedTimeDomain
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (lowestLayerPositive : 1 ≤ layers.bounds.ellLo)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
    (houtputs : (fun atom ↦ (outputs atom).2) ∈
      definition73RealAssociatedTimeDomain layers tau) :
    ∀ atom : M.Atom, 0 < (outputs atom).2 := by
  intro atom
  have hLayerNat : 1 ≤ (layers.atomLayer atom).1 :=
    lowestLayerPositive.trans (AtomLayer.lower_le (layers.atomLayer atom))
  have hLayerReal : (1 : ℝ) ≤ ((layers.atomLayer atom).1 : ℝ) := by
    exact_mod_cast hLayerNat
  have hLower : 0 ≤ (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) :=
    mul_nonneg (sub_nonneg.mpr hLayerReal) (NNReal.coe_nonneg tau.1)
  exact hLower.trans_lt (houtputs.1 atom).1

namespace RawIncidence.Definition73AtomLinearization

/-- Restrict both actual measures by precisely the same set of all atom
times, using the literal inverse-chart time reader. -/
theorem definition75ConditionalIntegrationKernel_restrict_time_eq_residualDirac_comap
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (timeSet : Set (Definition73RealAtomTimes M)) (htimeSet : MeasurableSet timeSet) :
    (schedule.definition75ConditionalIntegrationKernel presentations epsilon bottom).restrict
        (Prod.snd ⁻¹' timeSet) =
      ((definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom).restrict
        ((fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d ↦
          fun atom ↦ (outputs atom).2) ⁻¹' timeSet)).comap
        (definition73ConditionalHistoryMeasurableEquiv hpath presentations) := by
  have hpreimage :
      (definition73ConditionalHistoryMeasurableEquiv hpath presentations).symm ⁻¹'
          (Prod.snd ⁻¹' timeSet) =
        (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d ↦
          fun atom ↦ (outputs atom).2) ⁻¹' timeSet := rfl
  rw [schedule.definition75ConditionalIntegrationKernel_eq_residualDirac_comap
    hpath presentations epsilon bottom,
    ← (definition73ConditionalHistoryMeasurableEquiv hpath presentations).map_symm,
    Measure.restrict_map
      (definition73ConditionalHistoryMeasurableEquiv hpath presentations).symm.measurable
      (htimeSet.preimage measurable_snd),
    hpreimage,
    (definition73ConditionalHistoryMeasurableEquiv hpath presentations).map_symm]

/-- Arbitrary nonnegative observables satisfy the same exact restricted
integral identity; measurability or finiteness of the test is not required. -/
theorem lintegral_definition75ConditionalIntegrationKernel_restrict_time_eq_residualDirac
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (timeSet : Set (Definition73RealAtomTimes M)) (htimeSet : MeasurableSet timeSet)
    (test : Definition75IntegrationPhaseTimeConfiguration d M → ℝ≥0∞) :
    ∫⁻ phaseTimes in Prod.snd ⁻¹' timeSet, test phaseTimes
        ∂schedule.definition75ConditionalIntegrationKernel presentations epsilon bottom =
      ∫⁻ outputs in (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d ↦
          fun atom ↦ (outputs atom).2) ⁻¹' timeSet,
        test ((definition73ConditionalHistoryMeasurableEquiv hpath presentations).symm outputs)
        ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom := by
  rw [schedule.definition75ConditionalIntegrationKernel_restrict_time_eq_residualDirac_comap
    hpath presentations epsilon bottom timeSet htimeSet,
    ← (definition73ConditionalHistoryMeasurableEquiv hpath presentations).map_symm]
  exact lintegral_map_equiv test
    (definition73ConditionalHistoryMeasurableEquiv hpath presentations).symm

/-- Specialize the exact measure identity to the whole source domain D:
strict layer bounds and parent inequalities, not an auxiliary total sector. -/
theorem definition75ConditionalIntegrationKernel_restrict_realAssociated_eq_residualDirac_comap
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (layers : LayerData M) (tau : PositiveLayerWidth) :
    (schedule.definition75ConditionalIntegrationKernel presentations epsilon bottom).restrict
        (Prod.snd ⁻¹' definition73RealAssociatedTimeDomain layers tau) =
      ((definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom).restrict
        ((fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d ↦
          fun atom ↦ (outputs atom).2) ⁻¹'
            definition73RealAssociatedTimeDomain layers tau)).comap
        (definition73ConditionalHistoryMeasurableEquiv hpath presentations) :=
  schedule.definition75ConditionalIntegrationKernel_restrict_time_eq_residualDirac_comap
    hpath presentations epsilon bottom (definition73RealAssociatedTimeDomain layers tau)
    (measurableSet_definition73RealAssociatedTimeDomain layers tau)

/-- The literal conditional integral over the original whole source D is
the independent residual-Dirac integral with that same all-atom restriction. -/
theorem lintegral_definition75ConditionalIntegrationKernel_restrict_realAssociated_eq_residualDirac
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (test : Definition75IntegrationPhaseTimeConfiguration d M → ℝ≥0∞) :
    ∫⁻ phaseTimes in Prod.snd ⁻¹' definition73RealAssociatedTimeDomain layers tau,
        test phaseTimes
        ∂schedule.definition75ConditionalIntegrationKernel presentations epsilon bottom =
      ∫⁻ outputs in (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d ↦
          fun atom ↦ (outputs atom).2) ⁻¹' definition73RealAssociatedTimeDomain layers tau,
        test ((definition73ConditionalHistoryMeasurableEquiv hpath presentations).symm outputs)
        ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom :=
  schedule.lintegral_definition75ConditionalIntegrationKernel_restrict_time_eq_residualDirac
    hpath presentations epsilon bottom (definition73RealAssociatedTimeDomain layers tau)
    (measurableSet_definition73RealAssociatedTimeDomain layers tau) test

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
