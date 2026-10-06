module

public import Boltzmann.HardSphere.TotalPaperIndicatorParticleCoordinates
public import Boltzmann.HardSphere.Definition529ActualComponentPaperIndexing
public import Boltzmann.HardSphere.Proposition512SubsetConfigurationMeasure

/-!
# Total PAPER coordinate representatives on their own physical volume

Locked source: Definition 5.7, printed page 41, especially the multiplier
and physical coordinate scope in (5.10)--(5.14); Proposition 5.10 on pages
42--47, especially (5.29); Definition 5.14 and the COMPLETE Proposition
5.16 context on pages 49--54, especially the actual single/residual
components and physical factorization used in (5.58)--(5.60).

The existing total PAPER particle-coordinate representatives already agree
for EVERY frozen complement at restrictions of almost every full source.
Here that conclusion descends to volume on the ACTUAL selected particle
subset. We transport the full AE statement through the genuine inverse
measure-preserving split, slice the product AE set, and use nonzero
complementary volume. This also covers an empty complementary carrier:
its configuration volume is nonzero, not an empty measure space.

Every complementary configuration is quantified AFTER local AE. No
uncountable intersection, measurable selector, or null-set pullback along
a fixed-complement section is used. The total PAPER multiplier, truncated
dynamics, physical labels and actual component carrier boundaries remain
unchanged. Each root splitting and component has its own literal local
configuration space and measure; no common space is silently substituted.

This proves neither pointwise complement independence on exceptional local
inputs nor measurability of these representatives. It does not identify
PAPER and certified indicators, transport input null sets through a flow
fiber, construct local physical dynamics, or prove the operator identity
(5.14)/(5.59) or the integral identity (5.58)/(5.60).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory
open scoped NNReal

noncomputable section

/-- An AE property depending only on the exact selected physical block
descends from full volume to the block's own volume. No measurability of
the predicate and no fixed complementary section are assumed. -/
theorem ae_definition51PartialConfiguration_of_full_restriction
    {d N : ℕ} (support : Definition51ParticleSubset N)
    (predicate : Definition51PartialConfiguration d support → Prop)
    (full : ∀ᵐ source : Definition51FullConfiguration d N ∂volume,
      predicate (definition51RestrictConfiguration support source)) :
    ∀ᵐ selected : Definition51PartialConfiguration d support ∂volume,
      predicate selected := by
  letI : SigmaFinite
      (volume : Measure (Definition51ComplementConfiguration d support)) := by
    change SigmaFinite (Measure.pi
      (fun _ : Definition51ComplementLabel support =>
        (volume : Measure (Boltzmann.PhasePoint d))))
    exact Measure.pi.sigmaFinite
      (fun _ : Definition51ComplementLabel support =>
        (volume : Measure (Boltzmann.PhasePoint d)))
  letI : NeZero
      (volume : Measure (Definition51ComplementConfiguration d support)) := by
    constructor
    apply Measure.measure_univ_ne_zero.mp
    change Measure.pi
      (fun _ : Definition51ComplementLabel support =>
        (volume : Measure (Boltzmann.PhasePoint d))) Set.univ ≠ 0
    rw [Measure.pi_univ]
    apply Finset.prod_ne_zero_iff.mpr
    intro label _
    exact isOpen_univ.measure_ne_zero
      (volume : Measure (Boltzmann.PhasePoint d)) Set.univ_nonempty
  have productGood :
      ∀ᵐ coordinates : Definition51PartialConfiguration d support ×
          Definition51ComplementConfiguration d support
        ∂(volume : Measure (Definition51PartialConfiguration d support)).prod
          (volume : Measure (Definition51ComplementConfiguration d support)),
        predicate coordinates.1 := by
    have inversePreserves : MeasurePreserving
        (definition51SplitConfigurationMeasurableEquiv d support).symm
        ((volume : Measure (Definition51PartialConfiguration d support)).prod
          (volume : Measure (Definition51ComplementConfiguration d support)))
        (volume : Measure (Definition51FullConfiguration d N)) := by
      convert MeasurePreserving.symm
        (definition51SplitConfigurationMeasurableEquiv d support)
        (measurePreserving_definition51SplitConfigurationMeasurableEquiv d support)
        using 1
      congr 2
      exact congrArg
        (fun inst : Fintype (Definition51ComplementLabel support) =>
          letI := inst
          (volume : Measure (Definition51PartialConfiguration d support)).prod
            (volume : Measure (Definition51ComplementConfiguration d support)))
        (Subsingleton.elim _ _)
    have transported := inversePreserves.quasiMeasurePreserving.ae full
    apply transported.mono
    intro coordinates good
    change predicate (definition51RestrictConfiguration support
      (definition51MergeConfiguration support coordinates.1 coordinates.2)) at good
    have restriction : definition51RestrictConfiguration support
        (definition51MergeConfiguration support coordinates.1 coordinates.2) =
          coordinates.1 :=
      congrArg Prod.fst ((definition51SplitConfiguration support).apply_symm_apply coordinates)
    rwa [restriction] at good
  filter_upwards [Measure.ae_ae_of_ae_prod productGood] with selected good
  obtain ⟨_complement, conclusion⟩ := good.exists
  exact conclusion

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (indexing : Definition57ExactPaperOAtomIndexing M)

/-- Almost every ACTUAL selected configuration works for ALL pairs of
complementary configurations. This is local-volume AE, not merely a
statement about restrictions of full-volume AE configurations. -/
theorem ae_definition57ExactTotalPaperIndicatorOnParticleCoordinates_local_eq_all_complements
    (hdimension : 2 ≤ d) (hepsilon : 0 < epsilon) :
    ∀ᵐ selected : Definition51PartialConfiguration d boundary.ambient.particleSet ∂volume,
      ∀ firstComplement secondComplement :
          Definition51ComplementConfiguration d boundary.ambient.particleSet,
        definition57ExactTotalPaperIndicatorOnParticleCoordinates
            truncated M boundary indexing firstComplement selected =
          definition57ExactTotalPaperIndicatorOnParticleCoordinates
            truncated M boundary indexing secondComplement selected := by
  exact ae_definition51PartialConfiguration_of_full_restriction
    boundary.ambient.particleSet
    (fun selected => ∀ firstComplement secondComplement :
        Definition51ComplementConfiguration d boundary.ambient.particleSet,
      definition57ExactTotalPaperIndicatorOnParticleCoordinates
          truncated M boundary indexing firstComplement selected =
        definition57ExactTotalPaperIndicatorOnParticleCoordinates
          truncated M boundary indexing secondComplement selected)
    (ae_definition57ExactTotalPaperIndicatorOnParticleCoordinates_eq_all_complements
      truncated M boundary indexing hdimension hepsilon)

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)

/-- Each actual single/residual component has complement-independent
PAPER coordinate representatives on its OWN literal physical volume.
Hprev and part specify the space before AE; both complements follow AE.
The component boundary's particle set is definitionally the original
retainedComponentParticleSubset, including an empty residual carrier. -/
theorem ae_retainedActualComponentPaperCoordinates_local_eq_all_complements
    (Hprev : Finset ℕ)
    (part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (hdimension : 2 ≤ d) (hepsilon : 0 < epsilon) :
    ∀ᵐ selected : Definition51PartialConfiguration d
        (realization.retainedComponentParticleSubset Hprev part) ∂volume,
      ∀ firstComplement secondComplement : Definition51ComplementConfiguration d
          (realization.retainedComponentParticleSubset Hprev part),
        definition57ExactTotalPaperIndicatorOnParticleCoordinates realization.truncated
            (definition514ActualComponentOneLayerMolecule
              realization.retainedExactFAtRoot Hprev part)
            (realization.retainedActualComponentCarrierBoundary Hprev part)
            (realization.retainedActualComponentPaperOAtomIndexing Hprev part)
            firstComplement selected =
          definition57ExactTotalPaperIndicatorOnParticleCoordinates realization.truncated
            (definition514ActualComponentOneLayerMolecule
              realization.retainedExactFAtRoot Hprev part)
            (realization.retainedActualComponentCarrierBoundary Hprev part)
            (realization.retainedActualComponentPaperOAtomIndexing Hprev part)
            secondComplement selected := by
  exact ae_definition57ExactTotalPaperIndicatorOnParticleCoordinates_local_eq_all_complements
    realization.truncated
    (definition514ActualComponentOneLayerMolecule realization.retainedExactFAtRoot Hprev part)
    (realization.retainedActualComponentCarrierBoundary Hprev part)
    (realization.retainedActualComponentPaperOAtomIndexing Hprev part)
    hdimension hepsilon

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
