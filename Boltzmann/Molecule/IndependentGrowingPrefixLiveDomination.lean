module

public import Boltzmann.Molecule.Definition73GrowingLiveVolumeDomination
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Joint live-volume domination for two independent stopped prefixes

Locked source: arXiv:2408.07818v3, Definition 5.1(3), Definition 5.3,
Definition 7.3 and the local calculation (7.15). Two independently chosen
original molecule carriers retain their own bottom coordinates, schedules,
stopping counts and growing histories. The actual parallel product of
their two stopped kernels, integrated against the PRODUCT of their original
all-bottom volumes, has its joint live marginal bounded by the PRODUCT of
their original all-line volumes.

The joint domination is derived from the two already proved individual
dominations and the exact product-kernel composition identity. It is not
an assumption on a joint physical law. All original coordinates, including
empty lines, remain in the products; neither kernel is normalized or
assumed Markov. No measure on a selected pair of lines is substituted for
these full live measures.

This theorem concerns actual finite growing-prefix carriers, not yet the
physical initial coordinates or independent Definition-5.3 reductions.
It does not assert any relation between composed independent trajectories
and a trajectory evolved on their union, or any almost-everywhere contact
claim. Those applications require their genuine coordinate and phase
readers separately.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

/-- Exact integration of a parallel kernel against the product of its two
independent input measures. No probability or mass-one hypothesis is used. -/
private theorem independentParallelComp_integrated
    {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (first : Kernel A B) (second : Kernel C D)
    [IsSFiniteKernel first] [IsSFiniteKernel second]
    (firstInput : Measure A) (secondInput : Measure C)
    [SFinite firstInput] [SFinite secondInput] :
    (first ∥ₖ second) ∘ₘ (firstInput.prod secondInput) =
      (first ∘ₘ firstInput).prod (second ∘ₘ secondInput) := by
  symm
  rw [Measure.prod_comp_right, Measure.prod_comp_left, Measure.comp_assoc,
    Kernel.parallelComp_id_left_comp_parallelComp, Kernel.comp_id]

/-- The actual two independent stopped growing-prefix kernels have joint
live marginal dominated by the original product of all-line phase volumes.
The two stopping counts and both original finite carriers are independent. -/
theorem definition73IndependentGrowingPrefixes_live_le_volume
    {firstMolecule secondMolecule : RawIncidence} {d : ℕ}
    (firstSchedule : firstMolecule.Definition73AtomLinearization)
    (secondSchedule : secondMolecule.Definition73AtomLinearization)
    (firstPath : firstMolecule.LinePathWellFormed)
    (secondPath : secondMolecule.LinePathWellFormed)
    (firstPresentations : firstMolecule.Definition73AtomBranchPresentationFamily)
    (secondPresentations : secondMolecule.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (firstCount secondCount : ℕ)
    (hfirst : firstCount ≤ firstMolecule.atomCount)
    (hsecond : secondCount ≤ secondMolecule.atomCount) :
    (((firstSchedule.definition73GrowingHistoryPrefixKernel
          firstPath firstPresentations epsilon firstCount hfirst) ∥ₖ
        (secondSchedule.definition73GrowingHistoryPrefixKernel
          secondPath secondPresentations epsilon secondCount hsecond)) ∘ₘ
      ((volume : Measure (Definition73BottomEndPhaseConfiguration d firstMolecule)).prod
        (volume : Measure (Definition73BottomEndPhaseConfiguration d secondMolecule)))).map
      (Prod.map
        (firstSchedule.definition73GrowingLivePhaseReader
          firstPath firstPresentations firstCount hfirst)
        (secondSchedule.definition73GrowingLivePhaseReader
          secondPath secondPresentations secondCount hsecond)) ≤
      (volume : Measure (Definition73LinePhaseConfiguration d firstMolecule)).prod
        (volume : Measure (Definition73LinePhaseConfiguration d secondMolecule)) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite
      (volume : Measure (Definition73BottomEndPhaseConfiguration d firstMolecule)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite
      (volume : Measure (Definition73BottomEndPhaseConfiguration d secondMolecule)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite
      (volume : Measure (Definition73LinePhaseConfiguration d secondMolecule)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  let firstKernel := firstSchedule.definition73GrowingHistoryPrefixKernel
    (d := d) firstPath firstPresentations epsilon firstCount hfirst
  let secondKernel := secondSchedule.definition73GrowingHistoryPrefixKernel
    (d := d) secondPath secondPresentations epsilon secondCount hsecond
  letI : IsSFiniteKernel firstKernel :=
    firstSchedule.isSFiniteKernel_definition73GrowingHistoryPrefixKernel
      firstPath firstPresentations epsilon firstCount hfirst
  letI : IsSFiniteKernel secondKernel :=
    secondSchedule.isSFiniteKernel_definition73GrowingHistoryPrefixKernel
      secondPath secondPresentations epsilon secondCount hsecond
  change (((firstKernel ∥ₖ secondKernel) ∘ₘ _).map _) ≤ _
  rw [independentParallelComp_integrated,
    ← Measure.map_prod_map _ _
      (firstSchedule.measurable_definition73GrowingLivePhaseReader
        firstPath firstPresentations firstCount hfirst)
      (secondSchedule.measurable_definition73GrowingLivePhaseReader
        secondPath secondPresentations secondCount hsecond)]
  exact Measure.prod_mono
    (firstSchedule.definition73GrowingHistoryPrefixKernel_live_le_volume
      firstPath firstPresentations hd hepsilon firstCount hfirst)
    (secondSchedule.definition73GrowingHistoryPrefixKernel_live_le_volume
      secondPath secondPresentations hd hepsilon secondCount hsecond)

end

end Boltzmann.Molecule
