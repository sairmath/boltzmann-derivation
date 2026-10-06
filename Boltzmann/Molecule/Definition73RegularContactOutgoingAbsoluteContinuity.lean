module

public import Boltzmann.Molecule.Definition73CollisionOutgoingNonsingularity
public import Boltzmann.Molecule.Definition73OverlapOutgoingNonsingularity
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Definition 7.3: propagation of actual outgoing-phase absolute continuity

Locked source: arXiv:2408.07818v3, equations (7.3)--(7.4), printed
page 64. This is a measure-theoretic consequence for the existing local
regular C/O phase--time kernels. If the actual incoming phase-pair measure
is absolutely continuous with respect to ordinary pair-phase volume, the
actual outgoing phase marginal has the same absolute-continuity property.

The kernel composition is the literal measurable-kernel bind. Absolute
continuity of its input measures propagates through that bind and the
measurable projection forgetting time. The already proved base-volume
outgoing result then supplies the conclusion; output absolute continuity
is not a premise. The composition theorem imposes no s-finiteness, finite
mass, probability, or Markov condition on the arbitrary incoming measure.

The C result retains the positive dimension and radius needed for its
surface calculation. The O result retains every dimension and real radius.
Neither theorem proves that a particular history/prefix law satisfies the
input hypothesis, nor substitutes ordinary time volume for a contact fiber,
nor establishes physical grazing or same-component time-tie nullity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The actual C outgoing-phase marginal is nonsingular for any incoming
measure absolutely continuous with respect to ordinary phase-pair volume.
No finiteness or normalization condition on that input measure is required. -/
theorem definition73CollisionRegularContactKernel_outgoing_absolutelyContinuous_of_input
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (μ : Measure (PhasePoint d × PhasePoint d))
    (hμ : μ ≪ (volume : Measure (PhasePoint d × PhasePoint d))) :
    (((definition73PhaseTimeRegularContactKernel d .C).comap
        (fun z : PhasePoint d × PhasePoint d ↦ (epsilon, z))
        (measurable_const.prodMk measurable_id)) ∘ₘ μ).map Prod.fst ≪
      (volume : Measure (PhasePoint d × PhasePoint d)) := by
  let κ : Kernel (PhasePoint d × PhasePoint d) ((PhasePoint d × PhasePoint d) × ℝ) :=
    (definition73PhaseTimeRegularContactKernel d .C).comap
      (fun z : PhasePoint d × PhasePoint d ↦ (epsilon, z))
      (measurable_const.prodMk measurable_id)
  change (κ ∘ₘ μ).map Prod.fst ≪ (volume : Measure (PhasePoint d × PhasePoint d))
  have transported : (κ ∘ₘ μ).map Prod.fst ≪
      (κ ∘ₘ (volume : Measure (PhasePoint d × PhasePoint d))).map Prod.fst :=
    (hμ.comp_right κ).map measurable_fst
  exact transported.trans
    (definition73CollisionRegularContactKernel_outgoing_absolutelyContinuous_volume
      (d := d) hd he)

/-- The same propagation holds for the actual O outgoing-phase marginal,
including all real radii, all dimensions and all genuine zero fibers. -/
theorem definition73OverlapRegularContactKernel_outgoing_absolutelyContinuous_of_input
    {d : ℕ} (epsilon : ℝ) (μ : Measure (PhasePoint d × PhasePoint d))
    (hμ : μ ≪ (volume : Measure (PhasePoint d × PhasePoint d))) :
    (((definition73PhaseTimeRegularContactKernel d .O).comap
        (fun z : PhasePoint d × PhasePoint d ↦ (epsilon, z))
        (measurable_const.prodMk measurable_id)) ∘ₘ μ).map Prod.fst ≪
      (volume : Measure (PhasePoint d × PhasePoint d)) := by
  let κ : Kernel (PhasePoint d × PhasePoint d) ((PhasePoint d × PhasePoint d) × ℝ) :=
    (definition73PhaseTimeRegularContactKernel d .O).comap
      (fun z : PhasePoint d × PhasePoint d ↦ (epsilon, z))
      (measurable_const.prodMk measurable_id)
  change (κ ∘ₘ μ).map Prod.fst ≪ (volume : Measure (PhasePoint d × PhasePoint d))
  have transported : (κ ∘ₘ μ).map Prod.fst ≪
      (κ ∘ₘ (volume : Measure (PhasePoint d × PhasePoint d))).map Prod.fst :=
    (hμ.comp_right κ).map measurable_fst
  exact transported.trans
    (definition73OverlapRegularContactKernel_outgoing_absolutelyContinuous_volume
      (d := d) epsilon)

end

end Boltzmann.Molecule
