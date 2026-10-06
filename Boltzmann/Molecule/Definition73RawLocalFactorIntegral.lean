module

public import Boltzmann.Molecule.Definition73RawAtomStateKernel

/-!
# Actual state updates as literal radial and vector-factor integrals

Locked source: arXiv:2408.07818v3, Definition 7.3 (7.3)--(7.4), and the
local integration in Proposition 7.5 (7.15), printed pages 64--67.

The actual raw state-kernel integral is exactly the local radial-time
integral followed by the original incoming-flux/vector kernel integral,
with the resulting ordered output inserted into the actual shared edges
and atom time. A finite prefix followed by one atom obeys the same formula:
the local factors are evaluated at the actual intermediate input phases.
No independent copy of an incoming edge, ordinary incoming-position volume,
or extra flux, surface-area or diameter factor is introduced.

These are exact local and successor identities on the strict regular
branch. A full output-history carrier reconstruction and a global Delta
identification remain separate. No positivity, finite mass, Markov law,
physical indicator, exceptional-set removal or chronological restriction
is assumed or concluded here. All real diameters and dimensions remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace RawIncidence.Definition73AtomBranchPresentation

variable {M : RawIncidence} {atom : M.Atom} {d : ℕ}

/-- Integrating a test against the actual raw atom step is precisely the
radial-time and incoming-flux/vector factor integral with actual state writes. -/
theorem lintegral_definition73RawAtomStateKernel_eq_localFactors
    (presentation : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    {test : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (htest : Measurable test) :
    ∫⁻ final, test final ∂presentation.definition73RawAtomStateKernel epsilon state =
      ∫⁻ time, ∫⁻ phases,
        test (presentation.updateAllEdgePhaseTimeState state (phases, time))
          ∂definition73FluxVectorKernel (M.atomKind atom) epsilon
            (time, presentation.incomingPhasePair state.1)
          ∂definition73RadialTimeMeasure
            ((presentation.incomingPhasePair state.1).1.1 -
              (presentation.incomingPhasePair state.1).2.1)
            ((presentation.incomingPhasePair state.1).1.2 -
              (presentation.incomingPhasePair state.1).2.2) epsilon := by
  have hupdate : Measurable (fun output : Definition73LocalPhaseTimeOutput d ↦
      presentation.updateAllEdgePhaseTimeState state output) :=
    presentation.measurable_updateAllEdgePhaseTimeState.comp
      (measurable_const.prodMk measurable_id)
  rw [presentation.definition73RawAtomStateKernel_apply,
    lintegral_map htest hupdate,
    presentation.definition73RawAtomPhaseTimeKernel_apply]
  exact lintegral_definition73PhaseTimeRegularContactKernel_eq_iterated
    (M.atomKind atom) epsilon (presentation.incomingPhasePair state.1)
    (htest.comp hupdate)

/-- Appending one actual atom step integrates its exact local factors
against the actual prefix measure. Its incoming phases depend on the same
intermediate state, including every retained shared-edge identity. -/
theorem lintegral_definition73ForwardKernelComposition_append_rawAtom_eq_localFactors
    (presentation : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ)
    (steps : List (Kernel (Definition73AllEdgeRealAssociatedVariables d M)
      (Definition73AllEdgeRealAssociatedVariables d M)))
    (initial : Definition73AllEdgeRealAssociatedVariables d M)
    {test : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (htest : Measurable test) :
    ∫⁻ final, test final ∂definition73ForwardKernelComposition
        (steps ++ [presentation.definition73RawAtomStateKernel epsilon]) initial =
      ∫⁻ middle, ∫⁻ time, ∫⁻ phases,
        test (presentation.updateAllEdgePhaseTimeState middle (phases, time))
          ∂definition73FluxVectorKernel (M.atomKind atom) epsilon
            (time, presentation.incomingPhasePair middle.1)
          ∂definition73RadialTimeMeasure
            ((presentation.incomingPhasePair middle.1).1.1 -
              (presentation.incomingPhasePair middle.1).2.1)
            ((presentation.incomingPhasePair middle.1).1.2 -
              (presentation.incomingPhasePair middle.1).2.2) epsilon
          ∂definition73ForwardKernelComposition steps initial := by
  rw [lintegral_definition73ForwardKernelComposition_append_singleton
    steps (presentation.definition73RawAtomStateKernel epsilon) initial htest]
  apply lintegral_congr
  intro middle
  exact presentation.lintegral_definition73RawAtomStateKernel_eq_localFactors
    epsilon middle htest

end RawIncidence.Definition73AtomBranchPresentation

end

end Boltzmann.Molecule
