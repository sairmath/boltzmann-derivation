module

public import Boltzmann.Molecule.ActualSingleFixedComponentPresentation
public import Boltzmann.Molecule.ActualSingleFixedNativeChart

/-!
# An actual native ALL-fixed joint kernel for a whole-{3} component


Locked Definition 8.11(2) and Proposition 9.1(2), printed pages 71 and
75--77. The literal whole-{3} predicate on the SAME canonical complete
component supplies its sole atom, original fixed port and a genuine
presentation family. Its fixed side and complete end carriers are derived,
not given. The family is chosen before dimension, epsilon and any test.

On the derived original side, pull back the existing actual retained-side
kernel through the literal scalar-one ALL-fixed chart. This is a measurable
kernel before a test is chosen. The existing original joint law then gives
the SAME arbitrary measurable nonnegative ALL-fixed/raw-state test identity,
with every original fixed label and signed clock retained. Infinite tests
and infinite source mass are allowed.

No atom count, fixed port, side, family, end carrier, no-empty, fullness,
source identity, integrability or kind premise is supplied. The source
component restriction leaves unselected components, including isolated
empty edges, untouched. Positive dimension and epsilon are retained at
this common endpoint because the top joint law needs them. This theorem
does not identify conditional kernels uniquely at every fixed tuple,
assert a physical Delta formula, or add an angular or norm estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSingleFixedComponentJointKernel

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

/-- Genuine whole-{3} component data supplies an actual measurable kernel
over native ALL-fixed volume, with its unchanged complete joint-test law. -/
theorem exists_actual_joint_kernel
    (sourceData : MoleculeData) (wellFormed : sourceData.WellFormed)
    (component : sourceData.incidence.MoleculeComponent)
    (schedule :
      (componentRestrictionData sourceData wellFormed {component}).incidence.Definition73AtomLinearization)
    (shape : (componentRestrictionData sourceData wellFormed {component}).incidence.PieceIsThree
      Finset.univ Finset.univ) :
    let target := componentRestrictionData sourceData wellFormed {component}
    ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
        ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
          (Definition73AllEdgeRealAssociatedVariables d target.incidence),
          ∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
              Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
            Measurable T →
              (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                  ∫⁻ state, T (fixed, state) ∂source fixed ∂volume := by
  let target := componentRestrictionData sourceData wellFormed {component}
  let hpath : target.incidence.LinePathWellFormed :=
    (ComponentRestrictionConstruction.canonicalRestrictionWellFormed
      wellFormed {component}).linePathWellFormed
  obtain ⟨one, _port, presentations, _atAtom, _fixedForm, _uniqueFixed,
      sides, _bottom_shape, _top_shape⟩ :=
    ActualSingleFixedComponentPresentation.exists_original_single_fixed_family_and_carriers
      sourceData wellFormed component schedule shape
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  refine ⟨presentations, ?_⟩
  intro d hd epsilon he
  rcases sides with ⟨_side, _portRead, fixed_shape⟩ | ⟨_side, _portRead, fixed_shape⟩
  · let chart := ActualSingleFixedNativeChart.fixedTopChart
      atom presentations fixed_shape d
    refine ⟨(retainedFixedTopKernel (d := d) schedule hpath presentations epsilon).comap
      chart chart.measurable, ?_⟩
    intro T hT
    exact ActualSingleFixedNativeChart.lintegral_joint_allFixed_retainedTop_test
      atom presentations fixed_shape schedule hpath hd he hT
  · let chart := ActualSingleFixedNativeChart.fixedBottomChart
      atom presentations fixed_shape d
    refine ⟨(retainedFixedBottomKernel (d := d) schedule presentations epsilon).comap
      chart chart.measurable, ?_⟩
    intro T hT
    exact ActualSingleFixedNativeChart.lintegral_joint_allFixed_retainedBottom_test
      atom presentations fixed_shape schedule hpath epsilon hT

end

end Boltzmann.Molecule.ActualSingleFixedComponentJointKernel
