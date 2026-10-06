module

public import Boltzmann.Molecule.Definition73BackwardPrefixContactSupport
public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration

/-!
# Every actual backward and fixed-top raw fiber has original contact support

Finite backward-prefix support is transported through the actual terminal
history chart to ALL original atom contact sets. The true fixed-top kernel
then integrates only the literal complementary top volume. Thus each
supplied fixed-top tuple has simultaneous original contact support within
its own constructed fiber, not by restriction of a native-volume AE claim.

All original phase and atom-time coordinates remain; zero and infinite
masses are not normalized. Positive radius is used for C reversal; no
positive-dimension assumption is required. This supplies the regularity
premise for actual source-to-cut consumers at fixed TOP parameters.
Mixed fixed-bottom/top conditioning and unrestricted Delta remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FixedTopContactSupport

open Classical MeasureTheory ProbabilityTheory
open RegularJointBackwardAssembly BackwardPrefixJoint
open BackwardPrefixContactSupport RetainedFixedTopDisintegration
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem measurableSet_allContact
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      ∀ atom : M.Atom, state ∈
        (presentations atom).definition73RegularContactStateSet epsilon} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun atom =>
    (presentations atom).measurableSet_definition73RegularContactStateSet epsilon

/-- At EVERY supplied complete original top tuple, the actual backward raw
fiber satisfies all original atom contact equations simultaneously. -/
theorem backwardRegularStateKernel_ae_contact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon)
    (top : Definition73LinePhaseConfiguration d M) :
    ∀ᵐ state ∂backwardRegularStateKernel schedule hpath presentations epsilon top,
      ∀ atom : M.Atom, state ∈
        (presentations atom).definition73RegularContactStateSet epsilon := by
  rw [backwardRegularStateKernel_apply]
  apply (ae_map_iff
    (terminalStateMeasurableEquiv schedule hpath presentations).measurable.aemeasurable
    (measurableSet_allContact presentations epsilon)).mpr
  filter_upwards [backwardPrefixKernel_ae_contact
    schedule hpath presentations he M.atomCount le_rfl top] with history hhistory
  exact terminalState_mem_regularContactStateSet_of_prefixContact
    schedule hpath presentations epsilon history hhistory

/-- For EACH supplied simultaneous literal fixed-top tuple, the genuinely
constructed partial kernel satisfies every original contact set. No outer
fixed-top exceptional set or new regularity premise is introduced. -/
theorem retainedFixedTopKernel_ae_contact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedTopPhase d M) :
    ∀ᵐ state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed,
      ∀ atom : M.Atom, state ∈
        (presentations atom).definition73RegularContactStateSet epsilon := by
  rw [ae_iff]
  have hbad : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      ¬ ∀ atom : M.Atom, state ∈
        (presentations atom).definition73RegularContactStateSet epsilon} :=
    (measurableSet_allContact presentations epsilon).compl
  rw [retainedFixedTopKernel_apply schedule hpath presentations epsilon fixed hbad]
  apply lintegral_eq_zero_of_ae_eq_zero
  exact Filter.Eventually.of_forall fun other =>
    ae_iff.mp (backwardRegularStateKernel_ae_contact schedule hpath presentations he
      ((topSplit hpath).symm (fixed, other)))

end

end Boltzmann.Molecule.FixedTopContactSupport
