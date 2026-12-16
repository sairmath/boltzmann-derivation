module

public import Boltzmann.Molecule.Definition93OutgoingTwoAtomBottomCarriers
public import Boltzmann.Molecule.Definition73FixedPhaseFiber

/-!
# Original ALL-fixed volume and the actual retained-bottom source

Locked arXiv:2408.07818v3, Definition 7.3
and Proposition 9.3(1), printed pages 64--65 and 78--79.

The literal original fixed-end shape F.bottom0/G.bottom1 makes EVERY
original fixed end a bottom end. The ALL-fixed and fixed-bottom phase
carriers therefore differ only by their nested subtype proofs. Their
measurable chart keeps the same raw edge labels and preserves native
finite-product volume with scalar one.

The final theorem transports the existing actual joint-test disintegration
to the original ALL-fixed volume. Its arbitrary joint test retains both
the supplied original fixed tuple and the complete original raw state;
it need not factor. No independent-volume, source-law, finite-mass or
integrability premise is assumed. Neither no-empty, exhaustive two-atom,
unique-bond, atom-kind nor positive-radius assumptions are needed here.
This is the actual regular retained-bottom construction, not a physical
Delta identification or an assertion about other fixed orientations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOriginalFixedBottomVolume

open Classical MeasureTheory
open RetainedFixedBottomDisintegration OutgoingTwoAtomBottomCarriers
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

variable (data : MoleculeData) (F G : data.incidence.Atom)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (fixed_shape : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges ↔
      edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)

private def fixedBottomEdgeEquiv :
    FixedBottomEdge data.incidence ≃ Definition73FixedEdge data.incidence where
  toFun edge := ⟨edge.val.val, edge.property⟩
  invFun edge := ⟨⟨edge.val,
    fixedEnd_isBottomEnd data F G presentations fixed_shape edge.val edge.property⟩,
    edge.property⟩
  left_inv edge := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv edge := by
    apply Subtype.ext
    rfl

/-- Restrict the ORIGINAL ALL-fixed tuple to the same literal fixed-bottom
labels. The inverse inserts no new phase value and drops no fixed edge. -/
def fixedBottomChart (d : ℕ) :
    Definition73FixedPhaseConfiguration d data.incidence ≃ᵐ
      FixedBottomPhase d data.incidence :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : Definition73FixedEdge data.incidence => PhasePoint d)
    (fixedBottomEdgeEquiv data F G presentations fixed_shape)).symm

/-- The chart is the exact original edge reader, not a relabelled endpoint. -/
theorem fixedBottomChart_apply (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (edge : FixedBottomEdge data.incidence) :
    fixedBottomChart data F G presentations fixed_shape d fixed edge =
      fixed ⟨edge.val.val, edge.property⟩ := rfl

/-- The two original parameter carriers have identical native volume,
with no scalar or probability normalization. -/
theorem measurePreserving_fixedBottomChart (d : ℕ) :
    MeasurePreserving (fixedBottomChart data F G presentations fixed_shape d)
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
      (volume : Measure (FixedBottomPhase d data.incidence)) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  exact (volume_measurePreserving_piCongrLeft
    (fun _ : Definition73FixedEdge data.incidence => PhasePoint d)
    (fixedBottomEdgeEquiv data F G presentations fixed_shape)).symm
      (MeasurableEquiv.piCongrLeft
        (fun _ : Definition73FixedEdge data.incidence => PhasePoint d)
        (fixedBottomEdgeEquiv data F G presentations fixed_shape))

/-- Arbitrary original-boundary/state tests disintegrate over the native
ALL-fixed volume through the actual retained-bottom kernel. The supplied
boundary remains an argument of the SAME joint test, without factorization. -/
theorem lintegral_joint_allFixed_retainedBottom_test
    {d : ℕ} (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed) (epsilon : ℝ)
    {Q : Definition73FixedPhaseConfiguration d data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q (definition73RestrictFixedPhase d data.incidence state.1, state)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
        ∫⁻ state, Q (fixed, state)
          ∂retainedFixedBottomKernel schedule presentations epsilon
            (fixedBottomChart data F G presentations fixed_shape d fixed)
        ∂volume := by
  let chart := fixedBottomChart data F G presentations fixed_shape d
  let test : FixedBottomPhase d data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ :=
    fun pair => Q (chart.symm pair.1, pair.2)
  have htest : Measurable test :=
    hQ.comp ((chart.symm.measurable.comp measurable_fst).prodMk measurable_snd)
  have reader (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      chart.symm (fixedBottomReader state) =
        definition73RestrictFixedPhase d data.incidence state.1 := by
    apply chart.injective
    rw [chart.apply_symm_apply]
    rfl
  calc
    _ = ∫⁻ state, test (fixedBottomReader state, state)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
      apply lintegral_congr
      intro state
      change Q (definition73RestrictFixedPhase d data.incidence state.1, state) =
        Q (chart.symm (fixedBottomReader state), state)
      rw [reader state]
    _ = ∫⁻ fixed : FixedBottomPhase d data.incidence,
        ∫⁻ state, test (fixed, state)
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed
        ∂volume :=
      lintegral_joint_retainedFixedBottom_test schedule hpath presentations epsilon htest
    _ = ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
        ∫⁻ state, test (chart fixed, state)
          ∂retainedFixedBottomKernel schedule presentations epsilon (chart fixed)
        ∂volume :=
      MeasurePreserving.lintegral_map_equiv
        (fun fixed : FixedBottomPhase d data.incidence => ∫⁻ state, test (fixed, state)
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed)
        chart (measurePreserving_fixedBottomChart data F G presentations fixed_shape d)
    _ = _ := by
      apply lintegral_congr
      intro fixed
      apply lintegral_congr
      intro state
      change Q (chart.symm (chart fixed), state) = Q (fixed, state)
      rw [chart.symm_apply_apply]

end

end Boltzmann.Molecule.OutgoingOriginalFixedBottomVolume
