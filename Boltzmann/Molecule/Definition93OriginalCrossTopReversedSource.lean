module

public import Boltzmann.Molecule.Definition93OriginalCrossTopJointPairSource
public import Boltzmann.Molecule.Definition93TwoContactJointReversal

/-!
# Exact reflected source law for the original cross-top component


Locked Proposition9.3(2), printed79--81: the cases are listed up to
symmetry. This is the complete original bond11 source transported into
the actual bond00 reverse-contact chain. The SAME whole-state test and
raw incidence are retained, including all fixed labels and signed clocks.
The auxiliary G presentation is genuinely swapped before every analytic
parameter; its two ordered pairs are restored inside the decoder.

Original F/G times are (-newG.time,-newF.time), not the new times.
No time-domain invariance, prescribed physical fiber or gain is asserted.
The exact equality holds for every measurable nonnegative extended test;
there is no global integrability or finite-source assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCrossTopReversedSource

open MeasureTheory ProbabilityTheory
open CollisionJointReversal FixedTopContactSurface FixedTopSlotSurface
open OpposedCCJointPairSource TwoContactJointReversal
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal

noncomputable section

/-- Exact source reflection, before any fixed-boundary integration or
analytic estimate. The full original observable is transported unchanged. -/
theorem exists_swapped_presentation_and_lintegral_joint_eq_reversed_serial
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 1 = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (hCF : data.incidence.atomKind F = .C) (hCG : data.incidence.atomKind G = .C) :
    ∃ swapped : data.incidence.Definition73AtomBranchPresentationFamily,
      (∀ atom : data.incidence.Atom, atom ≠ G → swapped atom = presentations atom) ∧
      SimultaneouslySwapped (presentations G) (swapped G) ∧
      (swapped F).bottomEdgeAtSlot 1 = bond ∧
      ∃ swappedSecondBond : (swapped G).topEdgeAtSlot 0 = bond,
        ∀ (d : ℕ) (_hd : 0 < d)
          (schedule : data.incidence.Definition73AtomLinearization)
          (epsilon : ℝ) (_he : 0 < epsilon)
          (T : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
          Measurable T →
          (∫⁻ state, T state
            ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
            ∫⁻ c : PhasePoint d, ∫⁻ topF : PhasePoint d × PhasePoint d,
              ∫⁻ f : ℝ × (PhasePoint d × PhasePoint d),
                ∫⁻ g : ℝ × (PhasePoint d × PhasePoint d),
                  T (terminalPairDecoder data wellFormed F G different exhaustive swapped
                    bond bondForm uniqueBond swappedSecondBond noEmpty schedule
                    (reverseSwapJoint (g.1, (g.2, (f.2.1, c))),
                      orientJoint 0 (reverseSwapJoint (f.1, (f.2, topF)))))
                  ∂reverseContactKernel d epsilon (f.2.1, c)
                ∂reverseContactKernel d epsilon topF
              ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))
            ∂(volume : Measure (PhasePoint d)) := by
  obtain ⟨swapped, sameAway, exchanged, firstRead, secondRead, sourceLaw⟩ :=
    OriginalCrossTopJointPairSource.exists_swapped_presentation_and_lintegral_joint_eq_two_reverse
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond noEmpty hCF hCG
  refine ⟨swapped, sameAway, exchanged, firstRead, secondRead, ?_⟩
  intro d hd schedule epsilon he T hT
  let decoded : ContactJoint d × ContactJoint d →
      Definition73AllEdgeRealAssociatedVariables d data.incidence := fun joints =>
    terminalPairDecoder data wellFormed F G different exhaustive swapped bond bondForm
      uniqueBond secondRead noEmpty schedule (joints.1, orientJoint 0 joints.2)
  have measurableDecoded : Measurable decoded :=
    (measurable_terminalPairDecoder data wellFormed F G different exhaustive swapped
      bond bondForm uniqueBond secondRead noEmpty schedule).comp
      (measurable_fst.prodMk ((measurable_orientJoint 0).comp measurable_snd))
  exact (sourceLaw d hd schedule epsilon he T hT).trans
    (lintegral_two_reverse_contacts_eq_reversed_serial hd he (hT.comp measurableDecoded))

end

end Boltzmann.Molecule.OriginalCrossTopReversedSource
