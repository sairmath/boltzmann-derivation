module

public import Boltzmann.Molecule.Definition93OriginalNonserialCCJointPairSource
public import Boltzmann.Molecule.Definition93OriginalFixedPortPresentation
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence
public import Boltzmann.Molecule.Definition73FixedTopSlotSurface

/-!
# Original cross-top C/C source with literal bond slots one/one


Locked Proposition 9.3(2), printed pages 80--81, the reflected Case 2.
A genuine simultaneous branch exchange at G converts the existing
slot1/slot0 source theorem to the original slot1/slot1 source. The SAME
raw incidence, schedule, complete test and signed clocks are retained.
The chosen presentation is independent of dimension, scale, schedule
and test. The original G.bottom1 is its bottom0, not a retagged edge.

Native product Tonelli puts the complementary G top phase before the
whole F top pair, as required by the two-contact joint reversal. That
reversal is not performed here: no reflected time-domain identity,
fixed-fiber measure, physical Delta or gain conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCrossTopJointPairSource

open MeasureTheory ProbabilityTheory
open CollisionJointReversal FixedTopContactSurface FixedTopSlotSurface
open OpposedCCJointPairSource
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal

noncomputable section

private theorem lintegral_top_triple_eq_cross_order
    {d : ℕ} (epsilon : ℝ)
    {Q : ContactJoint d × ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ phases : PhasePoint d × (PhasePoint d × PhasePoint d),
      ∫⁻ f : ℝ × (PhasePoint d × PhasePoint d),
        ∫⁻ g : ℝ × (PhasePoint d × PhasePoint d),
          Q ((f.1, (f.2, (phases.1, phases.2.1))),
            (g.1, (g.2, (f.2.2, phases.2.2))))
          ∂reverseContactKernel d epsilon (f.2.2, phases.2.2)
        ∂reverseContactKernel d epsilon (phases.1, phases.2.1)
      ∂((volume : Measure (PhasePoint d)).prod
        ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))))) =
      ∫⁻ c : PhasePoint d, ∫⁻ topF : PhasePoint d × PhasePoint d,
        ∫⁻ f : ℝ × (PhasePoint d × PhasePoint d),
          ∫⁻ g : ℝ × (PhasePoint d × PhasePoint d),
            Q ((f.1, (f.2, topF)), orientJoint 0 (g.1, (g.2, (c, f.2.2))))
            ∂reverseContactKernel d epsilon (c, f.2.2)
          ∂reverseContactKernel d epsilon topF
        ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))
      ∂(volume : Measure (PhasePoint d)) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : IsSFiniteKernel (reverseContactKernel d epsilon) :=
    isSFiniteKernel_reverseContactKernel d epsilon
  let firstKernel : Kernel ((PhasePoint d × PhasePoint d) × PhasePoint d)
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    (reverseContactKernel d epsilon).comap Prod.fst measurable_fst
  let secondKernel : Kernel
      (((PhasePoint d × PhasePoint d) × PhasePoint d) ×
        (ℝ × (PhasePoint d × PhasePoint d)))
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    (reverseContactKernel d epsilon).comap
      (fun p => (p.2.2.2, p.1.2)) (by fun_prop)
  have coordinates : Measurable
      (fun p : (((PhasePoint d × PhasePoint d) × PhasePoint d) ×
          (ℝ × (PhasePoint d × PhasePoint d))) ×
          (ℝ × (PhasePoint d × PhasePoint d)) =>
        ((p.1.2.1, (p.1.2.2, p.1.1.1)),
          (p.2.1, (p.2.2, (p.1.2.2.2, p.1.1.2))))) := by
    fun_prop
  have innerMeasurable := (hQ.comp coordinates).lintegral_kernel_prod_right'
    (κ := secondKernel)
  have integrated := innerMeasurable.lintegral_kernel_prod_right' (κ := firstKernel)
  let profile : ((PhasePoint d × PhasePoint d) × PhasePoint d) → ℝ≥0∞ := fun p =>
    ∫⁻ f : ℝ × (PhasePoint d × PhasePoint d),
      ∫⁻ g : ℝ × (PhasePoint d × PhasePoint d),
        Q ((f.1, (f.2, p.1)), (g.1, (g.2, (f.2.2, p.2))))
        ∂reverseContactKernel d epsilon (f.2.2, p.2)
      ∂reverseContactKernel d epsilon p.1
  have measurableProfile : Measurable profile := by
    simpa only [profile, firstKernel, secondKernel, Kernel.comap_apply,
      Function.comp_def] using integrated
  have assoc := measurePreserving_prodAssoc (volume : Measure (PhasePoint d))
    (volume : Measure (PhasePoint d)) (volume : Measure (PhasePoint d))
  calc
    _ = ∫⁻ p : (PhasePoint d × PhasePoint d) × PhasePoint d, profile p
        ∂(((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))).prod
          (volume : Measure (PhasePoint d))) := by
      exact (assoc.lintegral_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding
        (fun p : PhasePoint d × (PhasePoint d × PhasePoint d) =>
          profile ((p.1, p.2.1), p.2.2))).symm
    _ = ∫⁻ c : PhasePoint d, ∫⁻ topF : PhasePoint d × PhasePoint d,
        profile (topF, c)
        ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))
        ∂(volume : Measure (PhasePoint d)) :=
      lintegral_prod_symm' profile measurableProfile
    _ = _ := by
      apply lintegral_congr
      intro c
      apply lintegral_congr
      intro topF
      dsimp only [profile]
      apply lintegral_congr
      intro f
      have swap := reverseContactKernel_branchSwap epsilon (c, f.2.2)
      change reverseContactKernel d epsilon (f.2.2, c) = _ at swap
      have measurableTest : Measurable
          (fun g : ℝ × (PhasePoint d × PhasePoint d) =>
            Q ((f.1, (f.2, topF)), (g.1, (g.2, (f.2.2, c))))) :=
        hQ.comp (measurable_const.prodMk
          (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
      rw [swap, lintegral_map measurableTest
        (definition73LocalTimePhaseBranchSwap d).measurable]
      rfl

/-- The original bond11 source has its exact two-reverse-pair expansion.
Only G's auxiliary presentation is exchanged; its original pair is
restored inside the complete decoder. The choice precedes every analytic
parameter and arbitrary measurable whole-state test. -/
theorem exists_swapped_presentation_and_lintegral_joint_eq_two_reverse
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
                    ((f.1, (f.2, topF)),
                      orientJoint 0 (g.1, (g.2, (c, f.2.2)))))
                  ∂reverseContactKernel d epsilon (c, f.2.2)
                ∂reverseContactKernel d epsilon topF
              ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))
            ∂(volume : Measure (PhasePoint d)) := by
  classical
  have member := (data.incidence.mem_topPortsAt G _).mp (presentations G).topSecond_mem
  obtain ⟨replacement, anchored⟩ := OriginalFixedPortPresentation.exists_presentation_at_port
    data.incidence wellFormed.linePathWellFormed wellFormed.atomsHaveTwoBottomPorts
    G (presentations G).topSecond .top member.1 member.2 0
  have replacementFirst : replacement.topFirst = (presentations G).topSecond := anchored
  have exchanged : SimultaneouslySwapped (presentations G) replacement := by
    rcases direct_or_simultaneouslySwapped wellFormed.linePathWellFormed
        (presentations G) replacement with direct | crossed
    · exact False.elim ((presentations G).topFirst_ne_second
        (direct.2.2.1.trans replacementFirst))
    · exact crossed
  let swapped : data.incidence.Definition73AtomBranchPresentationFamily :=
    Function.update presentations G replacement
  have sameAway (atom : data.incidence.Atom) (hne : atom ≠ G) :
      swapped atom = presentations atom := by
    exact Function.update_of_ne hne replacement presentations
  have atG : swapped G = replacement := Function.update_self G replacement presentations
  have firstRead : (swapped F).bottomEdgeAtSlot 1 = bond := by
    rw [sameAway F different]
    exact firstBond
  have secondRead : (swapped G).topEdgeAtSlot 0 = bond := by
    rw [atG, topEdgeAtSlot_zero, replacementFirst]
    exact secondBond
  refine ⟨swapped, sameAway, ?_, firstRead, secondRead, ?_⟩
  · rw [atG]
    exact exchanged
  · intro d hd schedule epsilon he T hT
    have choice := schedule.definition73ScheduledRegularJointMeasure_eq_of_choices
      (d := d) schedule wellFormed.linePathWellFormed presentations swapped epsilon
    rw [choice]
    have source := OriginalNonserialCCJointPairSource.lintegral_joint_eq_three_top_two_reverse
      data wellFormed F G different exhaustive swapped bond bondForm uniqueBond firstRead
      secondRead noEmpty schedule hCF hCG hd he hT
    refine source.trans ?_
    exact lintegral_top_triple_eq_cross_order epsilon
      (hT.comp (measurable_terminalPairDecoder data wellFormed F G different exhaustive
        swapped bond bondForm uniqueBond secondRead noEmpty schedule))

end

end Boltzmann.Molecule.OriginalCrossTopJointPairSource
