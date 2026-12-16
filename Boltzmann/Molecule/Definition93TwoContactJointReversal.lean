module

public import Boltzmann.Molecule.Definition73FixedTopSlotSurface
public import Boltzmann.Molecule.ActualCollisionForwardNullImage

/-!
# Complete two-contact reversal for the reflected cross-bottom configuration


Locked arXiv:2408.07818v3, Proposition 9.3(2), printed pages 79--82:
the three cases are listed up to symmetry before (9.30). This file proves
only the exact native paired-contact symmetry underlying that reduction.
Both whole contact joints remain in the same arbitrary measurable test,
including infinity. The old 11 bond becomes the new 00 bond after reversal,
role exchange and simultaneous exchange of both branches at both contacts.

The original clocks are literally (-newG.time, -newF.time). In particular
no positive clock window is substituted for a reflected window. Both local
joint reversals are applied only after ordinary volume on their whole pair
has been exposed by Tonelli. No ambient almost-everywhere identity is
restricted to a prescribed shared phase. Original graph/presentation/raw
decoder and fixed-boundary transport remain separate consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TwoContactJointReversal

open MeasureTheory ProbabilityTheory CollisionJointReversal FixedTopContactSurface
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Reverse signed time and velocities, exchange bottom and top, and swap
both ordered branches. The zero-time positions are retained. -/
def reverseSwapJoint {d : ℕ} (j : ContactJoint d) : ContactJoint d :=
  (-j.1, (Prod.swap (reversePair j.2.2), Prod.swap (reversePair j.2.1)))

private theorem measurable_kernel_integral
    {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (κ : Kernel B C) [IsSFiniteKernel κ] {input : A → B} (hi : Measurable input)
    {T : A × C → ℝ≥0∞} (hT : Measurable T) :
    Measurable (fun a => ∫⁻ o, T (a, o) ∂κ (input a)) := by
  have h := hT.lintegral_kernel_prod_right' (κ := κ.comap input hi)
  simpa only [Kernel.comap_apply] using h

private theorem lintegral_two_reverse_eq_two_forward
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : ContactJoint d × ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ c : PhasePoint d, ∫⁻ topF : PhasePoint d × PhasePoint d,
      ∫⁻ f : ℝ × (PhasePoint d × PhasePoint d),
        ∫⁻ g : ℝ × (PhasePoint d × PhasePoint d),
          Q ((f.1, (f.2, topF)), (g.1, (g.2, (c, f.2.2))))
          ∂reverseContactKernel d epsilon (c, f.2.2)
        ∂reverseContactKernel d epsilon topF) =
      ∫⁻ u : PhasePoint d, ∫⁻ bottomG : PhasePoint d × PhasePoint d,
        ∫⁻ g : ℝ × (PhasePoint d × PhasePoint d),
          ∫⁻ f : ℝ × (PhasePoint d × PhasePoint d),
            Q ((f.1, ((u, g.2.2), f.2)), (g.1, (bottomG, g.2)))
            ∂definition73RegularContactKernel d .C (epsilon, (u, g.2.2))
          ∂definition73RegularContactKernel d .C (epsilon, bottomG) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : IsSFiniteKernel (reverseContactKernel d epsilon) :=
    isSFiniteKernel_reverseContactKernel d epsilon
  letI : IsSFiniteKernel (definition73RegularContactKernel d .C) :=
    isSFiniteKernel_definition73RegularContactKernel d .C
  let K : Kernel (PhasePoint d × PhasePoint d) (ℝ × (PhasePoint d × PhasePoint d)) :=
    (definition73RegularContactKernel d .C).comap
      (fun p => (epsilon, p)) (measurable_const.prodMk measurable_id)
  let H : PhasePoint d × ContactJoint d → ℝ≥0∞ := fun p =>
    ∫⁻ g, Q (p.2, (g.1, (g.2, (p.1, p.2.2.1.2))))
      ∂reverseContactKernel d epsilon (p.1, p.2.2.1.2)
  have hH : Measurable H := by
    exact measurable_kernel_integral (reverseContactKernel d epsilon)
      (input := fun p : PhasePoint d × ContactJoint d => (p.1, p.2.2.1.2))
      (T := fun p => Q (p.1.2, (p.2.1, (p.2.2, (p.1.1, p.1.2.2.1.2)))))
      (by fun_prop) (hQ.comp (by fun_prop))
  let F : PhasePoint d × (PhasePoint d × PhasePoint d) → ℝ≥0∞ := fun p =>
    ∫⁻ f, H (p.1, (f.1, (p.2, f.2))) ∂K p.2
  have hF : Measurable F := by
    exact measurable_kernel_integral K
      (input := fun p : PhasePoint d × (PhasePoint d × PhasePoint d) => p.2)
      (T := fun p => H (p.1.1, (p.2.1, (p.1.2, p.2.2))))
      measurable_snd (hH.comp (by fun_prop))
  let G : PhasePoint d × ContactJoint d → ℝ≥0∞ := fun p =>
    ∫⁻ f, Q ((f.1, ((p.1, p.2.2.2.2), f.2)), p.2)
      ∂K (p.1, p.2.2.2.2)
  have hG : Measurable G := by
    exact measurable_kernel_integral K
      (input := fun p : PhasePoint d × ContactJoint d => (p.1, p.2.2.2.2))
      (T := fun p => Q ((p.2.1, ((p.1.1, p.1.2.2.2.2), p.2.2)), p.1.2))
      (by fun_prop) (hQ.comp (by fun_prop))
  have hFlat : Measurable (fun p : (PhasePoint d × PhasePoint d) × PhasePoint d =>
      F (p.1.1, (p.1.2, p.2))) := hF.comp (by fun_prop)
  calc
    _ = ∫⁻ c : PhasePoint d, ∫⁻ bottomF : PhasePoint d × PhasePoint d,
        F (c, bottomF) := by
      apply lintegral_congr
      intro c
      have sectionH : Measurable (fun j : ContactJoint d => H (c, j)) :=
        hH.comp (measurable_const.prodMk measurable_id)
      exact (lintegral_collisionRegularContact_eq_reverseContactKernel hd he sectionH).symm
    _ = ∫⁻ c : PhasePoint d, ∫⁻ u : PhasePoint d, ∫⁻ v : PhasePoint d,
        F (c, (u, v)) := by
      apply lintegral_congr
      intro c
      exact lintegral_prod _
        (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable
    _ = ∫⁻ u : PhasePoint d, ∫⁻ c : PhasePoint d, ∫⁻ v : PhasePoint d,
        F (c, (u, v)) :=
      lintegral_lintegral_swap hFlat.lintegral_prod_right'.aemeasurable
    _ = ∫⁻ u : PhasePoint d, ∫⁻ topG : PhasePoint d × PhasePoint d,
        ∫⁻ g, G (u, (g.1, (g.2, topG)))
          ∂reverseContactKernel d epsilon topG := by
      apply lintegral_congr
      intro u
      have hProfile : Measurable (fun topG : PhasePoint d × PhasePoint d =>
          ∫⁻ g, G (u, (g.1, (g.2, topG)))
            ∂reverseContactKernel d epsilon topG) := by
        exact measurable_kernel_integral (reverseContactKernel d epsilon)
          (input := fun p : PhasePoint d × PhasePoint d => p)
          (T := fun p => G (u, (p.2.1, (p.2.2, p.1))))
          measurable_id (hG.comp (by fun_prop))
      calc
        _ = ∫⁻ c : PhasePoint d, ∫⁻ v : PhasePoint d,
            ∫⁻ g, G (u, (g.1, (g.2, (c, v))))
              ∂reverseContactKernel d epsilon (c, v) := by
          apply lintegral_congr
          intro c
          apply lintegral_congr
          intro v
          dsimp only [F, H, G]
          have coordinates : Measurable
              (fun p : (ℝ × (PhasePoint d × PhasePoint d)) ×
                  (ℝ × (PhasePoint d × PhasePoint d)) =>
                ((p.1.1, ((u, v), p.1.2)), (p.2.1, (p.2.2, (c, v))))) := by
            fun_prop
          exact lintegral_lintegral_swap (hQ.comp coordinates).aemeasurable
        _ = _ := (lintegral_prod _ hProfile.aemeasurable).symm
    _ = _ := by
      apply lintegral_congr
      intro u
      have sectionG : Measurable (fun j : ContactJoint d => G (u, j)) :=
        hG.comp (measurable_const.prodMk measurable_id)
      exact (lintegral_collisionRegularContact_eq_reverseContactKernel hd he sectionG).symm

private def reverseSwapOutput {d : ℕ} (o : ℝ × (PhasePoint d × PhasePoint d)) :
    ℝ × (PhasePoint d × PhasePoint d) := (-o.1, Prod.swap (reversePair o.2))

private theorem lintegral_forward_eq_reverse_swap
    {d : ℕ} (epsilon : ℝ) (z : PhasePoint d × PhasePoint d)
    {H : (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ o, H o ∂definition73RegularContactKernel d .C (epsilon, z)) =
      ∫⁻ o, H (reverseSwapOutput o)
        ∂reverseContactKernel d epsilon (Prod.swap (reversePair z)) := by
  have hS : Measurable (reverseSwapOutput (d := d)) := by
    unfold reverseSwapOutput reversePair
    fun_prop
  rw [reverseContactKernel_apply]
  have reversed : reversePair (Prod.swap (reversePair z)) = Prod.swap z := by
    simp only [reversePair, Prod.swap, neg_neg, Prod.mk.eta]
  rw [reversed, definition73RegularContactKernel_branchSwap]
  symm
  calc
    _ = ∫⁻ o, H (reverseSwapOutput (reverseOutput o))
        ∂Measure.map (definition73LocalTimePhaseBranchSwap d)
          (definition73RegularContactKernel d .C (epsilon, z)) :=
      lintegral_map (f := fun o => H (reverseSwapOutput o))
        (hH.comp hS) measurable_reverseOutput
    _ = ∫⁻ o, H (reverseSwapOutput (reverseOutput
        (definition73LocalTimePhaseBranchSwap d o)))
        ∂definition73RegularContactKernel d .C (epsilon, z) :=
      lintegral_map (f := fun o => H (reverseSwapOutput (reverseOutput o)))
        ((hH.comp hS).comp measurable_reverseOutput)
        (definition73LocalTimePhaseBranchSwap d).measurable
    _ = _ := by
      apply lintegral_congr
      intro o
      congr 1
      simp only [reverseSwapOutput, reverseOutput, reversePair,
        definition73LocalTimePhaseBranchSwap_apply, Prod.swap, neg_neg, Prod.mk.eta]

/-- Exact 11-to-00 paired-contact reversal. The complementary phase is
integrated first merely to keep the whole native pair visible at each
reversal. Every original contact coordinate is read from the two reversed
joints, and the dependent new second anchor is the actual first bottom-first
phase. Only positive dimension/radius and measurability of the full test are
required; neither integrability nor finite mass is assumed. -/
theorem lintegral_two_reverse_contacts_eq_reversed_serial
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : ContactJoint d × ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ c : PhasePoint d, ∫⁻ topF : PhasePoint d × PhasePoint d,
      ∫⁻ f : ℝ × (PhasePoint d × PhasePoint d),
        ∫⁻ g : ℝ × (PhasePoint d × PhasePoint d),
          Q ((f.1, (f.2, topF)), (g.1, (g.2, (c, f.2.2))))
          ∂reverseContactKernel d epsilon (c, f.2.2)
        ∂reverseContactKernel d epsilon topF) =
      ∫⁻ c : PhasePoint d, ∫⁻ topF : PhasePoint d × PhasePoint d,
        ∫⁻ f : ℝ × (PhasePoint d × PhasePoint d),
          ∫⁻ g : ℝ × (PhasePoint d × PhasePoint d),
            Q (reverseSwapJoint (g.1, (g.2, (f.2.1, c))),
              reverseSwapJoint (f.1, (f.2, topF)))
            ∂reverseContactKernel d epsilon (f.2.1, c)
          ∂reverseContactKernel d epsilon topF := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  let phaseReverse : PhasePoint d ≃ᵐ PhasePoint d :=
    MeasurableEquiv.ofInvolutive (fun z => (z.1, -z.2))
      (by intro z; simp only [neg_neg, Prod.mk.eta]) (by fun_prop)
  have phaseMP : MeasurePreserving phaseReverse := by
    exact (MeasurePreserving.id (volume : Measure (Position d))).prod
      (Measure.measurePreserving_neg (volume : Measure (Velocity d)))
  let pairReverseSwap : (PhasePoint d × PhasePoint d) ≃ᵐ
      (PhasePoint d × PhasePoint d) :=
    (MeasurableEquiv.prodCongr phaseReverse phaseReverse).trans MeasurableEquiv.prodComm
  have pairMP : MeasurePreserving pairReverseSwap :=
    Measure.measurePreserving_swap.comp measurePreserving_definition73PhasePairTimeReversal
  letI : IsSFiniteKernel (definition73RegularContactKernel d .C) :=
    isSFiniteKernel_definition73RegularContactKernel d .C
  let K : Kernel (PhasePoint d × PhasePoint d) (ℝ × (PhasePoint d × PhasePoint d)) :=
    (definition73RegularContactKernel d .C).comap
      (fun p => (epsilon, p)) (measurable_const.prodMk measurable_id)
  rw [lintegral_two_reverse_eq_two_forward hd he hQ]
  rw [← phaseMP.lintegral_comp_emb phaseReverse.measurableEmbedding]
  apply lintegral_congr
  intro c
  rw [← pairMP.lintegral_comp_emb pairReverseSwap.measurableEmbedding]
  apply lintegral_congr
  intro topF
  let H : (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞ := fun g =>
    ∫⁻ f, Q ((f.1, ((phaseReverse c, g.2.2), f.2)),
      (g.1, (pairReverseSwap topF, g.2))) ∂K (phaseReverse c, g.2.2)
  have hH : Measurable H := by
    exact measurable_kernel_integral K
      (input := fun g : ℝ × (PhasePoint d × PhasePoint d) => (phaseReverse c, g.2.2))
      (T := fun p => Q ((p.2.1, ((phaseReverse c, p.1.2.2), p.2.2)),
        (p.1.1, (pairReverseSwap topF, p.1.2))))
      (by fun_prop) (hQ.comp (by fun_prop))
  change (∫⁻ g, H g ∂definition73RegularContactKernel d .C
      (epsilon, pairReverseSwap topF)) = _
  rw [lintegral_forward_eq_reverse_swap epsilon (pairReverseSwap topF) hH]
  have pairRead : Prod.swap (reversePair (pairReverseSwap topF)) = topF := by
    change Prod.swap (reversePair (Prod.swap (reversePair topF))) = topF
    simp only [reversePair, Prod.swap, neg_neg, Prod.mk.eta]
  rw [pairRead]
  apply lintegral_congr
  intro f
  dsimp only [H, K, Kernel.comap_apply]
  have innerMeasurable : Measurable (fun g : ℝ × (PhasePoint d × PhasePoint d) =>
      Q ((g.1, ((phaseReverse c, (reverseSwapOutput f).2.2), g.2)),
        ((reverseSwapOutput f).1, (pairReverseSwap topF, (reverseSwapOutput f).2)))) :=
    hQ.comp (by fun_prop)
  rw [lintegral_forward_eq_reverse_swap epsilon
    (phaseReverse c, (reverseSwapOutput f).2.2) innerMeasurable]
  have sharedRead : Prod.swap
      (reversePair (phaseReverse c, (reverseSwapOutput f).2.2)) = (f.2.1, c) := by
    change Prod.swap (reversePair ((c.1, -c.2),
      ((f.2.1).1, -(f.2.1).2))) = (f.2.1, c)
    simp only [reversePair, Prod.swap, neg_neg, Prod.mk.eta]
  rw [sharedRead]
  apply lintegral_congr
  intro g
  rfl

end

end Boltzmann.Molecule.TwoContactJointReversal
