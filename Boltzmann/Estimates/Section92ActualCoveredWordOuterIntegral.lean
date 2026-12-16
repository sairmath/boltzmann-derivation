module

public import Boltzmann.Estimates.Section92ActualCanonicalCThreeNativeEvent
public import Boltzmann.Estimates.Section92ActualWordVelocityImage
public import Boltzmann.Molecule.ActualMixedClockPartnerVolume

/-!
# Original end radii and the same complete word's outer integral

The actual Gaussian test keeps the original graph, payload and velocity
sector. An explicit end-radius indicator names a genuine piece of that
same test. Its nonzero original states supply P9.9's same selected velocity
image; the original projected clocks supply the time domain. One actual
uniform CPS coefficient precedes all angles. Empty selected sets and all
omitted clocks remain on their original carriers. This is an outer integral
producer; no sharp cost absorption, tail or complete two-family rate is
asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCoveredWordOuterIntegral

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MixedFixedRootComposition MixedFixedRootComposition.Reorder
open MixedFixedRootComposition.Reorder.Word ActualProfileCutTree
open ActualCutTreeFinalComponentOrder Section92ActualCanonicalCThreeNativeEvent
open ActualNormalThreeAngularChart Section92ActualCanonicalPrefixJoint
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

private def originalEndRadiusSector
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  {raw | ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(raw.1 edge.1).2‖ ≤ X edge}

private theorem measurableSet_originalEndRadiusSector
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) :
    MeasurableSet (originalEndRadiusSector (d := d) X) := by
  unfold originalEndRadiusSector
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro edge
  apply measurableSet_le _ measurable_const
  fun_prop

private def radiusSectorTest
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    ℝ≥0∞ :=
  if obs.2 ∈ originalEndRadiusSector X then
    Section92ActualCoveredWordSpeedGaussian.sectorSpeedGaussianTest
      p hd two f0 finite output leaf no33B choices orientations theta beta Bq alpha Cv obs
  else 0

private theorem radiusSectorTest_le
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    radiusSectorTest p hd two f0 finite output leaf no33B choices orientations
      theta beta Bq alpha Cv X obs ≤
        Section92ActualCoveredWordSpeedGaussian.sectorSpeedGaussianTest
          p hd two f0 finite output leaf no33B choices orientations theta beta Bq alpha Cv obs := by
  unfold radiusSectorTest
  split_ifs
  · exact le_rfl
  · exact bot_le

private theorem measurable_radiusSectorTest_joint
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (fun point : Angles (wordSpine output leaf no33B).2 d ×
        (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) =>
      radiusSectorTest p hd two f0 finite output leaf no33B choices orientations
        point.1 beta Bq alpha Cv X point.2) := by
  have base := Section92ActualCoveredWordSpeedGaussian.measurable_sector_speed_gaussian_joint
    p hd two f0 finite output leaf no33B choices orientations beta Bq alpha Cv
      q ell before highest
  exact base.ite ((measurableSet_originalEndRadiusSector X).preimage measurable_snd.snd)
    measurable_const

private theorem radius_pairing_le_sector
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    wordPairing output leaf no33B choices schedule input.presentations theta
      (radiusSectorTest p hd two f0 finite output leaf no33B choices orientations
        theta beta Bq alpha Cv X) ≤
      wordPairing output leaf no33B choices schedule input.presentations theta
        (Section92ActualCoveredWordSpeedGaussian.sectorSpeedGaussianTest
          p hd two f0 finite output leaf no33B choices orientations theta beta Bq alpha Cv) := by
  have tests := Section92ActualCoveredWordSpeedGaussian.measurable_sector_tests
    p hd two f0 finite output leaf no33B choices orientations theta beta Bq alpha Cv
      q ell before highest
  have radiusMeasurable : Measurable (radiusSectorTest p hd two f0 finite output leaf no33B
      choices orientations theta beta Bq alpha Cv X) :=
    tests.2.ite ((measurableSet_originalEndRadiusSector X).preimage measurable_snd)
      measurable_const
  exact wordPairing_mono output leaf no33B choices schedule input.presentations theta
    radiusMeasurable tests.2 (radiusSectorTest_le p hd two f0 finite output leaf no33B
      choices orientations theta beta Bq alpha Cv X)

private theorem radius_pairing_zero_of_test_zero
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (test : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence → ℝ≥0∞) (zero : test = fun _ => 0) :
    wordPairing output leaf no33B choices schedule input.presentations theta test = 0 := by
  rw [zero]
  have result := wordPairing_const_mul output leaf no33B choices schedule input.presentations
    theta (0 : ℝ≥0∞) (by simp) (W := fun _ => 1) measurable_const
  simpa only [zero_mul] using result

private theorem radius_pairing_zero_outside_Y
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (omega : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) → CollisionNormal d)
    (time : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) → ℝ)
    (velocity : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) → Velocity d)
    (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ)
    (name : Fin d × ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) ≃
      Fin (d * (selectedTerminalComponents (wordSpine output leaf no33B).2).card))
    (Y : Set (EuclideanSpace ℝ
      (Fin (d * (selectedTerminalComponents (wordSpine output leaf no33B).2).card))))
    (includes : ∀ (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence),
      (parameterProjection (wordSpine output leaf no33B).2 d
        ((terminalCoordinates (wordSpine output leaf no33B).2 d).symm
          (fun terminal => (time terminal, (omega terminal, velocity terminal)))), raw) ∈
          wordReadbackGraph output leaf no33B choices orientations input.presentations →
      (∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(raw.1 edge.1).2‖ ≤ X edge) →
      (∀ edge, ‖(raw.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv) →
      WithLp.toLp 2 (fun i => velocity (name.symm i).2 (name.symm i).1) ∈ Y)
    (outside : WithLp.toLp 2
      (fun i => velocity (name.symm i).2 (name.symm i).1) ∉ Y) :
    let theta := (terminalCoordinates (wordSpine output leaf no33B).2 d).symm
      (fun terminal => (time terminal, (omega terminal, velocity terminal)))
    wordPairing output leaf no33B choices schedule input.presentations theta
      (radiusSectorTest p hd two f0 finite output leaf no33B choices orientations
        theta beta Bq alpha Cv X) = 0 := by
  intro theta
  apply radius_pairing_zero_of_test_zero
  funext obs
  unfold radiusSectorTest
  split_ifs with endBound
  · unfold Section92ActualCoveredWordSpeedGaussian.sectorSpeedGaussianTest
    split_ifs with paid
    · exact False.elim (outside (includes obs.2 paid.1 endBound paid.2.1.2))
    · rfl
  · rfl


private theorem measurePreserving_wordPartnerCoordinates
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (name : Fin d × ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) ≃
      Fin (d * (selectedTerminalComponents (wordSpine output leaf no33B).2).card)) :
    MeasurePreserving
      (fun velocity : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) → Velocity d =>
        WithLp.toLp 2 (fun i => velocity (name.symm i).2 (name.symm i).1)) volume volume := by
  let I := ↥(selectedTerminalComponents (wordSpine output leaf no33B).2)
  let scalarName : I × Fin d ≃
      Fin (d * (selectedTerminalComponents (wordSpine output leaf no33B).2).card) :=
    (Equiv.prodComm I (Fin d)).trans name
  have scalarize : MeasurePreserving
      (fun velocity : I → Velocity d => fun terminal => WithLp.ofLp (velocity terminal))
      volume volume :=
    volume_preserving_pi (fun _ : I => PiLp.volume_preserving_ofLp (Fin d))
  have flatten := (ActualMixedClockPartnerVolume.volume_preserving_finite_uncurry I (Fin d)).comp scalarize
  have permute := volume_measurePreserving_piCongrLeft
    (fun _ : Fin (d * (selectedTerminalComponents (wordSpine output leaf no33B).2).card) => ℝ)
      scalarName
  have assembled := (PiLp.volume_preserving_toLp
    (Fin (d * (selectedTerminalComponents (wordSpine output leaf no33B).2).card))).comp
      (permute.comp flatten)
  convert! assembled using 1
  funext velocity
  apply congrArg (WithLp.toLp 2)
  funext i
  simp [Function.comp_def, scalarName, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft, Equiv.piCongrLeft']
  rfl

private theorem actual_word_end_radius_outer_of_sector_bound
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (beta Bq : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (large : 3 ≤ |Real.log p.epsilon|)
    (threshold : (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ |Real.log p.epsilon|)
    (C : ℝ≥0∞)
    (bound : ∀ (choices : Choices (wordSpine output leaf no33B).2)
      (orientations : Orientations (wordSpine output leaf no33B).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : Angles (wordSpine output leaf no33B).2 d),
      wordPairing output leaf no33B choices schedule input.presentations theta
        (Section92ActualCoveredWordSpeedGaussian.sectorSpeedGaussianTest
          p hd two f0 finite output leaf no33B choices orientations theta beta Bq alpha Cv) ≤ C) :
      ∀ (choices : Choices (wordSpine output leaf no33B).2)
        (orientations : Orientations (wordSpine output leaf no33B).2),
        IncomingWitness (wordSpine output leaf no33B).2 choices orientations →
        ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
          (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
          (∫⁻ theta, wordPairing output leaf no33B choices schedule input.presentations theta
            (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
                ‖(obs.2.1 edge.1).2‖ ≤ X edge then
              Section92ActualCoveredWordSpeedGaussian.sectorSpeedGaussianTest
                p hd two f0 finite output leaf no33B choices orientations
                  theta beta Bq alpha Cv obs else 0)
            ∂selectedAngleMeasure (wordSpine output leaf no33B).2 d) ≤
          C * ENNReal.ofReal
            (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ source.molecule.data.incidence.atomCount *
              |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                ((Finset.univ \ selectedTerminalComponents (wordSpine output leaf no33B).2).card : ℝ)) *
              ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) *
            volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
              (Finset.univ \ sourceSelectedAtoms output leaf no33B)) *
            (Measure.pi (fun _ : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) =>
              collisionSphereMeasure d)) Set.univ := by
  intro choices orientations incoming schedule X one
  let selected := selectedTerminalComponents (wordSpine output leaf no33B).2
  let name : Fin d × ↥selected ≃ Fin (d * selected.card) :=
    (Fintype.equivFin (Fin d × ↥selected)).trans
      (finCongr (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]))
  let F := fun theta => wordPairing output leaf no33B choices schedule input.presentations theta
    (fun obs => radiusSectorTest p hd two f0 finite output leaf no33B choices orientations
      theta beta Bq alpha Cv X obs)
  have FMeasurable : Measurable F := measurable_wordPairing output leaf no33B choices schedule
    input.presentations (measurable_radiusSectorTest_joint p hd two f0 finite output leaf no33B
      choices orientations beta Bq alpha Cv X q ell before highest)
  let named := fun slots : ↥selected → AngularVariables d =>
    F ((terminalCoordinates (wordSpine output leaf no33B).2 d).symm slots)
  have namedMeasurable : Measurable named :=
    FMeasurable.comp (terminalCoordinates (wordSpine output leaf no33B).2 d).symm.measurable
  let Ybound := ENNReal.ofReal
    (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ source.molecule.data.incidence.atomCount *
      |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
        ((Finset.univ \ selected).card : ℝ)) *
      ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d)
  have testEquality (theta : Angles (wordSpine output leaf no33B).2 d) :
      radiusSectorTest p hd two f0 finite output leaf no33B choices orientations
        theta beta Bq alpha Cv X =
      fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
          ‖(obs.2.1 edge.1).2‖ ≤ X edge then
        Section92ActualCoveredWordSpeedGaussian.sectorSpeedGaussianTest
          p hd two f0 finite output leaf no33B choices orientations theta beta Bq alpha Cv obs
      else 0 := by
    funext obs
    by_cases inside : ∀ edge : ↥source.molecule.data.incidence.endEdges,
        ‖(obs.2.1 edge.1).2‖ ≤ X edge
    · simp only [radiusSectorTest, originalEndRadiusSector, Set.mem_ofPred_eq, inside]
    · simp only [radiusSectorTest, originalEndRadiusSector, Set.mem_ofPred_eq, inside, ite_false]
  suffices normalized :
      (∫⁻ theta, F theta ∂selectedAngleMeasure (wordSpine output leaf no33B).2 d) ≤
        C * Ybound * volume (ActualProjectedClockDomain.projectedDomain
          source.molecule.data.layers input.tau (Finset.univ \ sourceSelectedAtoms output leaf no33B)) *
          (Measure.pi (fun _ : ↥selected => collisionSphereMeasure d)) Set.univ by
    simpa only [F, testEquality, Ybound, selected] using normalized
  rw [lintegral_selectedAngleMeasure_eq_terminal (wordSpine output leaf no33B).2 d F]
  change (∫⁻ slots, named slots ∂Measure.pi (fun _ : ↥selected => angularMeasure d)) ≤ _
  rw [lintegral_pi_angularMeasure ↥selected d named namedMeasurable]
  let timeMeasure := Measure.pi (fun _ : ↥selected => (volume : Measure ℝ))
  let partnerMeasure := Measure.pi (fun _ : ↥selected => (volume : Measure (Velocity d)))
  let clockDomain := {time : ↥selected → ℝ | wordSelectedClocks output leaf no33B time ∈
    ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
      (Finset.univ \ sourceSelectedAtoms output leaf no33B)}
  have measurableClocks : MeasurableSet clockDomain :=
    (ActualProjectedClockDomain.measurableSet_projectedDomain source.molecule.data.layers
      input.tau (Finset.univ \ sourceSelectedAtoms output leaf no33B)).preimage
        (measurePreserving_wordSelectedClocks p output leaf no33B).measurable
  have clockVolume : timeMeasure clockDomain =
      volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
        (Finset.univ \ sourceSelectedAtoms output leaf no33B)) :=
    volume_wordSelectedClocks_projected_domain p output leaf no33B
  have atNormal (omega : ↥selected → CollisionNormal d) :
      (∫⁻ time, ∫⁻ velocity, named (fun terminal => (time terminal, (omega terminal, velocity terminal)))
        ∂partnerMeasure ∂timeMeasure) ≤
      C * Ybound * volume (ActualProjectedClockDomain.projectedDomain
        source.molecule.data.layers input.tau (Finset.univ \ sourceSelectedAtoms output leaf no33B)) := by
    obtain ⟨Y, measurableY, volumeY, includes⟩ :=
      Section92ActualWordVelocityImage.exists_actual_word_velocity_image output leaf no33B
        choices orientations incoming omega Cv |Real.log p.epsilon| large threshold X one
    let velocityDomain := {velocity : ↥selected → Velocity d | WithLp.toLp 2
      (fun i => velocity (name.symm i).2 (name.symm i).1) ∈ Y}
    have partnerCoordinates := measurePreserving_wordPartnerCoordinates p output leaf no33B name
    have measurablePartners : MeasurableSet velocityDomain :=
      measurableY.preimage partnerCoordinates.measurable
    have partnerVolume : partnerMeasure velocityDomain = volume Y :=
      partnerCoordinates.measure_preimage measurableY.nullMeasurableSet
    have dominated (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d) :
        named (fun terminal => (time terminal, (omega terminal, velocity terminal))) ≤ C := by
      let theta := (terminalCoordinates (wordSpine output leaf no33B).2 d).symm
        (fun terminal => (time terminal, (omega terminal, velocity terminal)))
      exact (radius_pairing_le_sector p hd two f0 finite output leaf no33B choices orientations
        schedule theta beta Bq alpha Cv X q ell before highest).trans
          (bound choices orientations schedule theta)
    have outsideClock (time : ↥selected → ℝ) (absent : time ∉ clockDomain)
        (velocity : ↥selected → Velocity d) :
        named (fun terminal => (time terminal, (omega terminal, velocity terminal))) = 0 := by
      have zero := covered_speed_gaussian_J_zero_outside_projected_clocks p hd two f0 finite
        output leaf no33B choices orientations schedule omega time velocity beta Bq alpha Cv absent
      let theta := (terminalCoordinates (wordSpine output leaf no33B).2 d).symm
        (fun terminal => (time terminal, (omega terminal, velocity terminal)))
      apply le_antisymm _ bot_le
      exact (radius_pairing_le_sector p hd two f0 finite output leaf no33B choices orientations
        schedule theta beta Bq alpha Cv X q ell before highest).trans_eq zero
    have outsideVelocity (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d)
        (absent : velocity ∉ velocityDomain) :
        named (fun terminal => (time terminal, (omega terminal, velocity terminal))) = 0 := by
      exact radius_pairing_zero_outside_Y p hd two f0 finite output leaf no33B choices orientations
        schedule omega time velocity beta Bq alpha Cv X name Y
          (fun raw graph ends cap => includes input.presentations time velocity raw graph ends cap)
            absent
    have inner (time : ↥selected → ℝ) :
        (∫⁻ velocity, named (fun terminal => (time terminal, (omega terminal, velocity terminal)))
          ∂partnerMeasure) ≤ clockDomain.indicator (fun _ => C * partnerMeasure velocityDomain) time := by
      by_cases clock : time ∈ clockDomain
      · rw [Set.indicator_of_mem clock]
        calc
          _ ≤ ∫⁻ velocity, velocityDomain.indicator (fun _ => C) velocity ∂partnerMeasure := by
            apply lintegral_mono
            intro velocity
            by_cases inside : velocity ∈ velocityDomain
            · rw [Set.indicator_of_mem inside]
              exact dominated time velocity
            · rw [Set.indicator_of_notMem inside]
              exact le_of_eq (outsideVelocity time velocity inside)
          _ = _ := (lintegral_indicator measurablePartners _).trans (setLIntegral_const _ _)
      · rw [Set.indicator_of_notMem clock]
        simpa only [outsideClock time clock, lintegral_zero] using (le_refl (0 : ℝ≥0∞))
    calc
      _ ≤ ∫⁻ time, clockDomain.indicator (fun _ => C * partnerMeasure velocityDomain) time
          ∂timeMeasure := lintegral_mono inner
      _ = (C * partnerMeasure velocityDomain) * timeMeasure clockDomain :=
        (lintegral_indicator measurableClocks _).trans (setLIntegral_const _ _)
      _ = C * volume Y * volume (ActualProjectedClockDomain.projectedDomain
          source.molecule.data.layers input.tau (Finset.univ \ sourceSelectedAtoms output leaf no33B)) := by
        rw [partnerVolume, clockVolume]
      _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl volumeY) le_rfl
  calc
    _ ≤ ∫⁻ _omega, C * Ybound * volume (ActualProjectedClockDomain.projectedDomain
        source.molecule.data.layers input.tau (Finset.univ \ sourceSelectedAtoms output leaf no33B))
        ∂Measure.pi (fun _ : ↥selected => collisionSphereMeasure d) := lintegral_mono atNormal
    _ = _ := lintegral_const _

/-- The actual complete Gaussian pairing, restricted to genuine ORIGINAL
end radii, has one outer-angle bound constructed before all selected
choices. The original projected domain and the full original radius
product remain literal; no Gaussian/end cost is discarded into C^m. -/
theorem exists_actual_word_end_radius_outer_bound
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ beta / 10)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (large : 3 ≤ |Real.log p.epsilon|)
    (threshold : (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ |Real.log p.epsilon|) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (choices : Choices (wordSpine output leaf no33B).2)
        (orientations : Orientations (wordSpine output leaf no33B).2),
        IncomingWitness (wordSpine output leaf no33B).2 choices orientations →
        ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
          (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
          (∫⁻ theta, wordPairing output leaf no33B choices schedule input.presentations theta
            (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
                ‖(obs.2.1 edge.1).2‖ ≤ X edge then
              Section92ActualCoveredWordSpeedGaussian.sectorSpeedGaussianTest
                p hd two f0 finite output leaf no33B choices orientations
                  theta beta Bq alpha Cv obs else 0)
            ∂selectedAngleMeasure (wordSpine output leaf no33B).2 d) ≤
          C * ENNReal.ofReal
            (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ source.molecule.data.incidence.atomCount *
              |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                ((Finset.univ \ selectedTerminalComponents (wordSpine output leaf no33B).2).card : ℝ)) *
              ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) *
            volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
              (Finset.univ \ sourceSelectedAtoms output leaf no33B)) *
            (Measure.pi (fun _ : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) =>
              collisionSphereMeasure d)) Set.univ := by
  obtain ⟨C, finiteC, bound⟩ := covered_speed_gaussian_actual_word_sector_uniform_bound
    p hd two f0 finite output leaf no33B tau_same beta betaPositive gamma gammaPositive
      gammaUpper q ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv
  exact ⟨C, finiteC, actual_word_end_radius_outer_of_sector_bound p hd two f0 finite
    output leaf no33B beta Bq q ell before highest alpha Cv large threshold C bound⟩


/-- The actual finite outer coefficient is constructed BEFORE all original
lattice labels as well as choices, orientations and angles. The identical
original end-radius product and projected-clock domain are retained. -/
theorem exists_actual_word_end_radius_outer_uniform_lattice_bound
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ beta / 10)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (Cv : ℝ)
    (large : 3 ≤ |Real.log p.epsilon|)
    (threshold : (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ |Real.log p.epsilon|) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
        (choices : Choices (wordSpine output leaf no33B).2)
        (orientations : Orientations (wordSpine output leaf no33B).2),
        IncomingWitness (wordSpine output leaf no33B).2 choices orientations →
        ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
          (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
          (∫⁻ theta, wordPairing output leaf no33B choices schedule input.presentations theta
            (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
                ‖(obs.2.1 edge.1).2‖ ≤ X edge then
              Section92ActualCoveredWordSpeedGaussian.sectorSpeedGaussianTest
                p hd two f0 finite output leaf no33B choices orientations
                  theta beta Bq alpha Cv obs else 0)
            ∂selectedAngleMeasure (wordSpine output leaf no33B).2 d) ≤
          C * ENNReal.ofReal
            (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ source.molecule.data.incidence.atomCount *
              |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                ((Finset.univ \ selectedTerminalComponents (wordSpine output leaf no33B).2).card : ℝ)) *
              ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) *
            volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
              (Finset.univ \ sourceSelectedAtoms output leaf no33B)) *
            (Measure.pi (fun _ : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) =>
              collisionSphereMeasure d)) Set.univ := by
  obtain ⟨C, finiteC, bound⟩ := covered_speed_gaussian_actual_word_sector_uniform_lattice_bound
    p hd two f0 finite output leaf no33B tau_same beta betaPositive gamma gammaPositive
      gammaUpper q ell before highest T horizon Bq BqNonnegative solutionBound Cv
  refine ⟨C, finiteC, ?_⟩
  intro alpha
  exact actual_word_end_radius_outer_of_sector_bound p hd two f0 finite output leaf no33B
    beta Bq q ell before highest alpha Cv large threshold C (bound alpha)


/-- The actual same-radius original source pieces are summed with their
produced lattice coefficients. One SAME full-speed/projected-clock B and
one actual Gaussian CPS C precede all lattice labels. The original radius
product, clocks and unselected terminal count are literal; this is not the
final sharp word rate or an estimate for an uncut velocity tail. -/
theorem exists_actual_word_lattice_radius_source_outer_bound
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth) (Cv beta gamma : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (p : Proposition325Parameters) (_dimensionEq : p.scaleDimension = d)
        (_layersEq : p.L = layers) (_GammaEq : p.Gamma = Gamma), p.epsilon ≤ epsilon0 →
      ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (source : InitialGainMolecule) (family : Family) (constants : Constants)
        (input : QualifiedSourceInput source family d p.epsilon)
        (capLayer : PositiveCumulantLayerIndex p.L),
      (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
        source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
      ∃ B : ℝ, 1 ≤ B ∧
        (∀ (tau : PositiveLayerWidth), tau.1 ≤ Delta.1 →
          ∀ omitted : Finset source.molecule.data.incidence.Atom,
            ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
              source.molecule.data.layers tau omitted) ≤
              ENNReal.ofReal (((Real.sqrt gamma)⁻¹ *
                (let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
                 let A := c * (1 + 8 * (Gamma : ℝ))
                 Real.exp (64 * A ^ 3) * c) * (Delta.1 : ℝ)) ^
                source.molecule.data.incidence.atomCount * |Real.log p.epsilon| ^
                  ((max (max 0 Cv + 2)
                    (((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ) + 1)) *
                    ((source.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
        ∀ (output : Output constants input) (leaf : Leaf output.word)
          (no33B : NoThirtyThreeB output), input.tau = p.tau →
        ∀ (q : TimeDependentDensity d) (ell : ℕ),
          ActualCoveredProposition61Before p dimension two f0 finite beta q ell →
          source.molecule.data.layers.bounds.ellHi ≤ ell →
        ∀ (T : ℝ), (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
        ∀ (Bq : ℝ), 0 ≤ Bq →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
          ∀ (choices : Choices (wordSpine output leaf no33B).2)
            (orientations : Orientations (wordSpine output leaf no33B).2),
            IncomingWitness (wordSpine output leaf no33B).2 choices orientations →
          ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
            (∑' alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
              ∫⁻ theta, wordPairing output leaf no33B choices schedule input.presentations theta
                (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
                    ‖(obs.2.1 edge.1).2‖ ≤ X edge then
                  Section92ActualCoveredWordSpeedGaussian.sectorOriginalTest
                    p dimension two f0 finite output leaf no33B choices orientations
                      theta beta alpha Cv obs else 0)
                ∂selectedAngleMeasure (wordSpine output leaf no33B).2 d) ≤
            ENNReal.ofReal B * C * ENNReal.ofReal
              (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ source.molecule.data.incidence.atomCount *
                |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                  ((Finset.univ \ selectedTerminalComponents (wordSpine output leaf no33B).2).card : ℝ)) *
                ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) *
              volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
                (Finset.univ \ sourceSelectedAtoms output leaf no33B)) *
              (Measure.pi (fun _ : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) =>
                collisionSphereMeasure d)) Set.univ := by
  obtain ⟨epsilon0, positive, payments⟩ :=
    Section92ActualCoveredWordSpeedGaussian.exists_sector_word_lattice_radius_speed_gaussian_payment
      layers Gamma Delta Cv beta gamma dimension betaPositive gammaPositive gammaUpper gammaReserve
  let geometricThreshold := max (3 : ℝ) ((6 * Real.exp (2 * Real.pi)) ^ (9 * d))
  let epsilon1 := min epsilon0 (Real.exp (-geometricThreshold))
  refine ⟨epsilon1, lt_min positive (Real.exp_pos _), ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer member
  have logSmall := Real.log_le_log p.epsilon_positive (small.trans (min_le_right _ _))
  rw [Real.log_exp] at logSmall
  have largeLog : geometricThreshold ≤ |Real.log p.epsilon| := by
    calc
      _ ≤ -Real.log p.epsilon := by linarith
      _ ≤ _ := neg_le_abs _
  have large : 3 ≤ |Real.log p.epsilon| := (le_max_left _ _).trans largeLog
  have threshold : (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ |Real.log p.epsilon| :=
    (le_max_right _ _).trans largeLog
  obtain ⟨B, bOne, clocks, payment⟩ := payments p dimensionEq layersEq GammaEq
    (small.trans (min_le_left _ _))
    two f0 finite source family constants input capLayer member
  refine ⟨B, bOne, clocks, ?_⟩
  intro output leaf no33B tau_same q ell before highest T horizon Bq BqNonnegative solutionBound
  have gammaTerminal : gamma ≤ beta / 10 := gammaReserve.trans (by linarith)
  obtain ⟨C, finiteC, bound⟩ := exists_actual_word_end_radius_outer_uniform_lattice_bound
    p dimension two f0 finite output leaf no33B tau_same beta betaPositive gamma gammaPositive
      gammaTerminal q ell before highest T horizon Bq BqNonnegative solutionBound Cv large threshold
  refine ⟨C, finiteC, ?_⟩
  intro choices orientations incoming schedule X one
  let F := fun (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (theta : Angles (wordSpine output leaf no33B).2 d) =>
    wordPairing output leaf no33B choices schedule input.presentations theta
      (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
          ‖(obs.2.1 edge.1).2‖ ≤ X edge then
        Section92ActualCoveredWordSpeedGaussian.sectorOriginalTest
          p dimension two f0 finite output leaf no33B choices orientations
            theta beta alpha Cv obs else 0)
  let G := fun (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (theta : Angles (wordSpine output leaf no33B).2 d) =>
    wordPairing output leaf no33B choices schedule input.presentations theta
      (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
          ‖(obs.2.1 edge.1).2‖ ≤ X edge then
        Section92ActualCoveredWordSpeedGaussian.sectorSpeedGaussianTest
          p dimension two f0 finite output leaf no33B choices orientations
            theta beta Bq alpha Cv obs else 0)
  let weight := Section92ActualCoveredWordSpeedGaussian.latticeModulation
    (source := source) p dimension two f0 finite beta Bq q
  let rest := ENNReal.ofReal
    (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ source.molecule.data.incidence.atomCount *
      |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
        ((Finset.univ \ selectedTerminalComponents (wordSpine output leaf no33B).2).card : ℝ)) *
      ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) *
    volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
      (Finset.univ \ sourceSelectedAtoms output leaf no33B)) *
    (Measure.pi (fun _ : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) =>
      collisionSphereMeasure d)) Set.univ
  have weightSpec := Section92ActualCoveredWordSpeedGaussian.lattice_modulation_spec
    p dimension two f0 finite input beta betaPositive q ell before highest T horizon
      Bq BqNonnegative solutionBound
  have outer (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) :
      (∫⁻ theta, F alpha theta ∂selectedAngleMeasure (wordSpine output leaf no33B).2 d) ≤
        (ENNReal.ofReal B * weight alpha) * (C * rest) := by
    calc
      _ ≤ ∫⁻ theta, (ENNReal.ofReal B * weight alpha) * G alpha theta
          ∂selectedAngleMeasure (wordSpine output leaf no33B).2 d := by
        apply lintegral_mono
        intro theta
        exact payment output leaf no33B choices orientations theta schedule tau_same
          q ell before highest T horizon Bq BqNonnegative solutionBound alpha X
      _ = (ENNReal.ofReal B * weight alpha) *
          (∫⁻ theta, G alpha theta ∂selectedAngleMeasure (wordSpine output leaf no33B).2 d) :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (weightSpec.2 alpha))
      _ ≤ (ENNReal.ofReal B * weight alpha) * (C * rest) := by
        apply mul_le_mul' le_rfl
        exact (bound alpha choices orientations incoming schedule X one).trans_eq (by
          dsimp only [rest]
          ac_rfl)
  change (∑' alpha, ∫⁻ theta, F alpha theta
      ∂selectedAngleMeasure (wordSpine output leaf no33B).2 d) ≤ _
  calc
    _ ≤ ∑' alpha, (ENNReal.ofReal B * weight alpha) * (C * rest) :=
      ENNReal.tsum_le_tsum outer
    _ = ∑' alpha, weight alpha * (ENNReal.ofReal B * (C * rest)) :=
      tsum_congr fun _ => by ac_rfl
    _ = (∑' alpha, weight alpha) * (ENNReal.ofReal B * (C * rest)) :=
      ENNReal.tsum_mul_right
    _ ≤ 1 * (ENNReal.ofReal B * (C * rest)) := mul_le_mul' weightSpec.1 le_rfl
    _ = _ := by dsimp only [rest]; ac_rfl

end
end Boltzmann.Estimates.Section92ActualCoveredWordOuterIntegral
