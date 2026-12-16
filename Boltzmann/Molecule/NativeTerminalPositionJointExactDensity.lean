module

public import Boltzmann.Molecule.NativeTerminalPositionExactDensity
public import Boltzmann.Molecule.NativeResidualJointJacobianMeasurable
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The exact joint density of the actual terminal-position family


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, the substitution following (9.45). The actual initial
phase, signed clocks, terminal velocity and both intrinsic reference
sphere vectors remain joint parameters. The dimension-only threshold is
the minimum of the proved fiber-density and joint-inverse thresholds.

The same measurable inverse is used in every fiber. On its true image,
its agreement with the inverse derived by the fixed-parameter density
theorem follows from their literal readbacks. Joint measurability of the
actual partial determinant is used only on the separated domain; its
zero extension supplies a measurable formula without asserting a global
derivative-measurability theorem for a discontinuous total reflection.

The weight is any jointly measurable ENNReal function, including infinity.
Tonelli needs only the S-finite native measure in the velocity/position
coordinate, so the outer parameter measure is arbitrary. Both the exact
inverse clock-gap power and inverse residual determinant are retained.
The true image indicator is essential. A disjoint raw-state hemisphere
indicator can be retained inside the weight; the closed domains here
are not asserted to be a disjoint partition. No source, physical
conditional, Dirac or operator identification is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativeTerminalPositionJointExactDensity

open MeasureTheory HardSphere NativeTerminalPositionMap
open HardSphere.NativePositionResidualDerivative
open NativeTerminalPositionExactDensity NativeTerminalPositionJointInverse
open NativeResidualJointJacobianMeasurable
open scoped ENNReal

noncomputable section

private theorem joint_map_restrict_withDensity_of_fiber
    {P V X : Type*} [MeasurableSpace P] [MeasurableSpace V] [MeasurableSpace X]
    (μ : Measure P) (ν : Measure V) (ρ : Measure X) [SFinite ν] [SFinite ρ]
    (phi : P → V → X) (A : Set (P × V))
    (W : P × V → ℝ≥0∞) (D : P × X → ℝ≥0∞)
    (hPhi : Measurable (fun q : P × V => phi q.1 q.2))
    (hA : MeasurableSet A) (hW : Measurable W) (hD : Measurable D)
    (fiberLaw : ∀ p : P,
      Measure.map (phi p) ((ν.restrict {v : V | (p, v) ∈ A}).withDensity
        (fun v => W (p, v))) = ρ.withDensity (fun x => D (p, x))) :
    Measure.map (fun q : P × V => (q.1, phi q.1 q.2))
        (((μ.prod ν).restrict A).withDensity W) =
      (μ.prod ρ).withDensity D := by
  let psi := fun q : P × V => (q.1, phi q.1 q.2)
  have measurablePsi : Measurable psi := measurable_fst.prodMk hPhi
  have velocitySlice (p : P) : Measurable (fun v : V => (p, v)) :=
    measurable_const.prodMk measurable_id
  have positionSlice (p : P) : Measurable (fun x : X => (p, x)) :=
    measurable_const.prodMk measurable_id
  have measurableSection (p : P) : Measurable (phi p) := by
    have composed := hPhi.comp (velocitySlice p)
    exact composed
  apply Measure.ext_of_lintegral
  intro H hH
  have fiberPairing (p : P) :
      (∫⁻ v in {v : V | (p, v) ∈ A}, W (p, v) * H (p, phi p v) ∂ν) =
        ∫⁻ x, D (p, x) * H (p, x) ∂ρ := by
    have hpW : Measurable (fun v : V => W (p, v)) := hW.comp (velocitySlice p)
    have hpD : Measurable (fun x : X => D (p, x)) := hD.comp (positionSlice p)
    have hpH : Measurable (fun x : X => H (p, x)) := hH.comp (positionSlice p)
    have hpHphi : Measurable (fun v : V => H (p, phi p v)) :=
      hpH.comp (measurableSection p)
    have identity := congrArg (fun m : Measure X => ∫⁻ x, H (p, x) ∂m)
      (fiberLaw p)
    rw [lintegral_map hpH (measurableSection p),
      lintegral_withDensity_eq_lintegral_mul
        (ν.restrict {v : V | (p, v) ∈ A}) hpW hpHphi,
      lintegral_withDensity_eq_lintegral_mul ρ hpD hpH] at identity
    exact identity
  have hHpsi := hH.comp measurablePsi
  have weightedMeasurable := hW.mul hHpsi
  have restrictedMeasurable := weightedMeasurable.indicator hA
  calc
    (∫⁻ q, H q ∂Measure.map psi (((μ.prod ν).restrict A).withDensity W)) =
        ∫⁻ q in A, W q * H (psi q) ∂μ.prod ν :=
      (lintegral_map hH measurablePsi).trans
        (lintegral_withDensity_eq_lintegral_mul ((μ.prod ν).restrict A) hW hHpsi)
    _ = ∫⁻ q, A.indicator (fun z => W z * H (psi z)) q ∂μ.prod ν :=
      (lintegral_indicator hA _).symm
    _ = ∫⁻ p, ∫⁻ v, A.indicator (fun z => W z * H (psi z)) (p, v) ∂ν ∂μ :=
      lintegral_prod _ restrictedMeasurable.aemeasurable
    _ = ∫⁻ p, ∫⁻ x, D (p, x) * H (p, x) ∂ρ ∂μ := by
      apply lintegral_congr
      intro p
      change (∫⁻ v, ({v : V | (p, v) ∈ A}).indicator
        (fun v => W (p, v) * H (p, phi p v)) v ∂ν) = _
      have sectionMeasurable : MeasurableSet {v : V | (p, v) ∈ A} :=
        hA.preimage (velocitySlice p)
      exact (lintegral_indicator sectionMeasurable _).trans (fiberPairing p)
    _ = ∫⁻ q, D q * H q ∂μ.prod ρ :=
      (lintegral_prod _ (hD.mul hH).aemeasurable).symm
    _ = ∫⁻ q, H q ∂(μ.prod ρ).withDensity D :=
      (lintegral_withDensity_eq_lintegral_mul (μ.prod ρ) hD hH).symm

set_option maxHeartbeats 800000 in
/-- A single jointly measurable inverse gives the exact weighted joint
pushforward on the actual separated domain, with its true image and both
Jacobian factors. No inverse, density, finite-weight or source premise is
supplied, and no finiteness assumption is imposed on the outer measure. -/
theorem exists_positive_threshold_joint_weighted_terminalPositionMap_density (d : ℕ) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 2 ∧
      ∀ (epsilon gamma : ℝ), 0 < gamma →
      ∀ (n0 refF refG : CollisionNormal d),
        let f := fun p : Parameters refF refG =>
          nativeResidualMap n0 refF refG epsilon p.2.1.1 p.2.1.2
            p.1 (0, p.2.2.1)
            ((p.2.2.2.1 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
            ((p.2.2.2.2 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)
        let psi := fun q : Parameters refF refG × Velocity d =>
          (q.1, positionFamily epsilon n0 refF refG q.1 q.2)
        let A := separatedDomain epsilon gamma delta refF refG
        let B := psi '' A
        Measurable psi ∧ MeasurableSet A ∧ MeasurableSet B ∧
          ∃ inverse : Parameters refF refG × Position d → Velocity d,
            Measurable inverse ∧
            (∀ (p : Parameters refF refG) (v : Velocity d), (p, v) ∈ A →
              inverse (p, positionFamily epsilon n0 refF refG p v) = v) ∧
            (∀ (p : Parameters refF refG) (x : Position d), (p, x) ∈ B →
              (p, inverse (p, x)) ∈ A ∧
                positionFamily epsilon n0 refF refG p (inverse (p, x)) = x) ∧
            ∀ W : Parameters refF refG × Velocity d → ℝ≥0∞, Measurable W →
              let density := B.indicator (fun q =>
                (ENNReal.ofReal (|q.1.2.1.2 - q.1.2.1.1| ^ d))⁻¹ *
                  (ENNReal.ofReal |(fderiv ℝ (f q.1) (inverse q)).det|)⁻¹ *
                    W (q.1, inverse q))
              Measurable density ∧
                ∀ μ : Measure (Parameters refF refG),
                  Measure.map psi
                      (((μ.prod (volume : Measure (Velocity d))).restrict A).withDensity W) =
                    (μ.prod (volume : Measure (Position d))).withDensity density := by
  classical
  obtain ⟨deltaFiber, fiberPositive, fiberSmall, fiberDensity⟩ :=
    exists_positive_threshold_weighted_terminalPositionMap_density d
  obtain ⟨deltaJoint, jointPositive, _, jointInverse⟩ :=
    exists_positive_threshold_joint_inverse d
  let delta := min deltaFiber deltaJoint
  have deltaFiberBound : delta ≤ deltaFiber := min_le_left _ _
  have deltaJointBound : delta ≤ deltaJoint := min_le_right _ _
  refine ⟨delta, lt_min fiberPositive jointPositive,
    deltaFiberBound.trans fiberSmall, ?_⟩
  intro epsilon gamma gammaPositive n0 refF refG
  let f := fun p : Parameters refF refG =>
    nativeResidualMap n0 refF refG epsilon p.2.1.1 p.2.1.2
      p.1 (0, p.2.2.1)
      ((p.2.2.2.1 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
      ((p.2.2.2.2 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)
  let phi := positionFamily epsilon n0 refF refG
  let psi := fun q : Parameters refF refG × Velocity d => (q.1, phi q.1 q.2)
  let A := separatedDomain epsilon gamma delta refF refG
  let largeA := separatedDomain epsilon gamma deltaJoint refF refG
  let B := psi '' A
  obtain ⟨measurablePsi, _, largeEmbedding, _, inverse, measurableInverse,
      leftLarge, _⟩ := jointInverse epsilon gamma gammaPositive n0 refF refG
  have measurableA : MeasurableSet A :=
    measurableSet_separatedDomain epsilon gamma delta refF refG
  have smaller : A ⊆ largeA := by
    intro q hq
    exact ⟨hq.1, hq.2.1.trans deltaJointBound, hq.2.2⟩
  have imageEq : B =
      (largeA.domRestrict psi) '' {q : largeA | (q : Parameters refF refG × Velocity d) ∈ A} := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, smaller hz⟩, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.1, hz, rfl⟩
  have measurableB : MeasurableSet B := by
    rw [imageEq]
    exact largeEmbedding.measurableSet_image'
      (measurableA.preimage measurable_subtype_coe)
  have inverseLeft (p : Parameters refF refG) (v : Velocity d)
      (hv : (p, v) ∈ A) : inverse (p, phi p v) = v :=
    leftLarge p v (smaller hv)
  have inverseRight (p : Parameters refF refG) (x : Position d)
      (hx : (p, x) ∈ B) : (p, inverse (p, x)) ∈ A ∧ phi p (inverse (p, x)) = x := by
    rcases hx with ⟨⟨p', v⟩, hv, equal⟩
    have parametersEqual : p' = p := congrArg Prod.fst equal
    subst p'
    have positionEqual : phi p v = x := congrArg Prod.snd equal
    subst x
    rw [inverseLeft p v hv]
    exact ⟨hv, rfl⟩
  refine ⟨measurablePsi, measurableA, measurableB, inverse, measurableInverse,
    inverseLeft, inverseRight, ?_⟩
  intro W hW
  let density := B.indicator (fun q : Parameters refF refG × Position d =>
    (ENNReal.ofReal (|q.1.2.1.2 - q.1.2.1.1| ^ d))⁻¹ *
      (ENNReal.ofReal |(fderiv ℝ (f q.1) (inverse q)).det|)⁻¹ * W (q.1, inverse q))
  let Jzero := A.indicator (fun q : Parameters refF refG × Velocity d =>
    ENNReal.ofReal |(fderiv ℝ (f q.1) q.2).det|)
  have measurableJzero : Measurable Jzero :=
    (measurable_abs_det_nativeResidualMap_on_separatedDomain
      n0 refF refG epsilon gamma delta gammaPositive).2
  have recovered : Measurable (fun q : Parameters refF refG × Position d =>
      (q.1, inverse q)) := measurable_fst.prodMk measurableInverse
  have clockFactor : Measurable (fun q : Parameters refF refG × Position d =>
      (ENNReal.ofReal (|q.1.2.1.2 - q.1.2.1.1| ^ d))⁻¹) := by fun_prop
  have densityEq : density = B.indicator (fun q =>
      (ENNReal.ofReal (|q.1.2.1.2 - q.1.2.1.1| ^ d))⁻¹ *
        (Jzero (q.1, inverse q))⁻¹ * W (q.1, inverse q)) := by
    funext q
    by_cases hq : q ∈ B
    · simp only [density, Set.indicator_of_mem hq, Jzero,
        Set.indicator_of_mem (inverseRight q.1 q.2 hq).1]
    · simp only [density, Set.indicator_of_notMem hq]
  have measurableDensity : Measurable density := by
    rw [densityEq]
    exact ((clockFactor.mul (measurableJzero.comp recovered).inv).mul
      (hW.comp recovered)).indicator measurableB
  refine ⟨measurableDensity, ?_⟩
  intro μ
  have fiberLaw (p : Parameters refF refG) :
      Measure.map (phi p)
          (((volume : Measure (Velocity d)).restrict {v | (p, v) ∈ A}).withDensity
            (fun v => W (p, v))) =
        (volume : Measure (Position d)).withDensity (fun x => density (p, x)) := by
    by_cases admissible : p.2.1.2 - p.2.1.1 ≠ 0 ∧
        |epsilon / (p.2.1.2 - p.2.1.1)| * (16 / gamma + 16 / gamma) ≤ delta
    · let s : Set (Velocity d) := {v | gamma ≤ ‖v - p.1.2‖ ∧
        gamma ≤ ‖p.2.2.1 - v‖ ∧
        inner ℝ (refF : Velocity d) (v - p.1.2) ≤ 0 ∧
        inner ℝ (refG : Velocity d) (p.2.2.1 - v) ≤ 0}
      have sectionEq : {v : Velocity d | (p, v) ∈ A} = s := by
        ext v
        change (p.2.1.2 - p.2.1.1 ≠ 0 ∧
          |epsilon / (p.2.1.2 - p.2.1.1)| * (16 / gamma + 16 / gamma) ≤ delta ∧
          v ∈ s) ↔ v ∈ s
        exact ⟨fun h => h.2.2, fun h => ⟨admissible.1, admissible.2, h⟩⟩
      have imageSection (x : Position d) : (p, x) ∈ B ↔ x ∈ phi p '' s := by
        constructor
        · rintro ⟨⟨p', v⟩, hv, equal⟩
          have parametersEqual : p' = p := congrArg Prod.fst equal
          subst p'
          exact ⟨v, hv.2.2, congrArg Prod.snd equal⟩
        · rintro ⟨v, hv, rfl⟩
          exact ⟨(p, v), ⟨admissible.1, admissible.2, hv⟩, rfl⟩
      obtain ⟨_, _, fiberInverse, _, _, fiberRight, densityLaw⟩ :=
        fiberDensity n0 refF refG epsilon p.2.1.1 p.2.1.2
          p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 gamma gammaPositive
          admissible.1 (admissible.2.trans deltaFiberBound)
      have inverseAgreement (x : Position d) (hx : x ∈ phi p '' s) :
          inverse (p, x) = fiberInverse x := by
        obtain ⟨inBranch, fiberReadback⟩ := fiberRight x hx
        have readback : phi p (fiberInverse x) = x := fiberReadback
        have left := inverseLeft p (fiberInverse x)
          ⟨admissible.1, admissible.2, inBranch⟩
        rw [readback] at left
        exact left
      have densitySection : (fun x => density (p, x)) =
          (phi p '' s).indicator (fun x =>
            (ENNReal.ofReal (|p.2.1.2 - p.2.1.1| ^ d))⁻¹ *
              (ENNReal.ofReal |(fderiv ℝ (f p) (fiberInverse x)).det|)⁻¹ *
                W (p, fiberInverse x)) := by
        funext x
        by_cases hx : x ∈ phi p '' s
        · simp only [density, Set.indicator_of_mem ((imageSection x).mpr hx),
            Set.indicator_of_mem hx, inverseAgreement x hx]
        · simp only [density, Set.indicator_of_notMem (mt (imageSection x).mp hx),
            Set.indicator_of_notMem hx]
      rw [sectionEq, densitySection]
      exact (densityLaw (fun v => W (p, v))
        (hW.comp (measurable_const.prodMk measurable_id))).2
    · have noDomain (v : Velocity d) : (p, v) ∉ A := by
        intro hv
        exact admissible ⟨hv.1, hv.2.1⟩
      have noImage (x : Position d) : (p, x) ∉ B := by
        rintro ⟨⟨p', v⟩, hv, equal⟩
        have parametersEqual : p' = p := congrArg Prod.fst equal
        subst p'
        exact noDomain v hv
      have sectionEmpty : {v : Velocity d | (p, v) ∈ A} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr noDomain
      have densityZero : (fun x => density (p, x)) = 0 := by
        funext x
        exact Set.indicator_of_notMem (noImage x) _
      rw [sectionEmpty, densityZero]
      simp only [Measure.restrict_empty, withDensity_zero_left, Measure.map_zero,
        withDensity_zero]
  exact joint_map_restrict_withDensity_of_fiber μ
    (volume : Measure (Velocity d)) (volume : Measure (Position d))
    phi A W density measurablePsi.snd measurableA hW measurableDensity fiberLaw

end

end Boltzmann.Molecule.NativeTerminalPositionJointExactDensity
