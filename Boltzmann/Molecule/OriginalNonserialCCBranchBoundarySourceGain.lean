module

public import Boltzmann.Molecule.OriginalNonserialCCWindowFluxSupport
public import Boltzmann.Molecule.NativeTwoFluxClockWindowBound
public import Boltzmann.Molecule.OriginalNonserialCCBranchSharedIntegral
public import Boltzmann.Molecule.OriginalNonserialCCFixedFrameVelocitySource
public import Boltzmann.Molecule.Definition93IncomingOMixedNormalization

/-!
# One original nonserial C/C branch: the normalized boundary source gain


Locked arXiv:2408.07818v3, Proposition 9.3(2), printed78--82,
(9.23), (9.44)--(9.45). The SAME measurable original raw Q, bounded by
one, remains inside the actual scheduled joint source and its literal
raw sign indicator. Original support supplies the shared-velocity gaps,
the two original layer windows and both scalar-flux windows. The actual
boundary reader is F.top0/G.bottom1 throughout.

The original normalization cancels exactly one of the two surface-radius
factors. The remaining factor is consumed by the genuine weighted native
terminal-position bound. Both intrinsic sphere masses, the two positive
scalar fluxes and both layer widths are then integrated without assuming
the boundary test finite. The final native ALL-fixed integral follows
from the original fixed-pair chart with coefficient one.

Only one raw sign branch is estimated here. The four-branch sum, logarithmic
absorption, signed/RN consequences and physical fixed-fiber identification
are not asserted. The threshold precedes all geometry and tests.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCBranchBoundarySourceGain

open MeasureTheory Set HardSphere FixedTopContactSurface
open NativeTwoPartnerFixedFrameSource OpposedCCJointPairSource
open OriginalNonserialCCRawHemispherePartition
open scoped ENNReal

noncomputable section

private theorem restrict_of_zero_off {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (s : Set X) (f : X → ℝ≥0∞)
    (zero : ∀ x, x ∉ s → f x = 0) :
    (∫⁻ x, f x ∂mu) = ∫⁻ x in s, f x ∂mu := by
  apply (setLIntegral_eq_of_support_subset _).symm
  intro x hx
  by_contra outside
  exact hx (zero x outside)

theorem window_integral_le
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (muA : Measure A) (muB : Measure B) (windowF windowG scalarWindow : Set ℝ)
    (hF : MeasurableSet windowF) (hG : MeasurableSet windowG)
    (hS : MeasurableSet scalarWindow)
    (f : ℝ → ℝ → A → B → ℝ → ℝ → ℝ≥0∞) (K : ℝ≥0∞)
    (bound : ∀ t u theta eta a b, f t u theta eta a b ≤
      K * ENNReal.ofReal a * ENNReal.ofReal b)
    (zero : ∀ t u theta eta a b,
      ¬ (t ∈ windowF ∧ u ∈ windowG ∧ a ∈ scalarWindow ∧ b ∈ scalarWindow) →
      f t u theta eta a b = 0) :
    (∫⁻ t : ℝ, ∫⁻ u : ℝ, ∫⁻ theta, ∫⁻ eta, ∫⁻ a : ℝ, ∫⁻ b : ℝ,
      f t u theta eta a b ∂volume ∂volume ∂muB ∂muA ∂volume ∂volume) ≤
    ∫⁻ _t : ℝ in windowF, ∫⁻ _u : ℝ in windowG,
      ∫⁻ _theta, ∫⁻ _eta, ∫⁻ a : ℝ in scalarWindow, ∫⁻ b : ℝ in scalarWindow,
        K * ENNReal.ofReal a * ENNReal.ofReal b
          ∂volume ∂volume ∂muB ∂muA ∂volume ∂volume := by
  rw [restrict_of_zero_off (volume : Measure ℝ) windowF
    (fun t => ∫⁻ u : ℝ, ∫⁻ theta, ∫⁻ eta, ∫⁻ a : ℝ, ∫⁻ b : ℝ,
      f t u theta eta a b ∂volume ∂volume ∂muB ∂muA ∂volume) (by
        intro t outside
        have vanish : ∀ u theta eta a b, f t u theta eta a b = 0 :=
          fun u theta eta a b => zero t u theta eta a b (fun h => outside h.1)
        simp only [vanish, lintegral_zero])]
  apply setLIntegral_mono' hF
  intro t _
  rw [restrict_of_zero_off (volume : Measure ℝ) windowG
    (fun u => ∫⁻ theta, ∫⁻ eta, ∫⁻ a : ℝ, ∫⁻ b : ℝ,
      f t u theta eta a b ∂volume ∂volume ∂muB ∂muA) (by
        intro u outside
        have vanish : ∀ theta eta a b, f t u theta eta a b = 0 :=
          fun theta eta a b => zero t u theta eta a b (fun h => outside h.2.1)
        simp only [vanish, lintegral_zero])]
  apply setLIntegral_mono' hG
  intro u _
  apply lintegral_mono
  intro theta
  apply lintegral_mono
  intro eta
  change (∫⁻ a : ℝ, ∫⁻ b : ℝ, f t u theta eta a b) ≤
    ∫⁻ a : ℝ in scalarWindow, ∫⁻ b : ℝ in scalarWindow,
      K * ENNReal.ofReal a * ENNReal.ofReal b
  rw [restrict_of_zero_off (volume : Measure ℝ) scalarWindow
    (fun a => ∫⁻ b : ℝ, f t u theta eta a b) (by
      intro a outside
      have vanish : ∀ b, f t u theta eta a b = 0 :=
        fun b => zero t u theta eta a b (fun h => outside h.2.2.1)
      simp only [vanish, lintegral_zero])]
  apply setLIntegral_mono' hS
  intro a _
  rw [restrict_of_zero_off (volume : Measure ℝ) scalarWindow
    (f t u theta eta a) (fun b outside =>
      zero t u theta eta a b (fun h => outside h.2.2.2))]
  exact lintegral_mono (bound t u theta eta a)

/-- The actual normalized source on one disjoint original raw sign branch
has the native boundary bound, with dimension-only scale and all original
support hypotheses. No finiteness of H or transformed-source premise is used. -/
theorem exists_positive_scale_branch_boundary_source_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
      ∀ (data : MoleculeData) (_wellFormed : data.WellFormed)
        (F G : data.incidence.Atom) (_different : F ≠ G)
        (_exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (bond : data.incidence.Edge)
        (_bondForm : data.incidence.edgeForm bond = .bond)
        (_uniqueBond : ∀ edge : data.incidence.Edge,
          data.incidence.edgeForm edge = .bond → edge = bond)
        (_firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
        (_secondBond : (presentations G).topEdgeAtSlot 0 = bond)
        (_fixed_shape : ∀ edge : data.incidence.Edge,
          edge ∈ data.incidence.fixedEndEdges ↔
            edge = (presentations F).topEdgeAtSlot 0 ∨
            edge = (presentations G).bottomEdgeAtSlot 1)
        (_noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
        (schedule : data.incidence.Definition73AtomLinearization)
        (_hCF : data.incidence.atomKind F = .C) (_hCG : data.incidence.atomKind G = .C)
        (tau : PositiveLayerWidth) (R : ℝ)
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
        (_hQ : Measurable Q) (_bound : ∀ originalState, Q originalState ≤ 1)
        (_support : ∀ originalState, Q originalState ≠ 0 →
          originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
          (∀ edge : data.incidence.Edge, ‖(originalState.1 edge).2‖ ≤ R) ∧
          epsilon ^ RawIncidence.upsilon d ≤ |originalState.2 F - originalState.2 G| ∧
          (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
            edge ≠ edge' →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
            epsilon ^ RawIncidence.upsilon d ≤
              ‖(originalState.1 edge).2 - (originalState.1 edge').2‖))
        (H : Definition73FixedPhaseConfiguration d data.incidence → ℝ≥0∞)
        (_hH : Measurable H) (n0 : CollisionNormal d) (choice : Bool × Bool),
        let refF := if choice.1 then collisionNormalNeg n0 else n0
        let refG := if choice.2 then collisionNormalNeg n0 else n0
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
          (∫⁻ raw,
            (rawHemisphereBranch data F G presentations bond n0 choice).indicator
              (fun state => Q state *
                H (definition73RestrictFixedPhase d data.incidence state.1)) raw
            ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ≤
          2 * ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d) *
            (volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere Set.univ *
            (volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere Set.univ *
            ENNReal.ofReal (2 * R) ^ 4 * ENNReal.ofReal (tau.1 : ℝ) ^ 2 *
            ∫⁻ fixed, H fixed
              ∂(volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) := by
  obtain ⟨epsilon0, positive, atMostOne, sharedGain⟩ :=
    OriginalNonserialCCBranchSharedIntegral.exists_positive_scale_branch_shared_integral_le d hd
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon he small data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule hCF hCG
    tau R Q hQ bound support H hH n0 choice
  classical
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  let refF := if choice.1 then collisionNormalNeg n0 else n0
  let refG := if choice.2 then collisionNormalNeg n0 else n0
  let sigmaF := (volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere
  let sigmaG := (volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
  let c := ENNReal.ofReal (epsilon ^ (d - 1))
  let g := 2 * ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d)
  let branch := rawHemisphereBranch data F G presentations bond n0 choice
  let T := branch.indicator (fun raw =>
    Q raw * H (definition73RestrictFixedPhase d data.incidence raw.1))
  let decoded := fun p : FixedFrameParameters refF refG =>
    terminalPairDecoder data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty schedule (fixedFrameJoints epsilon n0 refF refG p)
  let innerIntegral := fun (anchor : PhasePoint d) (tF tG : ℝ)
      (thetaF : Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1)
      (thetaG : Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1)
      (a b : ℝ) (w : Velocity d) =>
    c * ∫⁻ v : Velocity d, ENNReal.ofReal (‖v - anchor.2‖⁻¹) *
      ENNReal.ofReal (‖w - v‖⁻¹) *
      T (decoded (anchor, (tF, tG), (v - anchor.2, w - v), (thetaF, thetaG), (a, b)))
  let block := fun anchor tF tG thetaF thetaG a b =>
    ∫⁻ w : Velocity d, (ENNReal.ofReal a * ENNReal.ofReal b) *
      innerIntegral anchor tF tG thetaF thetaG a b w
  let mass := fun anchor : PhasePoint d =>
    ∫⁻ w : Velocity d, ∫⁻ x : Position d, H (chart.symm (anchor, (x, w)))
  let windowF := Set.Icc ((((data.layers.atomLayer F).1 : ℝ) - 1) * (tau.1 : ℝ))
    (((data.layers.atomLayer F).1 : ℝ) * (tau.1 : ℝ))
  let windowG := Set.Icc ((((data.layers.atomLayer G).1 : ℝ) - 1) * (tau.1 : ℝ))
    (((data.layers.atomLayer G).1 : ℝ) * (tau.1 : ℝ))
  let scalarWindow := {a : ℝ | |a| ≤ 2 * R}
  have cPositive : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (pow_pos he _)
  have cFinite : c ≠ ∞ := ENNReal.ofReal_ne_top
  have inverseFinite : c⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr cPositive
  have gFinite : g ≠ ∞ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have factor : ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) =
      c⁻¹ := by
    rw [IncomingOMixedNormalization.associatedEpsilonFactor_eq_inv_pow d data wellFormed
      F G different exhaustive presentations bond bondForm uniqueBond fixed_shape noEmpty epsilon]
    exact ENNReal.ofReal_inv_of_pos (pow_pos he _)
  have readerMeasurable : Measurable
      (fun raw : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        definition73RestrictFixedPhase d data.incidence raw.1) :=
    (measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst
  have rawMeasurable := hQ.mul (hH.comp readerMeasurable)
  have hT : Measurable T :=
    (raw_hemisphere_partition data F G presentations bond n0 _
      (schedule.definition73ScheduledRegularJointMeasure presentations epsilon)).2.2.2.1
        rawMeasurable choice
  have hScaled : Measurable (fun raw => c⁻¹ * T raw) := measurable_const.mul hT
  have source :=
    OriginalNonserialCCFixedFrameVelocitySource.lintegral_joint_eq_clock_frame_terminal_shared
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond noEmpty schedule hCF hCG hd n0 refF refG he hScaled
  rw [lintegral_const_mul' c⁻¹ T inverseFinite] at source
  have cancel (x y a b t : ℝ≥0∞) :
      c * c * x * y * a * b * (c⁻¹ * t) = (a * b) * (c * (x * y * t)) := by
    calc
      _ = (c⁻¹ * c) * ((a * b) * (c * (x * y * t))) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel cPositive cFinite, one_mul]
  have normalizedSource :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ raw, T raw ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ anchor : PhasePoint d, ∫⁻ tF : ℝ, ∫⁻ tG : ℝ,
        ∫⁻ thetaF, ∫⁻ thetaG, ∫⁻ a : ℝ, ∫⁻ b : ℝ,
          block anchor tF tG thetaF thetaG a b
          ∂volume ∂volume ∂sigmaG ∂sigmaF ∂volume ∂volume
          ∂(volume : Measure (PhasePoint d)) := by
    rw [factor, source]
    apply lintegral_congr
    intro anchor
    apply lintegral_congr
    intro tF
    apply lintegral_congr
    intro tG
    apply lintegral_congr
    intro thetaF
    apply lintegral_congr
    intro thetaG
    apply lintegral_congr
    intro a
    apply lintegral_congr
    intro b
    apply lintegral_congr
    intro w
    change (∫⁻ v : Velocity d, c * c * ENNReal.ofReal (‖v - anchor.2‖⁻¹) *
      ENNReal.ofReal (‖w - v‖⁻¹) * ENNReal.ofReal a * ENNReal.ofReal b *
      (c⁻¹ * T (decoded (anchor, (tF, tG), (v - anchor.2, w - v),
        (thetaF, thetaG), (a, b))))) =
      (ENNReal.ofReal a * ENNReal.ofReal b) * innerIntegral anchor tF tG thetaF thetaG a b w
    simp_rw [cancel]
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      lintegral_const_mul' c _ cFinite]
  have innerBound anchor tF tG thetaF thetaG a b w :
      innerIntegral anchor tF tG thetaF thetaG a b w ≤
        g * ∫⁻ x : Position d, H (chart.symm (anchor, (x, w))) :=
    sharedGain epsilon he small data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule Q bound
      (fun raw nz => (support raw nz).2.2) H n0 choice anchor tF tG w thetaF thetaG a b
  have blockBound anchor tF tG thetaF thetaG a b :
      block anchor tF tG thetaF thetaG a b ≤
        (g * mass anchor) * ENNReal.ofReal a * ENNReal.ofReal b := by
    calc
      _ ≤ ∫⁻ w : Velocity d, (ENNReal.ofReal a * ENNReal.ofReal b) *
          (g * ∫⁻ x : Position d, H (chart.symm (anchor, (x, w)))) :=
        lintegral_mono (fun w => mul_le_mul_right (innerBound anchor tF tG thetaF thetaG a b w) _)
      _ = _ := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
          lintegral_const_mul' g _ gFinite]
        dsimp only [mass]
        ac_rfl
  have blockZero anchor tF tG thetaF thetaG a b
      (outside : ¬ (tF ∈ windowF ∧ tG ∈ windowG ∧ a ∈ scalarWindow ∧ b ∈ scalarWindow)) :
      block anchor tF tG thetaF thetaG a b = 0 := by
    have vanish (w v : Velocity d) :
        T (decoded (anchor, (tF, tG), (v - anchor.2, w - v),
          (thetaF, thetaG), (a, b))) = 0 := by
      let p : FixedFrameParameters refF refG :=
        (anchor, (tF, tG), (v - anchor.2, w - v), (thetaF, thetaG), (a, b))
      have qzero : Q (decoded p) = 0 := by
        by_contra nonzero
        have actual :=
          OriginalNonserialCCWindowFluxSupport.original_support_implies_fixed_frame_windows_and_flux_bounds
            data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
            firstBond secondBond noEmpty schedule epsilon R tau Q
            (fun raw nz => ⟨(support raw nz).1, (support raw nz).2.1⟩)
            n0 refF refG p nonzero
        exact outside actual
      change T (decoded p) = 0
      dsimp only [T]
      by_cases member : decoded p ∈ branch
      · rw [Set.indicator_of_mem member]
        exact mul_eq_zero_of_left qzero _
      · exact Set.indicator_of_notMem member _
    simp only [block, innerIntegral, vanish, mul_zero, lintegral_zero]
  have scalarMeasurable : MeasurableSet scalarWindow :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  have anchorBound anchor :
      (∫⁻ tF : ℝ, ∫⁻ tG : ℝ, ∫⁻ thetaF, ∫⁻ thetaG, ∫⁻ a : ℝ, ∫⁻ b : ℝ,
        block anchor tF tG thetaF thetaG a b
        ∂volume ∂volume ∂sigmaG ∂sigmaF ∂volume ∂volume) ≤
      (g * mass anchor) * sigmaF Set.univ * sigmaG Set.univ *
        ENNReal.ofReal (2 * R) ^ 4 * ENNReal.ofReal (tau.1 : ℝ) ^ 2 := by
    exact (window_integral_le sigmaF sigmaG windowF windowG scalarWindow
      measurableSet_Icc measurableSet_Icc scalarMeasurable (block anchor) (g * mass anchor)
      (blockBound anchor) (blockZero anchor)).trans
      (NativeTwoFluxClockWindowBound.lintegral_two_flux_clock_windows_le refF refG tau
        (data.layers.atomLayer F).1 (data.layers.atomLayer G).1 R (g * mass anchor))
  have hPair : Measurable (fun p : PhasePoint d × PhasePoint d => H (chart.symm p)) :=
    hH.comp chart.symm.measurable
  have massEq anchor : mass anchor =
      ∫⁻ terminal : PhasePoint d, H (chart.symm (anchor, terminal))
        ∂(volume : Measure (PhasePoint d)) := by
    have sectionMeasurable : Measurable (fun p : Position d × Velocity d =>
        H (chart.symm (anchor, p))) :=
      hPair.comp (measurable_const.prodMk measurable_id)
    calc
      _ = ∫⁻ x : Position d, ∫⁻ w : Velocity d, H (chart.symm (anchor, (x, w))) :=
        lintegral_lintegral_swap (sectionMeasurable.comp measurable_swap).aemeasurable
      _ = _ := (lintegral_prod _ sectionMeasurable.aemeasurable).symm
  have massMeasurable : Measurable mass := by
    have equal : mass = fun anchor : PhasePoint d =>
        ∫⁻ terminal : PhasePoint d, H (chart.symm (anchor, terminal)) := funext massEq
    rw [equal]
    exact hPair.lintegral_prod_right
  have boundaryMass : (∫⁻ anchor : PhasePoint d, mass anchor) =
      ∫⁻ fixed, H fixed
        ∂(volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) := by
    simp_rw [massEq]
    rw [← lintegral_prod _ hPair.aemeasurable]
    have transported := MeasurePreserving.lintegral_map_equiv
      (fun p : PhasePoint d × PhasePoint d => H (chart.symm p)) chart
      (IncomingOMixedFixedPairVolume.measurePreserving_fixedPairChart
        data wellFormed F G presentations fixed_shape d)
    simpa only [MeasurableEquiv.symm_apply_apply] using transported
  rw [normalizedSource]
  calc
    _ ≤ ∫⁻ anchor : PhasePoint d, (g * mass anchor) * sigmaF Set.univ * sigmaG Set.univ *
        ENNReal.ofReal (2 * R) ^ 4 * ENNReal.ofReal (tau.1 : ℝ) ^ 2 :=
      lintegral_mono anchorBound
    _ = (g * sigmaF Set.univ * sigmaG Set.univ * ENNReal.ofReal (2 * R) ^ 4 *
        ENNReal.ofReal (tau.1 : ℝ) ^ 2) * ∫⁻ anchor : PhasePoint d, mass anchor := by
      calc
        _ = ∫⁻ anchor : PhasePoint d,
            (g * sigmaF Set.univ * sigmaG Set.univ * ENNReal.ofReal (2 * R) ^ 4 *
              ENNReal.ofReal (tau.1 : ℝ) ^ 2) * mass anchor := by
          apply lintegral_congr
          intro anchor
          ac_rfl
        _ = _ := lintegral_const_mul _ massMeasurable
    _ = _ := by rw [boundaryMass]

end

end Boltzmann.Molecule.OriginalNonserialCCBranchBoundarySourceGain
