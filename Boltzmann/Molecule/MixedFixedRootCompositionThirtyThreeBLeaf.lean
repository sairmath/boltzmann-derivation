module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBLocal
public import Boltzmann.Molecule.MixedFixedRootCompositionTwoC
public import Boltzmann.Molecule.Definition93OpposedCCBoundaryWeightedTest
public import Boltzmann.Molecule.Definition93OriginalCrossBottomBoundaryWeightedTest
public import Boltzmann.Molecule.Definition93OriginalCrossTopBoundarySource
public import Boltzmann.Molecule.Definition93OriginalCrossBottomIncidenceFixedReadback

/-!
# The every-bottom law of each serial `{33B}` leaf

Locked arXiv:2408.07818v3, Proposition 9.3(2), Cases 1 and 2 and the stated
symmetry (printed pp. 79–81), with Definition 7.3 (p. 64).

For each serial case of `Geometry` this file supplies, from the existing
source theorems:

* the leaf's distinguished fixed bottom end (at `G`) and the ordered boundary
  chart (first `F`'s fixed top, second `G`'s fixed bottom);
* the integrated joint law in product form (Case 1 from the joint
  fixed-boundary test with its passive-parameter measurability; Case 2 from
  the normalized joint test; the reflected Case 2 from its normalized joint
  test, at the unique simultaneously swapped presentation, after the exact
  velocity-reversal change of boundary variables);
* translation covariance (`MixedFixedRootCompositionThirtyThreeBShift`), zero
  at the zero test, measurability.

`Geometry.fiber_law`: for EVERY fixed bottom phase `beta` and every
measurable test, the integral over the leaf's other bottom ends of the raw
leaf law at `(beta, rest)` equals the integral over the top phase of the
explicit leaf integral at the boundary `(t, beta)`.

Nonclaims: Case 3 is not treated; no estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open Classical MeasureTheory Section14RootPhaseShift
open FixedTopContactSurface SlotZeroOutputJoint SerialOutputBoundaryChart
open HardSphere.ActualOutputNormal OpposedCCCrossBottomResidual OpposedCCJointPairSource
open ActualNativeFreeSpine RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

variable {d : ℕ}

/-! ## Generic facts -/

/-- The raw law does not depend on the genuine presentation family. -/
theorem rawBottomBoundaryKernel_presentations {M : RawIncidence}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (first second : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    schedule.definition73RawBottomBoundaryKernel first epsilon bottom =
      schedule.definition73RawBottomBoundaryKernel second epsilon bottom := by
  by_cases present : ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
      definition73BottomEndPhaseRestriction state.1 = bottom ∧
        ∀ atom, state ∈ (first atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, reads, regular⟩ := present
    have regular' := (allRegular_iff_of_presentations hpath first second epsilon state).mp
      regular
    rw [schedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact hpath first
        epsilon bottom state reads regular,
      schedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact hpath second
        epsilon bottom state reads regular']
  · have absent : ¬ ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
        definition73BottomEndPhaseRestriction state.1 = bottom ∧
          ∀ atom, state ∈ (second atom).definition73RegularContactStateSet epsilon := by
      rintro ⟨state, reads, regular⟩
      exact present ⟨state, reads,
        (allRegular_iff_of_presentations hpath first second epsilon state).mpr regular⟩
    rw [schedule.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact hpath first
        epsilon bottom present,
      schedule.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact hpath second
        epsilon bottom absent]

/-- A fixed bottom-slot edge is a bottom end. -/
theorem bottomSlot_isBottomEnd {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) (slot : Fin 2)
    (fixed : presentation.bottomEdgeAtSlot slot ∈ M.fixedEndEdges) :
    M.IsBottomEnd (presentation.bottomEdgeAtSlot slot) := by
  have form := (M.mem_fixedEndEdges _).mp fixed
  refine (M.isBottomEnd_iff _).mpr ⟨(M.mem_endEdges _).mpr ?_, Or.inr ?_⟩
  · rw [form]
    simp
  · exact ⟨presentation.bottomPortAtSlot slot, (M.mem_portsOfEdge _ _).mpr rfl,
      ((M.mem_bottomPortsAt atom _).mp (presentation.bottomPortAtSlot_mem slot)).2⟩

/-- The constant `ε^{d-1}` of the native radius factors. -/
theorem radius_ne_zero {epsilon : ℝ} (he : 0 < epsilon) :
    ENNReal.ofReal (epsilon ^ (d - 1)) ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (pow_pos he (d - 1))).ne'

theorem normalized_cancel {epsilon : ℝ} (he : 0 < epsilon) {factor : ℝ}
    (normalization : factor = (epsilon ^ (d - 1))⁻¹) {X Y : ℝ≥0∞}
    (law : ENNReal.ofReal factor * X = ENNReal.ofReal (epsilon ^ (d - 1)) * Y) :
    X = ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) * Y := by
  set c := ENNReal.ofReal (epsilon ^ (d - 1)) with c_def
  have cNonzero : c ≠ 0 := radius_ne_zero he
  have cFinite : c ≠ ∞ := ENNReal.ofReal_ne_top
  have inverse : ENNReal.ofReal factor = c⁻¹ := by
    rw [normalization, ENNReal.ofReal_inv_of_pos (pow_pos he (d - 1))]
  rw [inverse] at law
  calc X = c * (c⁻¹ * X) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel cNonzero cFinite, one_mul]
    _ = c * (c * Y) := by rw [law]
    _ = c * c * Y := by rw [mul_assoc]

/-! ## Case 1: both fixed ends serial with the bond -/

section Opposed

variable (L : MoleculeData) (lwf : L.WellFormed)
  (F G : L.incidence.Atom) (different : F ≠ G)
  (exhaustive : ∀ atom : L.incidence.Atom, atom = F ∨ atom = G)
  (presentations : L.incidence.Definition73AtomBranchPresentationFamily)
  (bond : L.incidence.Edge) (bondForm : L.incidence.edgeForm bond = .bond)
  (uniqueBond : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge = .bond → edge = bond)
  (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
  (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
  (fixed_shape : ∀ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ↔
    edge = (presentations F).topEdgeAtSlot 0 ∨ edge = (presentations G).bottomEdgeAtSlot 0)
  (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)

/-- The Case 1 ordered chart: first `F.top0`, second `G.bottom0`. -/
def opposedChart (d : ℕ) :
    Definition73FixedPhaseConfiguration d L.incidence ≃ᵐ PhasePoint d × PhasePoint d :=
  (OrientedOriginalFixedPairVolume.fixedPairChart L lwf G F presentations 0
    (fun edge => (fixed_shape edge).trans or_comm) d).trans MeasurableEquiv.prodComm

theorem opposedChart_restrict (phases : Definition73AllEdgePhaseConfiguration d L.incidence) :
    opposedChart L lwf F G presentations fixed_shape d
        (definition73RestrictFixedPhase d L.incidence phases) =
      (phases ((presentations F).topEdgeAtSlot 0), phases ((presentations G).bottomEdgeAtSlot 0)) :=
  rfl

/-- Case 1 joint profile measurability, with the test depending on the
boundary pair (the existing passive-parameter profile theorem). -/
theorem opposed_measurable_joint (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    {H : Definition73FixedPhaseConfiguration d L.incidence ×
      Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun pair : PhasePoint d × PhasePoint d =>
      OpposedCCNativeBoundaryProfile.orderedBoundaryDensity L lwf F G different exhaustive
        presentations bond bondForm uniqueBond secondBond noEmpty (canonicalSchedule lwf)
        epsilon omega0
        (fun state => H ((opposedChart L lwf F G presentations fixed_shape d).symm pair, state))
        pair) := by
  have decoder := measurable_terminalPairDecoder L lwf F G different exhaustive presentations
    bond bondForm uniqueBond secondBond noEmpty (canonicalSchedule lwf) (d := d)
  let jointTest : (PhasePoint d × PhasePoint d) × (ContactJoint d × ContactJoint d) → ℝ≥0∞ :=
    fun x => H ((opposedChart L lwf F G presentations fixed_shape d).symm x.1,
      terminalPairDecoder L lwf F G different exhaustive presentations bond bondForm uniqueBond
        secondBond noEmpty (canonicalSchedule lwf) x.2)
  have jointTestMeasurable : Measurable jointTest :=
    hH.comp (((opposedChart L lwf F G presentations fixed_shape d).symm.measurable.comp
      measurable_fst).prodMk (decoder.comp measurable_snd))
  have profile := SerialBoundaryProfileMeasurable.measurable_serial_boundary_profile epsilon
    omega0 (fun pair : PhasePoint d × PhasePoint d => pair.1) measurable_fst jointTestMeasurable
  have order : Measurable
      (fun p : ((PhasePoint d × PhasePoint d) × ℝ) × ℝ => (p.1.1, ((p.1.2, p.2), p.1.1.2))) := by
    fun_prop
  have orderedProfile := profile.comp order
  have integratedSecond := orderedProfile.lintegral_prod_right' (ν := (volume : Measure ℝ))
  have integratedFirst := integratedSecond.lintegral_prod_right' (ν := (volume : Measure ℝ))
  exact integratedFirst.const_mul _

include firstBond in
/-- **Case 1 integrated joint law, product form.** -/
theorem opposed_joint (hCF : L.incidence.atomKind F = .C) (hCG : L.incidence.atomKind G = .C)
    (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon) (omega0 : HardSphere.CollisionNormal d)
    {H : Definition73FixedPhaseConfiguration d L.incidence ×
      Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ state, H (definition73RestrictFixedPhase d L.incidence state.1, state)
        ∂(canonicalSchedule lwf).definition73ScheduledRegularJointMeasure presentations epsilon =
      ∫⁻ pair, OpposedCCNativeBoundaryProfile.orderedBoundaryDensity L lwf F G different
          exhaustive presentations bond bondForm uniqueBond secondBond noEmpty
          (canonicalSchedule lwf) epsilon omega0
          (fun state => H ((opposedChart L lwf F G presentations fixed_shape d).symm pair, state))
          pair
        ∂((volume : Measure (PhasePoint d)).prod volume) := by
  have law := OpposedCCBoundaryWeightedTest.lintegral_joint_fixed_boundary_test L lwf F G
    different exhaustive presentations bond bondForm uniqueBond firstBond secondBond fixed_shape
    noEmpty (canonicalSchedule lwf) hCF hCG hd he omega0 hH
  rw [lintegral_prod _ (opposed_measurable_joint L lwf F G different exhaustive presentations
    bond bondForm uniqueBond secondBond fixed_shape noEmpty epsilon omega0 hH).aemeasurable]
  exact law

theorem opposed_densityZero (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (pair : PhasePoint d × PhasePoint d) :
    OpposedCCNativeBoundaryProfile.orderedBoundaryDensity L lwf F G different exhaustive
        presentations bond bondForm uniqueBond secondBond noEmpty (canonicalSchedule lwf)
        epsilon omega0 (fun _ => 0) pair = 0 := by
  rw [opposed_orderedBoundaryDensity_eq]
  simp [opposedBranch, perpIntegral]

end Opposed

/-! ## Case 2: only the fixed top serial with the bond -/

section CrossBottom

variable (L : MoleculeData) (lwf : L.WellFormed)
  (F G : L.incidence.Atom) (different : F ≠ G)
  (exhaustive : ∀ atom : L.incidence.Atom, atom = F ∨ atom = G)
  (presentations : L.incidence.Definition73AtomBranchPresentationFamily)
  (bond : L.incidence.Edge) (bondForm : L.incidence.edgeForm bond = .bond)
  (uniqueBond : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge = .bond → edge = bond)
  (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
  (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
  (fixed_shape : ∀ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ↔
    edge = (presentations F).topEdgeAtSlot 0 ∨ edge = (presentations G).bottomEdgeAtSlot 1)
  (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)

include firstBond in
/-- **Case 2 integrated joint law, product form.** -/
theorem crossBottom_joint (hCF : L.incidence.atomKind F = .C)
    (hCG : L.incidence.atomKind G = .C) (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (omega0 : HardSphere.CollisionNormal d)
    {H : Definition73FixedPhaseConfiguration d L.incidence ×
      Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ state, H (definition73RestrictFixedPhase d L.incidence state.1, state)
        ∂(canonicalSchedule lwf).definition73ScheduledRegularJointMeasure presentations epsilon =
      ∫⁻ pair, OriginalCrossBottomNativeBoundaryProfile.orderedBoundaryDensity L lwf F G
          different exhaustive presentations bond bondForm uniqueBond secondBond noEmpty
          (canonicalSchedule lwf) epsilon omega0
          (fun state => H ((IncomingOMixedFixedPairVolume.fixedPairChart L lwf F G presentations
            fixed_shape d).symm pair, state))
          pair
        ∂((volume : Measure (PhasePoint d)).prod volume) := by
  have law := OriginalCrossBottomBoundaryWeightedTest.normalized_lintegral_joint_fixed_boundary_test
    L lwf F G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
    fixed_shape noEmpty (canonicalSchedule lwf) hCF hCG hd he omega0 hH
  have normalization := IncomingOMixedNormalization.associatedEpsilonFactor_eq_inv_pow d L lwf
    F G different exhaustive presentations bond bondForm uniqueBond fixed_shape noEmpty epsilon
  rw [normalized_cancel he normalization law,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  rfl

theorem crossBottom_densityZero (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (pair : PhasePoint d × PhasePoint d) :
    OriginalCrossBottomNativeBoundaryProfile.orderedBoundaryDensity L lwf F G different
        exhaustive presentations bond bondForm uniqueBond secondBond noEmpty
        (canonicalSchedule lwf) epsilon omega0 (fun _ => 0) pair = 0 := by
  rw [crossBottom_orderedBoundaryDensity_eq]
  simp [crossBottomBranch, perpIntegral, heightSphereIntegral]

end CrossBottom

/-! ## Reflected Case 2: only the fixed bottom serial with the bond -/

section CrossTop

/-- A presentation family agreeing away from `G` and simultaneously swapped
at `G` is unique. -/
theorem swapped_unique {M : RawIncidence} (G : M.Atom)
    (presentations first second : M.Definition73AtomBranchPresentationFamily)
    (firstAway : ∀ atom, atom ≠ G → first atom = presentations atom)
    (secondAway : ∀ atom, atom ≠ G → second atom = presentations atom)
    (firstSwapped : SimultaneouslySwapped (presentations G) (first G))
    (secondSwapped : SimultaneouslySwapped (presentations G) (second G)) :
    first = second := by
  funext atom
  by_cases h : atom = G
  · subst h
    obtain ⟨b1, b2, t1, t2⟩ := firstSwapped
    obtain ⟨b1', b2', t1', t2'⟩ := secondSwapped
    have ext : ∀ (q q' : M.Definition73AtomBranchPresentation atom),
        q.bottomFirst = q'.bottomFirst → q.bottomSecond = q'.bottomSecond →
          q.topFirst = q'.topFirst → q.topSecond = q'.topSecond → q = q' := by
      intro q q' e1 e2 e3 e4
      cases q
      cases q'
      simp only at e1 e2 e3 e4
      subst e1 e2 e3 e4
      rfl
    exact ext _ _ (b2.symm.trans b2') (b1.symm.trans b1') (t2.symm.trans t2')
      (t1.symm.trans t1')
  · rw [firstAway atom h, secondAway atom h]

/-- The velocity-reversed exchange of the boundary pair, `(t, β) ↦ (z1, z7)`
with `z1 = (β.x, -β.v)` and `z7 = (t.x, -t.v)`. -/
def reversedPair : PhasePoint d × PhasePoint d ≃ᵐ PhasePoint d × PhasePoint d where
  toFun q := ((q.2.1, -q.2.2), (q.1.1, -q.1.2))
  invFun q := ((q.2.1, -q.2.2), (q.1.1, -q.1.2))
  left_inv q := by simp
  right_inv q := by simp
  measurable_toFun := by
    show Measurable (fun q : PhasePoint d × PhasePoint d =>
      (((q.2.1, -q.2.2) : PhasePoint d), ((q.1.1, -q.1.2) : PhasePoint d)))
    fun_prop
  measurable_invFun := by
    show Measurable (fun q : PhasePoint d × PhasePoint d =>
      (((q.2.1, -q.2.2) : PhasePoint d), ((q.1.1, -q.1.2) : PhasePoint d)))
    fun_prop

theorem measurePreserving_reversedPair :
    MeasurePreserving (reversedPair (d := d)) ((volume : Measure (PhasePoint d)).prod volume)
      ((volume : Measure (PhasePoint d)).prod volume) := by
  have reverse : MeasurePreserving (fun z : PhasePoint d => ((z.1, -z.2) : PhasePoint d))
      (volume : Measure (PhasePoint d)) volume := by
    have h := (MeasurePreserving.id (volume : Measure (Position d))).prod
      (Measure.measurePreserving_neg (volume : Measure (Velocity d)))
    exact h
  exact (reverse.prod reverse).comp (Measure.measurePreserving_swap
    (μ := (volume : Measure (PhasePoint d))) (ν := (volume : Measure (PhasePoint d))))

variable (L : MoleculeData) (lwf : L.WellFormed)
  (F G : L.incidence.Atom) (different : F ≠ G)
  (exhaustive : ∀ atom : L.incidence.Atom, atom = F ∨ atom = G)
  (presentations swapped : L.incidence.Definition73AtomBranchPresentationFamily)
  (bond : L.incidence.Edge) (bondForm : L.incidence.edgeForm bond = .bond)
  (uniqueBond : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge = .bond → edge = bond)
  (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
  (secondBond : (presentations G).topEdgeAtSlot 1 = bond)
  (swappedSecondBond : (swapped G).topEdgeAtSlot 0 = bond)
  (fixed_shape : ∀ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ↔
    edge = (presentations F).topEdgeAtSlot 0 ∨ edge = (presentations G).bottomEdgeAtSlot 1)
  (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)

include firstBond secondBond in
/-- **Reflected Case 2 integrated joint law, product form**, at the unique
simultaneously swapped presentation. -/
theorem crossTop_joint (sameAway : ∀ atom, atom ≠ G → swapped atom = presentations atom)
    (exchanged : SimultaneouslySwapped (presentations G) (swapped G))
    (hCF : L.incidence.atomKind F = .C) (hCG : L.incidence.atomKind G = .C) (hd : 2 ≤ d)
    {epsilon : ℝ} (he : 0 < epsilon) (omega0 : HardSphere.CollisionNormal d)
    {H : Definition73FixedPhaseConfiguration d L.incidence ×
      Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ state, H (definition73RestrictFixedPhase d L.incidence state.1, state)
        ∂(canonicalSchedule lwf).definition73ScheduledRegularJointMeasure presentations epsilon =
      ∫⁻ pair, OriginalCrossTopActualDensityGain.orderedBoundaryDensity L lwf F G different
          exhaustive swapped bond bondForm uniqueBond swappedSecondBond noEmpty
          (canonicalSchedule lwf) epsilon omega0
          (fun state => H ((IncomingOMixedFixedPairVolume.fixedPairChart L lwf F G presentations
            fixed_shape d).symm pair, state))
          pair
        ∂((volume : Measure (PhasePoint d)).prod volume) := by
  obtain ⟨other, otherAway, otherExchanged, _, otherSecondBond, law⟩ :=
    OriginalCrossTopBoundarySource.exists_swapped_presentation_and_normalized_lintegral_joint_fixed_boundary_test
      L lwf F G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
      fixed_shape noEmpty hCF hCG
  have same : other = swapped := swapped_unique G presentations other swapped otherAway sameAway
    otherExchanged exchanged
  subst same
  have normalization := IncomingOMixedNormalization.associatedEpsilonFactor_eq_inv_pow d L lwf
    F G different exhaustive presentations bond bondForm uniqueBond fixed_shape noEmpty epsilon
  have source := law d hd (canonicalSchedule lwf) epsilon he omega0 H hH
  rw [normalized_cancel he normalization source,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ← (measurePreserving_reversedPair (d := d)).lintegral_comp_emb
      (reversedPair (d := d)).measurableEmbedding]
  refine lintegral_congr (fun pair => ?_)
  simp only [reversedPair, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  simp only [neg_neg, Prod.mk.eta]
  rfl

theorem crossTop_densityZero (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (pair : PhasePoint d × PhasePoint d) :
    OriginalCrossTopActualDensityGain.orderedBoundaryDensity L lwf F G different exhaustive
        swapped bond bondForm uniqueBond swappedSecondBond noEmpty (canonicalSchedule lwf)
        epsilon omega0 (fun _ => 0) pair = 0 := by
  rw [crossTop_orderedBoundaryDensity_eq]
  simp [crossTopBranch, perpIntegral, heightSphereIntegral]

end CrossTop

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
