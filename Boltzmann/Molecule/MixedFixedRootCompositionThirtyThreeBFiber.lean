module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBLeaf

/-!
# The serial `{33B}` leaf law at every fixed bottom, and its fixed-tuple
readback

Locked arXiv:2408.07818v3, Proposition 9.3(2), Cases 1 and 2 and the stated
symmetry (printed pp. 79–81).

For a serial geometry `g` of a two-atom C–C leaf:

* `Geometry.topEdge`, `Geometry.bottomEdge`: `F`'s fixed top edge and `G`'s
  fixed bottom end; `Geometry.chart` reads a fixed tuple as the ordered pair
  (top, bottom) (`Geometry.chart_restrict`);
* `Geometry.density`: the explicit ordered native density of the case, with
  `Geometry.leafIntegral g … fixed P = g.density … P (g.chart fixed)`;
* `Geometry.fiber_law`: for EVERY bottom phase `beta`, the raw leaf law at
  `(beta, rest)` integrated over the remaining bottom ends equals the top
  integral of the density at `(t, beta)` (from `fiber_eq_of_joint`);
* `Geometry.density_congr`: the density at a boundary pair reads the test only
  on states whose fixed tuple is that pair (the existing decoder readbacks,
  off the clock diagonal and on the radial branch).

Nonclaims: Case 3 is not treated; no estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open Classical MeasureTheory Section14RootPhaseShift
open FixedTopContactSurface SlotZeroOutputJoint SerialOutputBoundaryChart FixedTopSlotSurface
open HardSphere.ActualOutputNormal HardSphere.NativeSphereExactHeightLaw
open OpposedCCCrossBottomResidual OpposedCCJointPairSource TwoContactJointReversal
open CollisionJointReversal ActualNativeFreeSpine RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

variable {d : ℕ}

/-! ## Fixed-tuple readback of the three densities -/

theorem forwardJoint_incoming_second (epsilon : ℝ) (z7 : PhasePoint d) (timeG : ℝ)
    (eta : HardSphere.CollisionNormal d) (v6 : Velocity d) :
    (forwardJoint epsilon z7 timeG eta v6).2.1.2 = z7 := rfl

theorem outputJoint_anchor (epsilon : ℝ) (anchor : PhasePoint d) (time : ℝ)
    (omega : HardSphere.CollisionNormal d) (u y : Velocity d) :
    (outputJoint epsilon anchor time omega u y).2.2.1 = anchor := rfl

theorem outputJoint_incoming_first (epsilon : ℝ) (anchor : PhasePoint d) (time : ℝ)
    (omega : HardSphere.CollisionNormal d) (u y : Velocity d) :
    (outputJoint epsilon anchor time omega u y).2.1.1 = (anchor.1 - time • (y - anchor.2), y) :=
  rfl

section Readback

variable (L : MoleculeData) (lwf : L.WellFormed)
  (F G : L.incidence.Atom) (different : F ≠ G)
  (exhaustive : ∀ atom : L.incidence.Atom, atom = F ∨ atom = G)
  (presentations : L.incidence.Definition73AtomBranchPresentationFamily)
  (bond : L.incidence.Edge) (bondForm : L.incidence.edgeForm bond = .bond)
  (uniqueBond : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge = .bond → edge = bond)
  (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)

theorem opposedBranch_congr (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    {P P' : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞}
    (anchor boundary : PhasePoint d) (timeF timeG : ℝ) (yF : Velocity d)
    (same : ∀ wF wG : Velocity d,
      P (terminalPairDecoder L lwf F G different exhaustive presentations bond bondForm
          uniqueBond secondBond noEmpty (canonicalSchedule lwf)
          (outputJoint epsilon anchor timeF (outputNormal omega0 anchor.2 yF) (yF + wF) yF,
            outputJoint epsilon
              (outputJoint epsilon anchor timeF (outputNormal omega0 anchor.2 yF)
                (yF + wF) yF).2.1.1 timeG
              (outputNormal omega0 yF boundary.2) (boundary.2 + wG) boundary.2)) =
        P' (terminalPairDecoder L lwf F G different exhaustive presentations bond bondForm
          uniqueBond secondBond noEmpty (canonicalSchedule lwf)
          (outputJoint epsilon anchor timeF (outputNormal omega0 anchor.2 yF) (yF + wF) yF,
            outputJoint epsilon
              (outputJoint epsilon anchor timeF (outputNormal omega0 anchor.2 yF)
                (yF + wF) yF).2.1.1 timeG
              (outputNormal omega0 yF boundary.2) (boundary.2 + wG) boundary.2))) :
    opposedBranch L lwf F G different exhaustive presentations bond bondForm uniqueBond
        secondBond noEmpty (canonicalSchedule lwf) epsilon omega0 P anchor boundary timeF timeG
        yF =
      opposedBranch L lwf F G different exhaustive presentations bond bondForm uniqueBond
        secondBond noEmpty (canonicalSchedule lwf) epsilon omega0 P' anchor boundary timeF timeG
        yF := by
  unfold opposedBranch
  simp only [same]

/-- **Case 1 readback**: the density reads the test only at the boundary. -/
theorem opposed_density_congr (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ↔
      edge = (presentations F).topEdgeAtSlot 0 ∨ edge = (presentations G).bottomEdgeAtSlot 0)
    (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    {P P' : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞}
    (pair : PhasePoint d × PhasePoint d)
    (same : ∀ state : Definition73AllEdgeRealAssociatedVariables d L.incidence,
      definition73RestrictFixedPhase d L.incidence state.1 =
        (opposedChart L lwf F G presentations fixed_shape d).symm pair → P state = P' state) :
    OpposedCCNativeBoundaryProfile.orderedBoundaryDensity L lwf F G different exhaustive
        presentations bond bondForm uniqueBond secondBond noEmpty (canonicalSchedule lwf)
        epsilon omega0 P pair =
      OpposedCCNativeBoundaryProfile.orderedBoundaryDensity L lwf F G different exhaustive
        presentations bond bondForm uniqueBond secondBond noEmpty (canonicalSchedule lwf)
        epsilon omega0 P' pair := by
  rw [opposed_orderedBoundaryDensity_eq, opposed_orderedBoundaryDensity_eq]
  refine congrArg (HMul.hMul (ENNReal.ofReal (epsilon ^ (d - 1)) *
    ENNReal.ofReal (epsilon ^ (d - 1)))) (lintegral_congr fun timeF => lintegral_congr_ae ?_)
  filter_upwards [(volume : Measure ℝ).ae_ne timeF] with timeG clockDifferent
  apply opposedBranch_congr
  intro wF wG
  apply same
  have reads := OpposedCCBoundaryReadback.terminalPairDecoder_restrictFixed_eq_boundary L lwf F
    G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond fixed_shape
    noEmpty (canonicalSchedule lwf) epsilon timeF timeG (Ne.symm clockDifferent) pair.1 pair.2.2
    pair.2.1
    (outputNormal omega0 pair.1.2 (recoverFirstOutput timeF timeG pair.1 pair.2.2 pair.2.1))
    (outputNormal omega0 (recoverFirstOutput timeF timeG pair.1 pair.2.2 pair.2.1) pair.2.2)
    (recoverFirstOutput timeF timeG pair.1 pair.2.2 pair.2.1 + wF) (pair.2.2 + wG)
  exact reads.2

/-- **Case 2 readback**. -/
theorem crossBottom_density_congr (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ↔
      edge = (presentations F).topEdgeAtSlot 0 ∨ edge = (presentations G).bottomEdgeAtSlot 1)
    {epsilon : ℝ} (he : 0 < epsilon) (omega0 : HardSphere.CollisionNormal d)
    {P P' : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞}
    (pair : PhasePoint d × PhasePoint d)
    (same : ∀ state : Definition73AllEdgeRealAssociatedVariables d L.incidence,
      definition73RestrictFixedPhase d L.incidence state.1 =
        (IncomingOMixedFixedPairVolume.fixedPairChart L lwf F G presentations fixed_shape
          d).symm pair → P state = P' state) :
    OriginalCrossBottomNativeBoundaryProfile.orderedBoundaryDensity L lwf F G different
        exhaustive presentations bond bondForm uniqueBond secondBond noEmpty
        (canonicalSchedule lwf) epsilon omega0 P pair =
      OriginalCrossBottomNativeBoundaryProfile.orderedBoundaryDensity L lwf F G different
        exhaustive presentations bond bondForm uniqueBond secondBond noEmpty
        (canonicalSchedule lwf) epsilon omega0 P' pair := by
  rw [crossBottom_orderedBoundaryDensity_eq, crossBottom_orderedBoundaryDensity_eq]
  refine congrArg (HMul.hMul (ENNReal.ofReal (epsilon ^ (d - 1)) *
    ENNReal.ofReal (epsilon ^ (d - 1)))) (lintegral_congr fun timeF => lintegral_congr_ae ?_)
  filter_upwards [(volume : Measure ℝ).ae_ne timeF] with timeG clockDifferent
  refine lintegral_congr fun alpha => ?_
  unfold crossBottomBranch
  split_ifs with radial
  · unfold heightSphereIntegral
    refine congrArg (HMul.hMul _) (congrArg (HMul.hMul _) (congrArg (HMul.hMul _)
      (lintegral_congr fun theta => ?_)))
    have reads := OriginalCrossBottomIncidenceFixedReadback.terminalPairDecoder_incidence_fixed_readbacks
      L lwf F G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
      fixed_shape noEmpty (canonicalSchedule lwf) omega0 omega0 he pair.1 pair.2 timeF timeG
      (Ne.symm clockDifferent) radial theta alpha
    dsimp only at reads
    unfold perpIntegral
    refine congrArg (HMul.hMul _) (lintegral_congr fun w => ?_)
    exact same _ (reads w).1
  · rfl

/-- The reflected decoder reads its fixed tuple once its two joints share
their contact phase (the existing reflected readbacks). -/
theorem reflected_fixed_reader_of_sharing
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (fixed_shape : ∀ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ↔
      edge = (presentations F).topEdgeAtSlot 0 ∨ edge = (presentations G).bottomEdgeAtSlot 1)
    (swapped : L.incidence.Definition73AtomBranchPresentationFamily)
    (sameFirst : swapped F = presentations F)
    (exchanged : SimultaneouslySwapped (presentations G) (swapped G))
    (swappedSecondBond : (swapped G).topEdgeAtSlot 0 = bond)
    (jointF jointG : ContactJoint d) (sharing : jointF.2.1.1 = jointG.2.2.1) :
    definition73RestrictFixedPhase d L.incidence
        (terminalPairDecoder L lwf F G different exhaustive swapped bond bondForm uniqueBond
          swappedSecondBond noEmpty (canonicalSchedule lwf)
          (reverseSwapJoint jointG, orientJoint 0 (reverseSwapJoint jointF))).1 =
      (IncomingOMixedFixedPairVolume.fixedPairChart L lwf F G presentations fixed_shape d).symm
        ((jointG.2.1.2.1, -jointG.2.1.2.2), (jointF.2.2.1.1, -jointF.2.2.1.2)) := by
  have sharedTop : (jointF.2.1.1, jointG.2.2.2) = jointG.2.2 := Prod.ext sharing rfl
  let rebuiltG : ContactJoint d := (jointG.1, (jointG.2.1, (jointF.2.1.1, jointG.2.2.2)))
  have rebuiltG_eq : rebuiltG = jointG := by
    dsimp only [rebuiltG]
    rw [sharedTop]
  have reads := CrossTopReflectedReadbacks.terminalPairDecoder_reflected_readbacks
    L lwf F G different exhaustive presentations bond bondForm uniqueBond
    firstBond fixed_shape noEmpty (canonicalSchedule lwf) swapped sameFirst exchanged
    swappedSecondBond jointG.2.2.2 jointF.2.2 (jointF.1, jointF.2.1) (jointG.1, jointG.2.1)
  rcases reads with ⟨_, _, _, _, _, _, _, _, _, _, fixedRead, _⟩
  change definition73RestrictFixedPhase d L.incidence
      (terminalPairDecoder L lwf F G different exhaustive swapped
        bond bondForm uniqueBond swappedSecondBond noEmpty (canonicalSchedule lwf)
        (reverseSwapJoint rebuiltG, orientJoint 0 (reverseSwapJoint jointF))).1 = _ at fixedRead
  rw [rebuiltG_eq] at fixedRead
  exact fixedRead

/-- **Reflected Case 2 readback**. -/
theorem crossTop_density_congr (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (fixed_shape : ∀ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ↔
      edge = (presentations F).topEdgeAtSlot 0 ∨ edge = (presentations G).bottomEdgeAtSlot 1)
    (swapped : L.incidence.Definition73AtomBranchPresentationFamily)
    (sameAway : ∀ atom, atom ≠ G → swapped atom = presentations atom)
    (exchanged : SimultaneouslySwapped (presentations G) (swapped G))
    (swappedSecondBond : (swapped G).topEdgeAtSlot 0 = bond)
    {epsilon : ℝ} (he : 0 < epsilon) (omega0 : HardSphere.CollisionNormal d)
    {P P' : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞}
    (pair : PhasePoint d × PhasePoint d)
    (same : ∀ state : Definition73AllEdgeRealAssociatedVariables d L.incidence,
      definition73RestrictFixedPhase d L.incidence state.1 =
        (IncomingOMixedFixedPairVolume.fixedPairChart L lwf F G presentations fixed_shape
          d).symm pair → P state = P' state) :
    OriginalCrossTopActualDensityGain.orderedBoundaryDensity L lwf F G different exhaustive
        swapped bond bondForm uniqueBond swappedSecondBond noEmpty (canonicalSchedule lwf)
        epsilon omega0 P pair =
      OriginalCrossTopActualDensityGain.orderedBoundaryDensity L lwf F G different exhaustive
        swapped bond bondForm uniqueBond swappedSecondBond noEmpty (canonicalSchedule lwf)
        epsilon omega0 P' pair := by
  rw [crossTop_orderedBoundaryDensity_eq, crossTop_orderedBoundaryDensity_eq]
  refine congrArg (HMul.hMul (ENNReal.ofReal (epsilon ^ (d - 1)) *
    ENNReal.ofReal (epsilon ^ (d - 1)))) (lintegral_congr fun timeF => lintegral_congr_ae ?_)
  filter_upwards [(volume : Measure ℝ).ae_ne timeF] with timeG clockDifferent
  refine lintegral_congr fun alpha => ?_
  unfold crossTopBranch
  split_ifs with radial
  · unfold heightSphereIntegral
    refine congrArg (HMul.hMul _) (congrArg (HMul.hMul _) (congrArg (HMul.hMul _)
      (lintegral_congr fun theta => ?_)))
    have fiber := ActualCrossBottomIncidenceFiber.forwardJoint_prescribed_anchor_readbacks
      omega0 he (pair.2.1, -pair.2.2) (pair.1.1, -pair.1.2) timeF timeG (Ne.symm clockDifferent)
      radial theta alpha
    dsimp only at fiber
    unfold perpIntegral
    refine congrArg (HMul.hMul _) (lintegral_congr fun w => ?_)
    apply same
    have anchorPosition := congrArg (fun phase : PhasePoint d => phase.1) fiber.2.2.2
    dsimp only at anchorPosition
    rw [reflected_fixed_reader_of_sharing L lwf F G different exhaustive presentations bond
      bondForm uniqueBond noEmpty firstBond fixed_shape swapped (sameAway F different) exchanged
      swappedSecondBond _ _ ?sharing]
    · rw [forwardJoint_incoming_second, outputJoint_anchor]
      simp only [neg_neg, Prod.mk.eta]
    · rw [outputJoint_incoming_first]
      exact Prod.ext (eq_sub_of_add_eq anchorPosition).symm rfl
  · rfl

end Readback

/-! ## The serial leaf API -/

section GeometryAPI

variable {L : MoleculeData} {lwf : L.WellFormed}

/-- `F`'s fixed top edge. -/
def Geometry.topEdge (g : Geometry L lwf) : L.incidence.Edge :=
  match g with
  | .bothSerial F _ _ _ presentations _ _ _ _ _ _ _ _ _ => (presentations F).topEdgeAtSlot 0
  | .topSerial F _ _ _ presentations _ _ _ _ _ _ _ _ _ => (presentations F).topEdgeAtSlot 0
  | .bottomSerial F _ _ _ presentations _ _ _ _ _ _ _ _ _ => (presentations F).topEdgeAtSlot 0

/-- `G`'s fixed bottom end. -/
def Geometry.bottomEdge (g : Geometry L lwf) : L.incidence.BottomEnd :=
  match g with
  | .bothSerial _ G _ _ presentations _ _ _ _ _ fixed_shape _ _ _ =>
      ⟨(presentations G).bottomEdgeAtSlot 0,
        bottomSlot_isBottomEnd _ 0 ((fixed_shape _).mpr (Or.inr rfl))⟩
  | .topSerial _ G _ _ presentations _ _ _ _ _ fixed_shape _ _ _ =>
      ⟨(presentations G).bottomEdgeAtSlot 1,
        bottomSlot_isBottomEnd _ 1 ((fixed_shape _).mpr (Or.inr rfl))⟩
  | .bottomSerial _ G _ _ presentations _ _ _ _ _ fixed_shape _ _ _ =>
      ⟨(presentations G).bottomEdgeAtSlot 1,
        bottomSlot_isBottomEnd _ 1 ((fixed_shape _).mpr (Or.inr rfl))⟩

/-- The ordered boundary chart: first `F`'s fixed top, second `G`'s fixed
bottom. -/
def Geometry.chart (g : Geometry L lwf) (d : ℕ) :
    Definition73FixedPhaseConfiguration d L.incidence ≃ᵐ PhasePoint d × PhasePoint d :=
  match g with
  | .bothSerial F G _ _ presentations _ _ _ _ _ fixed_shape _ _ _ =>
      opposedChart L lwf F G presentations fixed_shape d
  | .topSerial F G _ _ presentations _ _ _ _ _ fixed_shape _ _ _ =>
      IncomingOMixedFixedPairVolume.fixedPairChart L lwf F G presentations fixed_shape d
  | .bottomSerial F G _ _ presentations _ _ _ _ _ fixed_shape _ _ _ =>
      IncomingOMixedFixedPairVolume.fixedPairChart L lwf F G presentations fixed_shape d

theorem Geometry.chart_restrict (g : Geometry L lwf)
    (phases : Definition73AllEdgePhaseConfiguration d L.incidence) :
    g.chart d (definition73RestrictFixedPhase d L.incidence phases) =
      (phases g.topEdge, phases g.bottomEdge.1) := by
  cases g <;> rfl

/-- The explicit ordered native density of the serial case. -/
def Geometry.density (g : Geometry L lwf) (d : ℕ) (epsilon : ℝ)
    (omega0 : HardSphere.CollisionNormal d)
    (P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞)
    (pair : PhasePoint d × PhasePoint d) : ℝ≥0∞ :=
  match g with
  | .bothSerial F G different exhaustive presentations bond bondForm uniqueBond _ secondBond _
      noEmpty _ _ =>
      OpposedCCNativeBoundaryProfile.orderedBoundaryDensity L lwf F G different exhaustive
        presentations bond bondForm uniqueBond secondBond noEmpty (canonicalSchedule lwf)
        epsilon omega0 P pair
  | .topSerial F G different exhaustive presentations bond bondForm uniqueBond _ secondBond _
      noEmpty _ _ =>
      OriginalCrossBottomNativeBoundaryProfile.orderedBoundaryDensity L lwf F G different
        exhaustive presentations bond bondForm uniqueBond secondBond noEmpty
        (canonicalSchedule lwf) epsilon omega0 P pair
  | .bottomSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty hCF hCG =>
      OriginalCrossTopActualDensityGain.orderedBoundaryDensity L lwf F G different exhaustive
        (swappedWitness lwf F G different exhaustive presentations bond bondForm uniqueBond
          firstBond secondBond fixed_shape noEmpty hCF hCG)
        bond bondForm uniqueBond
        (swappedWitness_secondBond lwf F G different exhaustive presentations bond bondForm
          uniqueBond firstBond secondBond fixed_shape noEmpty hCF hCG)
        noEmpty (canonicalSchedule lwf) epsilon omega0 P pair

/-- The leaf integral is the density at the charted fixed tuple. -/
theorem Geometry.leafIntegral_eq (g : Geometry L lwf) (d : ℕ) (epsilon : ℝ)
    (omega0 : HardSphere.CollisionNormal d)
    (fixed : Definition73FixedPhaseConfiguration d L.incidence)
    (P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞) :
    g.leafIntegral d epsilon omega0 fixed P = g.density d epsilon omega0 P (g.chart d fixed) := by
  cases g <;> rfl

theorem swappedWitness_spec {L : MoleculeData} (lwf : L.WellFormed) (F G : L.incidence.Atom)
    (different : F ≠ G) (exhaustive : ∀ atom : L.incidence.Atom, atom = F ∨ atom = G)
    (presentations : L.incidence.Definition73AtomBranchPresentationFamily)
    (bond : L.incidence.Edge) (bondForm : L.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 1 = bond)
    (fixed_shape : ∀ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ↔
      edge = (presentations F).topEdgeAtSlot 0 ∨ edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd)
    (hCF : L.incidence.atomKind F = .C) (hCG : L.incidence.atomKind G = .C) :
    (∀ atom, atom ≠ G → swappedWitness lwf F G different exhaustive presentations bond bondForm
        uniqueBond firstBond secondBond fixed_shape noEmpty hCF hCG atom = presentations atom) ∧
      SimultaneouslySwapped (presentations G) (swappedWitness lwf F G different exhaustive
        presentations bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty hCF hCG G) :=
  ⟨(Classical.choose_spec (OriginalCrossTopBoundaryMarginal.exists_swapped_presentation_and_native_marginal
      L lwf F G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
      fixed_shape noEmpty hCF hCG)).1,
    (Classical.choose_spec (OriginalCrossTopBoundaryMarginal.exists_swapped_presentation_and_native_marginal
      L lwf F G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
      fixed_shape noEmpty hCF hCG)).2.1⟩

theorem Geometry.measurable_density (g : Geometry L lwf) (d : ℕ) (epsilon : ℝ)
    (omega0 : HardSphere.CollisionNormal d)
    {P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞} (hP : Measurable P) :
    Measurable (g.density d epsilon omega0 P) := by
  cases g with
  | bothSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty hCF hCG =>
      exact (OpposedCCNativeBoundaryProfile.measurable_boundary_densities L lwf F G different
        exhaustive presentations bond bondForm uniqueBond secondBond fixed_shape noEmpty
        (canonicalSchedule lwf) epsilon omega0 hP).1
  | topSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty hCF hCG =>
      exact (OriginalCrossBottomNativeBoundaryProfile.measurable_boundary_densities L lwf F G
        different exhaustive presentations bond bondForm uniqueBond secondBond fixed_shape noEmpty
        (canonicalSchedule lwf) epsilon omega0 hP).1
  | bottomSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty hCF hCG =>
      exact (OriginalCrossTopActualDensityGain.measurable_boundary_densities L lwf F G different
        exhaustive presentations _ bond bondForm uniqueBond _ fixed_shape noEmpty
        (canonicalSchedule lwf) epsilon omega0 hP).1

/-- **Fixed-tuple readback of the serial densities.** -/
theorem Geometry.density_congr (g : Geometry L lwf) {epsilon : ℝ} (he : 0 < epsilon)
    (omega0 : HardSphere.CollisionNormal d)
    {P P' : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞}
    (pair : PhasePoint d × PhasePoint d)
    (same : ∀ state : Definition73AllEdgeRealAssociatedVariables d L.incidence,
      definition73RestrictFixedPhase d L.incidence state.1 = (g.chart d).symm pair →
        P state = P' state) :
    g.density d epsilon omega0 P pair = g.density d epsilon omega0 P' pair := by
  cases g with
  | bothSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty hCF hCG =>
      exact opposed_density_congr L lwf F G different exhaustive presentations bond bondForm
        uniqueBond noEmpty firstBond secondBond fixed_shape epsilon omega0 pair same
  | topSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty hCF hCG =>
      exact crossBottom_density_congr L lwf F G different exhaustive presentations bond bondForm
        uniqueBond noEmpty firstBond secondBond fixed_shape he omega0 pair same
  | bottomSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty hCF hCG =>
      have spec := swappedWitness_spec lwf F G different exhaustive presentations bond bondForm
        uniqueBond firstBond secondBond fixed_shape noEmpty hCF hCG
      exact crossTop_density_congr L lwf F G different exhaustive presentations bond bondForm
        uniqueBond noEmpty firstBond fixed_shape _ spec.1 spec.2 _ he omega0 pair same

/-- **The every-bottom law of a serial `{33B}` leaf.** For EVERY phase
`beta` of `G`'s fixed bottom and every measurable test, the raw leaf law at
`(beta, rest)` integrated over the other bottom ends equals the integral over
`F`'s fixed top phase of the explicit density at `(t, beta)`. -/
theorem Geometry.fiber_law (g : Geometry L lwf) (hd : 2 ≤ d) {epsilon : ℝ}
    (he : 0 < epsilon) (omega0 : HardSphere.CollisionNormal d) (beta : PhasePoint d)
    {P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞} (hP : Measurable P) :
    ∫⁻ rest, ∫⁻ state, P state
        ∂(canonicalSchedule lwf).definition73RawBottomBoundaryKernel (canonicalFamily lwf)
          epsilon (joinAt g.bottomEdge (beta, rest)) =
      ∫⁻ t, g.density d epsilon omega0 P (t, beta) := by
  cases g with
  | bothSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty hCF hCG =>
      simp only [rawBottomBoundaryKernel_presentations (canonicalSchedule lwf)
        lwf.linePathWellFormed (canonicalFamily lwf) presentations]
      exact fiber_eq_of_joint (canonicalSchedule lwf) lwf.linePathWellFormed presentations
        epsilon _ (opposedChart L lwf F G presentations fixed_shape d) (fun _ => rfl)
        (fun Q => OpposedCCNativeBoundaryProfile.orderedBoundaryDensity L lwf F G different
          exhaustive presentations bond bondForm uniqueBond secondBond noEmpty
          (canonicalSchedule lwf) epsilon omega0 Q)
        (fun Q hQ => (OpposedCCNativeBoundaryProfile.measurable_boundary_densities L lwf F G
          different exhaustive presentations bond bondForm uniqueBond secondBond fixed_shape
          noEmpty (canonicalSchedule lwf) epsilon omega0 hQ).1)
        (opposed_densityZero L lwf F G different exhaustive presentations bond bondForm
          uniqueBond secondBond noEmpty epsilon omega0)
        (fun Q offset t b => (opposed_orderedBoundaryDensity_shift L lwf F G different exhaustive
          presentations bond bondForm uniqueBond secondBond noEmpty (canonicalSchedule lwf)
          epsilon omega0 Q t b offset).symm)
        (fun H hH => opposed_joint L lwf F G different exhaustive presentations bond bondForm
          uniqueBond firstBond secondBond fixed_shape noEmpty hCF hCG hd he omega0 hH)
        beta hP
  | topSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty hCF hCG =>
      simp only [rawBottomBoundaryKernel_presentations (canonicalSchedule lwf)
        lwf.linePathWellFormed (canonicalFamily lwf) presentations]
      exact fiber_eq_of_joint (canonicalSchedule lwf) lwf.linePathWellFormed presentations
        epsilon _ (IncomingOMixedFixedPairVolume.fixedPairChart L lwf F G presentations
          fixed_shape d) (fun _ => rfl)
        (fun Q => OriginalCrossBottomNativeBoundaryProfile.orderedBoundaryDensity L lwf F G
          different exhaustive presentations bond bondForm uniqueBond secondBond noEmpty
          (canonicalSchedule lwf) epsilon omega0 Q)
        (fun Q hQ => (OriginalCrossBottomNativeBoundaryProfile.measurable_boundary_densities L
          lwf F G different exhaustive presentations bond bondForm uniqueBond secondBond
          fixed_shape noEmpty (canonicalSchedule lwf) epsilon omega0 hQ).1)
        (crossBottom_densityZero L lwf F G different exhaustive presentations bond bondForm
          uniqueBond secondBond noEmpty epsilon omega0)
        (fun Q offset t b => (crossBottom_orderedBoundaryDensity_shift L lwf F G different
          exhaustive presentations bond bondForm uniqueBond secondBond noEmpty
          (canonicalSchedule lwf) epsilon omega0 Q t b offset).symm)
        (fun H hH => crossBottom_joint L lwf F G different exhaustive presentations bond bondForm
          uniqueBond firstBond secondBond fixed_shape noEmpty hCF hCG hd he omega0 hH)
        beta hP
  | bottomSerial F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty hCF hCG =>
      have spec := swappedWitness_spec lwf F G different exhaustive presentations bond bondForm
        uniqueBond firstBond secondBond fixed_shape noEmpty hCF hCG
      simp only [rawBottomBoundaryKernel_presentations (canonicalSchedule lwf)
        lwf.linePathWellFormed (canonicalFamily lwf) presentations]
      exact fiber_eq_of_joint (canonicalSchedule lwf) lwf.linePathWellFormed presentations
        epsilon _ (IncomingOMixedFixedPairVolume.fixedPairChart L lwf F G presentations
          fixed_shape d) (fun _ => rfl)
        (fun Q => OriginalCrossTopActualDensityGain.orderedBoundaryDensity L lwf F G different
          exhaustive _ bond bondForm uniqueBond
          (swappedWitness_secondBond lwf F G different exhaustive presentations bond bondForm
            uniqueBond firstBond secondBond fixed_shape noEmpty hCF hCG)
          noEmpty (canonicalSchedule lwf) epsilon omega0 Q)
        (fun Q hQ => (OriginalCrossTopActualDensityGain.measurable_boundary_densities L lwf F G
          different exhaustive presentations _ bond bondForm uniqueBond _ fixed_shape noEmpty
          (canonicalSchedule lwf) epsilon omega0 hQ).1)
        (crossTop_densityZero L lwf F G different exhaustive _ bond bondForm uniqueBond _ noEmpty
          epsilon omega0)
        (fun Q offset t b => (crossTop_orderedBoundaryDensity_shift L lwf F G different
          exhaustive _ bond bondForm uniqueBond _ noEmpty (canonicalSchedule lwf) epsilon omega0
          Q t b offset).symm)
        (fun H hH => crossTop_joint L lwf F G different exhaustive presentations _ bond bondForm
          uniqueBond firstBond secondBond _ fixed_shape noEmpty spec.1 spec.2 hCF hCG hd he
          omega0 hH)
        beta hP

end GeometryAPI

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
