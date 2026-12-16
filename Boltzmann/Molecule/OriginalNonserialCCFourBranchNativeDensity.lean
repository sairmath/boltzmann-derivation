module

public import Boltzmann.Molecule.OriginalNonserialCCJointBoundaryDensity

/-!
# The explicit four-branch native density of the whole original nonserial source


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, (9.42)--(9.45), with the original lower gaps in (9.23).
One actual inverse/Jacobian tolerance and one epsilon threshold are chosen
before all original geometry, tests and reference normals. The four
actual joint inverses are then chosen from the proved single-branch law.
Each density retains its true image, inverse clock power, inverse actual
residual determinant, SAME original raw test and both scalar flux integrals.

The original raw branches are disjoint and exhaustive: false owns the
zero inner product and true is strictly positive. Their weighted measures
therefore add to the whole original weighted source. The corresponding
four explicit native densities add, without requiring their target images
to be disjoint and without inserting a factor four or normalizing sphere
mass. Both original surface-radius factors c*c are retained in every term.

No unit bound, global L1, finite test, finite target mass, source law or
physical prescribed-fiber premise is added. The RN equality is native-volume
AE. Associated-epsilon normalization and physical operator identification
remain separate; native dimension-two sphere atoms are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCFourBranchNativeDensity

open MeasureTheory HardSphere NativeEquatorHemispherePartition FixedTopContactSurface
open HardSphere.NativePositionResidualDerivative
open NativeTerminalPositionJointInverse OpposedCCJointPairSource
open OriginalNonserialCCRawHemispherePartition OriginalNonserialCCJointParameterSource
open NativeJointBoundaryReordering OriginalNonserialCCJointBoundaryDensity
open scoped ENNReal

noncomputable section

private theorem map_withDensity_four_partition
    {Raw Fixed : Type*} [MeasurableSpace Raw] [MeasurableSpace Fixed]
    (source : Measure Raw) (base : Measure Fixed) (reader : Raw → Fixed)
    (hReader : Measurable reader) (Q : Raw → ℝ≥0∞)
    (raw : Bool × Bool → Raw → ℝ≥0∞) (native : Bool × Bool → Fixed → ℝ≥0∞)
    (split : Q = (raw (false, false) + raw (false, true)) +
      (raw (true, false) + raw (true, true)))
    (hRaw : ∀ choice, Measurable (raw choice))
    (hNative : ∀ choice, Measurable (native choice))
    (laws : ∀ choice, Measure.map reader (source.withDensity (raw choice)) =
      base.withDensity (native choice)) :
    Measure.map reader (source.withDensity Q) =
      base.withDensity ((native (false, false) + native (false, true)) +
        (native (true, false) + native (true, true))) := by
  rw [split,
    withDensity_add_left ((hRaw (false, false)).add (hRaw (false, true))),
    withDensity_add_left (hRaw (false, false)),
    withDensity_add_left (hRaw (true, false)),
    Measure.map_add _ _ hReader, Measure.map_add _ _ hReader,
    Measure.map_add _ _ hReader,
    laws (false, false), laws (false, true), laws (true, false), laws (true, true)]
  rw [withDensity_add_left ((hNative (false, false)).add (hNative (false, true))),
    withDensity_add_left (hNative (false, false)),
    withDensity_add_left (hNative (true, false))]

/-- Four actual joint inverses at one common tolerance and epsilon scale
give the explicit whole original ALL-fixed marginal density, with its
native RN equality. The four native summands retain their true images. -/
theorem exists_positive_scale_original_four_branch_native_density (d : ℕ) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 2 ∧
      ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
        ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
        ∀ (data : MoleculeData) (wellFormed : data.WellFormed)
          (F G : data.incidence.Atom) (different : F ≠ G)
          (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
          (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
          (bond : data.incidence.Edge)
          (bondForm : data.incidence.edgeForm bond = .bond)
          (uniqueBond : ∀ edge : data.incidence.Edge,
            data.incidence.edgeForm edge = .bond → edge = bond)
          (_firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
          (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
          (fixed_shape : ∀ edge : data.incidence.Edge,
            edge ∈ data.incidence.fixedEndEdges ↔
              edge = (presentations F).topEdgeAtSlot 0 ∨
              edge = (presentations G).bottomEdgeAtSlot 1)
          (noEmpty : ∀ edge : data.incidence.Edge,
            data.incidence.edgeForm edge ≠ .emptyEnd)
          (schedule : data.incidence.Definition73AtomLinearization)
          (_hCF : data.incidence.atomKind F = .C)
          (_hCG : data.incidence.atomKind G = .C) (_hd : 2 ≤ d)
          (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
          (_hQ : Measurable Q)
          (_support : ∀ originalState, Q originalState ≠ 0 →
            epsilon ^ RawIncidence.upsilon d ≤ |originalState.2 F - originalState.2 G| ∧
            (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
              edge ≠ edge' →
              (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
              (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
              epsilon ^ RawIncidence.upsilon d ≤
                ‖(originalState.1 edge).2 - (originalState.1 edge').2‖))
          (n0 : CollisionNormal d),
          let refF := fun choice : Bool × Bool =>
            if choice.1 then collisionNormalNeg n0 else n0
          let refG := fun choice : Bool × Bool =>
            if choice.2 then collisionNormalNeg n0 else n0
          let branch := rawHemisphereBranch data F G presentations bond n0
          let J := fun (choice : Bool × Bool) (joints : ContactJoint d × ContactJoint d) =>
            (branch choice).indicator Q
              (terminalPairDecoder data wellFormed F G different exhaustive presentations
                bond bondForm uniqueBond secondBond noEmpty schedule joints)
          let W := fun choice => parameterWeight epsilon n0 (refF choice) (refG choice) (J choice)
          let f := fun choice (p : Parameters (refF choice) (refG choice)) =>
            nativeResidualMap n0 (refF choice) (refG choice) epsilon p.2.1.1 p.2.1.2
              p.1 (0, p.2.2.1)
              ((p.2.2.2.1 : (Submodule.span ℝ {(refF choice : Velocity d)})ᗮ) : Velocity d)
              ((p.2.2.2.2 : (Submodule.span ℝ {(refG choice : Velocity d)})ᗮ) : Velocity d)
          let psi := fun choice (q : Parameters (refF choice) (refG choice) × Velocity d) =>
            (q.1, positionFamily epsilon n0 (refF choice) (refG choice) q.1 q.2)
          let A := fun choice => separatedDomain epsilon (epsilon ^ RawIncidence.upsilon d)
            delta (refF choice) (refG choice)
          let B := fun choice => psi choice '' A choice
          let chart := IncomingOMixedFixedPairVolume.fixedPairChart
            data wellFormed F G presentations fixed_shape d
          let c := ENNReal.ofReal (epsilon ^ (d - 1))
          let marginal := Measure.map
            (fun state => definition73RestrictFixedPhase d data.incidence state.1)
            ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).withDensity Q)
          let boundaryVolume :=
            (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
          (∀ choice, Measurable (psi choice) ∧ MeasurableSet (A choice) ∧
            MeasurableSet (B choice)) ∧
          ∃ inverse : ∀ choice : Bool × Bool,
              Parameters (refF choice) (refG choice) × Position d → Velocity d,
            (∀ choice, Measurable (inverse choice) ∧
              (∀ (p : Parameters (refF choice) (refG choice)) (v : Velocity d),
                (p, v) ∈ A choice →
                  inverse choice (p, positionFamily epsilon n0 (refF choice) (refG choice) p v) = v) ∧
              (∀ (p : Parameters (refF choice) (refG choice)) (x : Position d),
                (p, x) ∈ B choice → (p, inverse choice (p, x)) ∈ A choice ∧
                  positionFamily epsilon n0 (refF choice) (refG choice) p
                    (inverse choice (p, x)) = x)) ∧
            let D := fun choice => (B choice).indicator
              (fun q : Parameters (refF choice) (refG choice) × Position d =>
                (ENNReal.ofReal (|q.1.2.1.2 - q.1.2.1.1| ^ d))⁻¹ *
                  (ENNReal.ofReal |(fderiv ℝ (f choice q.1) (inverse choice q)).det|)⁻¹ *
                    W choice (q.1, inverse choice q))
            let native := fun choice (fixed : Definition73FixedPhaseConfiguration d data.incidence) =>
              c * c * orderedBoundaryDensity (refF choice) (refG choice) (D choice) (chart fixed)
            let total := (native (false, false) + native (false, true)) +
              (native (true, false) + native (true, true))
            (∀ choice, Measurable (D choice) ∧ Measurable (native choice)) ∧
              Measurable total ∧ marginal = boundaryVolume.withDensity total ∧
                marginal.rnDeriv boundaryVolume =ᵐ[boundaryVolume] total := by
  classical
  obtain ⟨delta, deltaPositive, deltaSmall, epsilon0, epsilonPositive, epsilonSmall,
      branchDensity⟩ := exists_positive_scale_original_joint_boundary_density d
  refine ⟨delta, deltaPositive, deltaSmall, epsilon0, epsilonPositive, epsilonSmall, ?_⟩
  intro epsilon he small data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule
    hCF hCG hd Q hQ support n0
  let refF := fun choice : Bool × Bool => if choice.1 then collisionNormalNeg n0 else n0
  let refG := fun choice : Bool × Bool => if choice.2 then collisionNormalNeg n0 else n0
  let branch := rawHemisphereBranch data F G presentations bond n0
  let J := fun (choice : Bool × Bool) (joints : ContactJoint d × ContactJoint d) =>
    (branch choice).indicator Q
      (terminalPairDecoder data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty schedule joints)
  let W := fun choice => parameterWeight epsilon n0 (refF choice) (refG choice) (J choice)
  let f := fun choice (p : Parameters (refF choice) (refG choice)) =>
    nativeResidualMap n0 (refF choice) (refG choice) epsilon p.2.1.1 p.2.1.2
      p.1 (0, p.2.2.1)
      ((p.2.2.2.1 : (Submodule.span ℝ {(refF choice : Velocity d)})ᗮ) : Velocity d)
      ((p.2.2.2.2 : (Submodule.span ℝ {(refG choice : Velocity d)})ᗮ) : Velocity d)
  let psi := fun choice (q : Parameters (refF choice) (refG choice) × Velocity d) =>
    (q.1, positionFamily epsilon n0 (refF choice) (refG choice) q.1 q.2)
  let A := fun choice => separatedDomain epsilon (epsilon ^ RawIncidence.upsilon d)
    delta (refF choice) (refG choice)
  let B := fun choice => psi choice '' A choice
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
  let c := ENNReal.ofReal (epsilon ^ (d - 1))
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    definition73RestrictFixedPhase d data.incidence state.1
  let boundaryVolume :=
    (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
  have one := fun choice : Bool × Bool => branchDensity epsilon he small data wellFormed
    F G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
    fixed_shape noEmpty schedule hCF hCG hd Q hQ support n0 choice
  let inverse : ∀ choice : Bool × Bool,
      Parameters (refF choice) (refG choice) × Position d → Velocity d :=
    fun choice => (one choice).2.2.2.choose
  have inverseSpec := fun choice : Bool × Bool => (one choice).2.2.2.choose_spec
  refine ⟨?_, inverse, ?_, ?_⟩
  · intro choice
    exact ⟨(one choice).1, (one choice).2.1, (one choice).2.2.1⟩
  · intro choice
    exact ⟨(inverseSpec choice).1, (inverseSpec choice).2.1,
      (inverseSpec choice).2.2.1⟩
  let D := fun choice => (B choice).indicator
    (fun q : Parameters (refF choice) (refG choice) × Position d =>
      (ENNReal.ofReal (|q.1.2.1.2 - q.1.2.1.1| ^ d))⁻¹ *
        (ENNReal.ofReal |(fderiv ℝ (f choice q.1) (inverse choice q)).det|)⁻¹ *
          W choice (q.1, inverse choice q))
  let native := fun choice (fixed : Definition73FixedPhaseConfiguration d data.incidence) =>
    c * c * orderedBoundaryDensity (refF choice) (refG choice) (D choice) (chart fixed)
  let total := (native (false, false) + native (false, true)) +
    (native (true, false) + native (true, true))
  have hD (choice : Bool × Bool) : Measurable (D choice) :=
    (inverseSpec choice).2.2.2.1
  have hNative (choice : Bool × Bool) : Measurable (native choice) :=
    (inverseSpec choice).2.2.2.2.1
  have branchLaw (choice : Bool × Bool) :
      Measure.map reader (source.withDensity ((branch choice).indicator Q)) =
        boundaryVolume.withDensity (native choice) :=
    (inverseSpec choice).2.2.2.2.2.1
  have hTotal : Measurable total :=
    ((hNative (false, false)).add (hNative (false, true))).add
      ((hNative (true, false)).add (hNative (true, true)))
  have hReader : Measurable reader :=
    (measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst
  let raw := fun choice : Bool × Bool => (branch choice).indicator Q
  have partition := raw_hemisphere_partition data F G presentations bond n0 Q source
  have hRaw (choice : Bool × Bool) : Measurable (raw choice) :=
    hQ.indicator (partition.1 choice)
  have split : Q = (raw (false, false) + raw (false, true)) +
      (raw (true, false) + raw (true, true)) :=
    funext partition.2.2.2.2.1
  have marginalLaw : Measure.map reader (source.withDensity Q) =
      boundaryVolume.withDensity total :=
    map_withDensity_four_partition source boundaryVolume reader hReader Q raw native
      split hRaw hNative branchLaw
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  change (∀ choice, Measurable (D choice) ∧ Measurable (native choice)) ∧
    Measurable total ∧ Measure.map reader (source.withDensity Q) = boundaryVolume.withDensity total ∧
    (Measure.map reader (source.withDensity Q)).rnDeriv boundaryVolume =ᵐ[boundaryVolume] total
  refine ⟨fun choice => ⟨hD choice, hNative choice⟩, hTotal, marginalLaw, ?_⟩
  rw [marginalLaw]
  exact Measure.rnDeriv_withDensity boundaryVolume hTotal

end

end Boltzmann.Molecule.OriginalNonserialCCFourBranchNativeDensity
