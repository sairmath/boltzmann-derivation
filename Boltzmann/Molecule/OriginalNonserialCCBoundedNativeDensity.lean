module

public import Boltzmann.Molecule.OriginalNonserialCCNormalizedNativeDensity
public import Boltzmann.Molecule.OriginalNonserialCCPointwiseDensityBound
public import Boltzmann.Molecule.NativeOrderedDensityWindowBound
public import Boltzmann.HardSphere.NativePerpendicularSphereProfile

/-!
# A bounded explicit native density for the whole original nonserial source


Locked arXiv:2408.07818v3, Proposition 9.3(2), printed pages 78--82,
(9.23) and Case 3, (9.42)--(9.45). Retain the four actual joint inverses,
their true images, both signed clocks, the inverse clock/Jacobian factors,
and the SAME original raw branch test inside both scalar-flux integrals.
The exact associated-epsilon normalized whole marginal and native RN law
are inherited using those same explicit witnesses.

Original support gives the pointwise density bound. Integrating the two
original clock windows and the two native reference spheres bounds every
ordered branch by its literal constant two. Genuine sphere transport makes
each reference mass equal to the n0 mass; four branch bounds give eight.
No disjointness of target images, sphere normalization, dimension-two
atomlessness, source-law premise or physical prescribed-fiber assertion is
used. The source and pointwise scales are combined before all geometry,
tests, upper-speed radii and layer widths. No global L1 or finite mass is
assumed; the pointwise unit bound and original physical support are explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCBoundedNativeDensity

open MeasureTheory HardSphere FixedTopContactSurface NativeEquatorHemispherePartition
open HardSphere.NativePositionResidualDerivative NativePerpendicularSphereProfile
open NativeTerminalPositionJointInverse OpposedCCJointPairSource
open OriginalNonserialCCRawHemispherePartition OriginalNonserialCCJointParameterSource
open NativeJointBoundaryReordering OriginalNonserialCCNormalizedNativeDensity
open OriginalNonserialCCPointwiseDensityBound NativeOrderedDensityWindowBound
open scoped ENNReal

noncomputable section

/-- The explicit normalized whole density is bounded at every native fixed
coordinate. Its actual inverse and image witnesses are retained unchanged. -/
theorem exists_positive_scale_bounded_native_density (d : ℕ) (hd : 2 ≤ d) :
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
          (_hCG : data.incidence.atomKind G = .C)
          (R : ℝ) (tau : PositiveLayerWidth)
          (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
          (_hQ : Measurable Q) (_bound : ∀ state, Q state ≤ 1)
          (_support : ∀ state, Q state ≠ 0 →
            state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
            (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ R) ∧
            epsilon ^ RawIncidence.upsilon d ≤ |state.2 F - state.2 G| ∧
            (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
              edge ≠ edge' →
              (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
              (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
              epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖))
          (n0 : CollisionNormal d),
          let refF := fun choice : Bool × Bool =>
            if choice.1 then collisionNormalNeg n0 else n0
          let refG := fun choice : Bool × Bool =>
            if choice.2 then collisionNormalNeg n0 else n0
          let J := fun (choice : Bool × Bool) (joints : ContactJoint d × ContactJoint d) =>
            (rawHemisphereBranch data F G presentations bond n0 choice).indicator Q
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
          let normalizedMarginal :=
            ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) • marginal
          let boundaryVolume :=
            (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
          let S := (volume : Measure (Submodule.span ℝ {(n0 : Velocity d)})ᗮ).toSphere Set.univ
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
            let ordered := fun choice (fixed : Definition73FixedPhaseConfiguration d data.incidence) =>
              orderedBoundaryDensity (refF choice) (refG choice) (D choice) (chart fixed)
            let normalized := fun fixed => c *
              ((ordered (false, false) fixed + ordered (false, true) fixed) +
                (ordered (true, false) fixed + ordered (true, true) fixed))
            (∀ choice, Measurable (D choice) ∧ Measurable (ordered choice)) ∧
              Measurable normalized ∧
              normalizedMarginal = boundaryVolume.withDensity normalized ∧
              normalizedMarginal.rnDeriv boundaryVolume =ᵐ[boundaryVolume] normalized ∧
              ∀ fixed, normalized fixed ≤
                8 * ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d) * S ^ 2 *
                  ENNReal.ofReal (2 * R) ^ 4 * ENNReal.ofReal (tau.1 : ℝ) ^ 2 := by
  classical
  obtain ⟨delta, deltaPositive, deltaSmall, sourceScale, sourcePositive, sourceSmall,
      density⟩ := exists_positive_scale_original_normalized_native_density d
  obtain ⟨pointwiseScale, pointwisePositive, _pointwiseSmall, pointwise⟩ :=
    exists_positive_scale_pointwise_density_le d hd
  refine ⟨delta, deltaPositive, deltaSmall, min sourceScale pointwiseScale,
    lt_min sourcePositive pointwisePositive, (min_le_left _ _).trans sourceSmall, ?_⟩
  intro epsilon he small data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule
    hCF hCG R tau Q hQ bound support n0
  have smallSource : epsilon ≤ sourceScale := small.trans (min_le_left _ _)
  have smallPointwise : epsilon ≤ pointwiseScale := small.trans (min_le_right _ _)
  obtain ⟨inverse, inverseReads, densityFacts⟩ := density epsilon he smallSource data
    wellFormed F G different exhaustive presentations bond bondForm uniqueBond firstBond
    secondBond fixed_shape noEmpty schedule hCF hCG hd Q hQ
    (fun state nonzero => (support state nonzero).2.2) n0
  refine ⟨inverse, inverseReads, densityFacts.1, densityFacts.2.1,
    densityFacts.2.2.1, densityFacts.2.2.2, ?_⟩
  let refF := fun choice : Bool × Bool => if choice.1 then collisionNormalNeg n0 else n0
  let refG := fun choice : Bool × Bool => if choice.2 then collisionNormalNeg n0 else n0
  let J := fun (choice : Bool × Bool) (joints : ContactJoint d × ContactJoint d) =>
    (rawHemisphereBranch data F G presentations bond n0 choice).indicator Q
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
  let D := fun choice => (B choice).indicator
    (fun q : Parameters (refF choice) (refG choice) × Position d =>
      (ENNReal.ofReal (|q.1.2.1.2 - q.1.2.1.1| ^ d))⁻¹ *
        (ENNReal.ofReal |(fderiv ℝ (f choice q.1) (inverse choice q)).det|)⁻¹ *
          W choice (q.1, inverse choice q))
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
  let ordered := fun choice (fixed : Definition73FixedPhaseConfiguration d data.incidence) =>
    orderedBoundaryDensity (refF choice) (refG choice) (D choice) (chart fixed)
  let c := ENNReal.ofReal (epsilon ^ (d - 1))
  let gamma := epsilon ^ RawIncidence.upsilon d
  let S := (volume : Measure (Submodule.span ℝ {(n0 : Velocity d)})ᗮ).toSphere Set.univ
  let K := ENNReal.ofReal gamma * S ^ 2 *
    ENNReal.ofReal (2 * R) ^ 4 * ENNReal.ofReal (tau.1 : ℝ) ^ 2
  have sphereMass (ref : CollisionNormal d) :
      (volume : Measure (Submodule.span ℝ {(ref : Velocity d)})ᗮ).toSphere Set.univ = S := by
    have transported :=
      (measurePreserving_perpendicularSphereReflection n0 ref).measure_preimage_equiv Set.univ
    simpa only [Set.preimage_univ] using transported.symm
  have oneBranch (choice : Bool × Bool)
      (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
      c * ordered choice fixed ≤ 2 * K := by
    have pointBound := pointwise epsilon he smallPointwise data wellFormed F G different
      exhaustive presentations bond bondForm uniqueBond firstBond secondBond fixed_shape
      noEmpty schedule R tau Q bound support n0 choice (inverse choice) (B choice)
    have integrated := scaled_orderedBoundaryDensity_le_clock_window
      (refF choice) (refG choice) tau (data.layers.atomLayer F).1 (data.layers.atomLayer G).1
      c (2 * ENNReal.ofReal gamma * ENNReal.ofReal (2 * R) ^ 4)
      ENNReal.ofReal_ne_top (D choice) pointBound (chart fixed)
    rw [sphereMass (refF choice), sphereMass (refG choice)] at integrated
    have coefficientIdentity :
        (2 * ENNReal.ofReal gamma * ENNReal.ofReal (2 * R) ^ 4 : ℝ≥0∞) * S * S *
          ENNReal.ofReal (tau.1 : ℝ) ^ 2 = 2 * K := by
      simp only [K, pow_two]
      ac_rfl
    exact integrated.trans_eq coefficientIdentity
  intro fixed
  change c * ((ordered (false, false) fixed + ordered (false, true) fixed) +
    (ordered (true, false) fixed + ordered (true, true) fixed)) ≤ _
  calc
    _ = (c * ordered (false, false) fixed + c * ordered (false, true) fixed) +
        (c * ordered (true, false) fixed + c * ordered (true, true) fixed) := by
      rw [mul_add, mul_add, mul_add]
    _ ≤ (2 * K + 2 * K) + (2 * K + 2 * K) :=
      add_le_add (add_le_add (oneBranch (false, false) fixed) (oneBranch (false, true) fixed))
        (add_le_add (oneBranch (true, false) fixed) (oneBranch (true, true) fixed))
    _ = 8 * K := by
      simp only [← add_mul]
      norm_num
    _ = _ := by
      dsimp only [K, gamma, S]
      simp only [mul_assoc]

end

end Boltzmann.Molecule.OriginalNonserialCCBoundedNativeDensity
