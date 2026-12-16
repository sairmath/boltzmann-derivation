module

public import Boltzmann.Molecule.OriginalNonserialCCFourBranchNativeDensity
public import Boltzmann.Molecule.Definition93IncomingOMixedNormalization

/-!
# Exact associated-epsilon normalization of the four original native densities


Locked arXiv:2408.07818v3, Definition 7.3(4), printed pages 64--65,
and Proposition 9.3(2), Case 3, printed pages 81--82, (9.42)--(9.45).
Use the same four actual joint inverses and true-image densities supplied
by the original unnormalized four-branch theorem. The original fixed labels
remain F.top0/G.bottom1 and the bond remains F.bottom1=G.top0.

The actual associated-epsilon factor is c inverse, where c=ofReal(epsilon^(d-1)).
It cancels exactly one of the two surface-radius factors in each branch.
The normalized whole marginal therefore has density c times the sum of
the four actual ordered densities. The four target images need not be
disjoint; no numerical factor four or native sphere normalization is inserted.

The tolerance and epsilon threshold are unchanged and precede all original
geometry and tests. Infinite nonnegative tests are allowed. No unit bound,
upper-speed/time-window support, L1, finite mass, supplied measure equality
or physical prescribed-fiber premise is added. The RN conclusion is native
ALL-fixed-volume AE and is not a physical conditional-operator identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCNormalizedNativeDensity

open MeasureTheory HardSphere FixedTopContactSurface NativeEquatorHemispherePartition
open HardSphere.NativePositionResidualDerivative
open NativeTerminalPositionJointInverse OpposedCCJointPairSource
open OriginalNonserialCCRawHemispherePartition OriginalNonserialCCJointParameterSource
open NativeJointBoundaryReordering OriginalNonserialCCFourBranchNativeDensity
open scoped ENNReal

noncomputable section

/-- The genuine original associated factor normalizes the explicit four
chosen inverse densities, retaining their actual image and Jacobian formulas. -/
theorem exists_positive_scale_original_normalized_native_density (d : ℕ) :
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
              normalizedMarginal.rnDeriv boundaryVolume =ᵐ[boundaryVolume] normalized := by
  classical
  obtain ⟨delta, deltaPositive, deltaSmall, epsilon0, epsilonPositive, epsilonSmall,
      density⟩ := exists_positive_scale_original_four_branch_native_density d
  refine ⟨delta, deltaPositive, deltaSmall, epsilon0, epsilonPositive, epsilonSmall, ?_⟩
  intro epsilon he small data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule
    hCF hCG hd Q hQ support n0
  have original := density epsilon he small data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty
    schedule hCF hCG hd Q hQ support n0
  obtain ⟨inverse, inverseReads, densityFacts⟩ := original.2
  refine ⟨inverse, inverseReads, ?_⟩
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
  let native := fun choice (fixed : Definition73FixedPhaseConfiguration d data.incidence) =>
    c * c * ordered choice fixed
  let total := (native (false, false) + native (false, true)) +
    (native (true, false) + native (true, true))
  let normalized := fun fixed => c *
    ((ordered (false, false) fixed + ordered (false, true) fixed) +
      (ordered (true, false) fixed + ordered (true, true) fixed))
  let marginal := Measure.map
    (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      definition73RestrictFixedPhase d data.incidence state.1)
    ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).withDensity Q)
  let boundaryVolume :=
    (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
  have hD (choice : Bool × Bool) : Measurable (D choice) := (densityFacts.1 choice).1
  have hOrdered (choice : Bool × Bool) : Measurable (ordered choice) :=
    (measurable_orderedBoundaryDensity_and_pairing
      (refF choice) (refG choice) (hD choice)).1.comp chart.measurable
  have hNormalized : Measurable normalized := measurable_const.mul
    (((hOrdered (false, false)).add (hOrdered (false, true))).add
      ((hOrdered (true, false)).add (hOrdered (true, true))))
  have hTotal : Measurable total := densityFacts.2.1
  have marginalLaw : marginal = boundaryVolume.withDensity total := densityFacts.2.2.1
  have cPositive : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (pow_pos he _)
  have cFinite : c ≠ ∞ := ENNReal.ofReal_ne_top
  have factor : ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) =
      c⁻¹ := by
    rw [IncomingOMixedNormalization.associatedEpsilonFactor_eq_inv_pow d data wellFormed
      F G different exhaustive presentations bond bondForm uniqueBond fixed_shape noEmpty epsilon]
    exact ENNReal.ofReal_inv_of_pos (pow_pos he _)
  have cancel (x : ℝ≥0∞) : c⁻¹ * (c * c * x) = c * x := by
    calc
      _ = (c⁻¹ * c) * (c * x) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel cPositive cFinite, one_mul]
  have scaled : c⁻¹ • total = normalized := by
    funext fixed
    change c⁻¹ * ((c * c * ordered (false, false) fixed +
      c * c * ordered (false, true) fixed) +
      (c * c * ordered (true, false) fixed + c * c * ordered (true, true) fixed)) = _
    simp only [mul_add, cancel, normalized]
  have normalizedLaw :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) • marginal =
        boundaryVolume.withDensity normalized := by
    rw [factor, marginalLaw, ← withDensity_smul c⁻¹ hTotal, scaled]
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  refine ⟨fun choice => ⟨hD choice, hOrdered choice⟩, hNormalized, normalizedLaw, ?_⟩
  rw [normalizedLaw]
  exact Measure.rnDeriv_withDensity boundaryVolume hNormalized

end

end Boltzmann.Molecule.OriginalNonserialCCNormalizedNativeDensity
