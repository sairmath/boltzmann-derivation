module

public import Boltzmann.Molecule.OriginalFreeUpsilonBranchBoundarySourceGain
public import Boltzmann.HardSphere.NativePerpendicularSphereProfile

/-!
# Whole original source gain at every printed exponent


Locked Proposition9.3(2), printed78--82, (9.23),(9.44)--(9.45).
Four disjoint sign indicators partition the SAME full raw Q on the
unchanged original scheduled regular joint measure. Zero inner products
belong to the nonpositive branches, not to two overlapping branches.
The exact native perpendicular-sphere measure-preserving reflection
identifies all reference sphere masses, including the d=2 atoms.
Four branch coefficients two give eight without a finite-H premise.
The dimension-only scale precedes every free real upsilon in the printed
range and all original geometry/tests. Original clocks, scalar-window
power four, layer-width power two, fixed ends and associated epsilon
normalization remain unchanged. No termwise estimate follows from an
aggregate identity: each branch is bounded before exact finite addition.
Logarithmic absorption, signed/RN and physical-fiber laws remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalFreeUpsilonBoundarySourceGain

open MeasureTheory Set HardSphere NativePerpendicularSphereProfile
open OriginalNonserialCCRawHemispherePartition
open scoped ENNReal

noncomputable section

/-- The actual whole normalized source has the native boundary gain with
coefficient eight, obtained from its four disjoint original raw branches. -/
theorem exists_positive_scale_boundary_source_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
      ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)) →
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
          epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G| ∧
          (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
            edge ≠ edge' →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
            epsilon ^ upsilon ≤
              ‖(originalState.1 edge).2 - (originalState.1 edge').2‖))
        (H : Definition73FixedPhaseConfiguration d data.incidence → ℝ≥0∞)
        (_hH : Measurable H) (n0 : CollisionNormal d),
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
          (∫⁻ raw, Q raw * H (definition73RestrictFixedPhase d data.incidence raw.1)
            ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ≤
          8 * ENNReal.ofReal (epsilon ^ upsilon) *
            ((volume : Measure (Submodule.span ℝ {(n0 : Velocity d)})ᗮ).toSphere Set.univ) ^ 2 *
            ENNReal.ofReal (2 * R) ^ 4 * ENNReal.ofReal (tau.1 : ℝ) ^ 2 *
            ∫⁻ fixed, H fixed
              ∂(volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) := by
  obtain ⟨epsilon0, positive, atMostOne, branchGain⟩ :=
    OriginalFreeUpsilonBranchBoundarySourceGain.exists_positive_scale_branch_boundary_source_le d hd
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon he small upsilon hupsilon data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule hCF hCG
    tau R Q hQ bound support H hH n0
  classical
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let factor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon)
  let T := fun raw : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    Q raw * H (definition73RestrictFixedPhase d data.incidence raw.1)
  let branch := rawHemisphereBranch data F G presentations bond n0
  let I := fun choice : Bool × Bool => ∫⁻ raw, (branch choice).indicator T raw ∂source
  let S := (volume : Measure (Submodule.span ℝ {(n0 : Velocity d)})ᗮ).toSphere Set.univ
  let K := ENNReal.ofReal (epsilon ^ upsilon) * S ^ 2 *
    ENNReal.ofReal (2 * R) ^ 4 * ENNReal.ofReal (tau.1 : ℝ) ^ 2 *
    ∫⁻ fixed, H fixed
      ∂(volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
  have sphereMass (ref : CollisionNormal d) :
      (volume : Measure (Submodule.span ℝ {(ref : Velocity d)})ᗮ).toSphere Set.univ = S := by
    have transported :=
      (measurePreserving_perpendicularSphereReflection n0 ref).measure_preimage_equiv Set.univ
    simpa only [Set.preimage_univ] using transported.symm
  have oneBranch (choice : Bool × Bool) : factor * I choice ≤ 2 * K := by
    have actual := branchGain epsilon he small upsilon hupsilon data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty
      schedule hCF hCG tau R Q hQ bound support H hH n0 choice
    dsimp only at actual
    rw [sphereMass (if choice.1 then collisionNormalNeg n0 else n0),
      sphereMass (if choice.2 then collisionNormalNeg n0 else n0)] at actual
    simpa only [K, pow_two, mul_assoc] using actual
  have split : (∫⁻ raw, T raw ∂source) =
      (I (false, false) + I (false, true)) + (I (true, false) + I (true, true)) :=
    (raw_hemisphere_partition data F G presentations bond n0 T source).2.2.2.2.2
  change factor * (∫⁻ raw, T raw ∂source) ≤ _
  calc
    _ = (factor * I (false, false) + factor * I (false, true)) +
        (factor * I (true, false) + factor * I (true, true)) := by
      rw [split, mul_add, mul_add, mul_add]
    _ ≤ (2 * K + 2 * K) + (2 * K + 2 * K) :=
      add_le_add (add_le_add (oneBranch (false, false)) (oneBranch (false, true)))
        (add_le_add (oneBranch (true, false)) (oneBranch (true, true)))
    _ = 8 * K := by
      simp only [← add_mul]
      norm_num
    _ = _ := by
      dsimp only [K, S]
      simp only [mul_assoc]

end

end Boltzmann.Molecule.OriginalFreeUpsilonBoundarySourceGain
