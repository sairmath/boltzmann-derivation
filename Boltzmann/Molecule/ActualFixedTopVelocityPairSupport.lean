module

public import Boltzmann.Molecule.Definition73FixedTopContactSupport
public import Boltzmann.Molecule.Definition92ActualVelocityPairReadbacks

/-!
# Original velocity-pair identities on every actual fixed-top source


Locked Proposition 9.2(1), (9.14) and (9.21), complete printed pages
75--78. The actual retained-fixed-top kernel satisfies the original
contact equations at EVERY supplied fixed tuple and every original atom.
Those equations, not a restriction of an ambient almost-everywhere law,
give the literal C cross/serial/relative pair identities below.

The contact radius normalizes the actual normal. Reconstructing the
original incoming angular pair permits reuse of the proved collision
algebra, including its reflection isometry; no angular source identity or
new collision-norm premise is introduced. Original phases, signed clocks,
port labels and the exact source measure are unchanged.

The O conclusion covers only the four legal nonserial pairs: the two
cross pairs, the incoming pair and the outgoing pair. It does not infer a
gain for the excluded serial pairs. Arbitrary atom counts and dimensions
are retained; no singleton, top-shape, finite-mass, test-function or L1
premise is needed. These are source-AE equalities, not new integral bounds,
pointwise identities off contact, or full Proposition 9.2/Section 6 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedTopVelocityPairSupport

open MeasureTheory RetainedFixedTopDisintegration

noncomputable section

private theorem serialOutput_C_contact_velocity_pairs
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (p : ℝ × (PhasePoint d × PhasePoint d))
    (radius : ‖p.2.1.1 - p.2.2.1 + p.1 • (p.2.1.2 - p.2.2.2)‖ = epsilon) :
    let q := definition73SerialOutput .C epsilon p
    ‖q.2.2 - p.2.1.2‖ = ‖q.1.2 - p.2.2.2‖ ∧
      ‖q.2.2 - p.2.2.2‖ = ‖q.1.2 - p.2.1.2‖ ∧
      ‖p.2.1.2 - p.2.2.2‖ = ‖q.1.2 - q.2.2‖ := by
  let omega : HardSphere.CollisionNormal d :=
    ⟨definition73ContactNormal epsilon p, by
      change dist (definition73ContactNormal epsilon p) 0 = 1
      rw [dist_zero_right]
      exact norm_definition73ContactNormal he p radius⟩
  have angular_input :
      (p.2.1.1 + p.1 • (p.2.1.2 - p.2.2.2) -
        epsilon • (omega : Velocity d), p.2.2.2) = p.2.2 := by
    apply Prod.ext
    · change p.2.1.1 + p.1 • (p.2.1.2 - p.2.2.2) -
        epsilon • (epsilon⁻¹ •
          (p.2.1.1 - p.2.2.1 + p.1 • (p.2.1.2 - p.2.2.2))) = p.2.2.1
      rw [← mul_smul, mul_inv_cancel₀ he.ne', one_smul]
      module
    · rfl
  have pairs := ActualVelocityPairReadbacks.serialOutput_C_angular_remaining_velocity_pairs
    he p.2.1 p.1 omega p.2.2.2
  rw [angular_input] at pairs
  dsimp only at pairs ⊢
  refine ⟨?_, ?_, pairs.2.2.2.2.symm⟩
  · calc
      _ = ‖p.2.1.2 - (definition73SerialOutput .C epsilon p).2.2‖ :=
        norm_sub_rev _ _
      _ = ‖p.2.2.2 - (definition73SerialOutput .C epsilon p).1.2‖ := pairs.1.symm
      _ = _ := norm_sub_rev _ _
  · calc
      _ = ‖p.2.2.2 - (definition73SerialOutput .C epsilon p).2.2‖ :=
        norm_sub_rev _ _
      _ = ‖p.2.1.2 - (definition73SerialOutput .C epsilon p).1.2‖ := pairs.2.2.1
      _ = _ := norm_sub_rev _ _

/-- At each actual fixed-top tuple, the original C cross, serial and
bottom-relative norms equal their literal top-representative norms.
The original contact premise is derived from the actual source itself. -/
theorem retainedFixedTopKernel_ae_C_velocity_pairs
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedTopPhase d M)
    (atom : M.Atom) (hC : M.atomKind atom = .C) :
    ∀ᵐ state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed,
      ‖(state.1 ((presentations atom).topEdgeAtSlot 1)).2 -
          (state.1 ((presentations atom).bottomEdgeAtSlot 0)).2‖ =
        ‖(state.1 ((presentations atom).topEdgeAtSlot 0)).2 -
          (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖ ∧
      ‖(state.1 ((presentations atom).topEdgeAtSlot 1)).2 -
          (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖ =
        ‖(state.1 ((presentations atom).topEdgeAtSlot 0)).2 -
          (state.1 ((presentations atom).bottomEdgeAtSlot 0)).2‖ ∧
      ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖ =
        ‖(state.1 ((presentations atom).topEdgeAtSlot 0)).2 -
          (state.1 ((presentations atom).topEdgeAtSlot 1)).2‖ := by
  filter_upwards [FixedTopContactSupport.retainedFixedTopKernel_ae_contact
    schedule hpath presentations he fixed] with state regular
  let p := (state.2 atom, (presentations atom).incomingPhasePair state.1)
  have radius : ‖p.2.1.1 - p.2.2.1 + p.1 • (p.2.1.2 - p.2.2.2)‖ = epsilon :=
    (regular atom).2.1
  have output : (presentations atom).outgoingPhasePair state.1 =
      definition73SerialOutput .C epsilon p := by
    simpa only [p, hC] using (regular atom).2.2
  change
    ‖((presentations atom).outgoingPhasePair state.1).2.2 - p.2.1.2‖ =
      ‖((presentations atom).outgoingPhasePair state.1).1.2 - p.2.2.2‖ ∧
    ‖((presentations atom).outgoingPhasePair state.1).2.2 - p.2.2.2‖ =
      ‖((presentations atom).outgoingPhasePair state.1).1.2 - p.2.1.2‖ ∧
    ‖p.2.1.2 - p.2.2.2‖ =
      ‖((presentations atom).outgoingPhasePair state.1).1.2 -
        ((presentations atom).outgoingPhasePair state.1).2.2‖
  rw [output]
  exact serialOutput_C_contact_velocity_pairs he p radius

/-- At each actual fixed-top tuple, both allowed O cross-pair norms and
the bottom-pair norm equal the top-pair norm. No serial-pair gain is stated. -/
theorem retainedFixedTopKernel_ae_O_nonserial_velocity_pairs
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedTopPhase d M)
    (atom : M.Atom) (hO : M.atomKind atom = .O) :
    ∀ᵐ state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed,
      ‖(state.1 ((presentations atom).topEdgeAtSlot 0)).2 -
          (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖ =
        ‖(state.1 ((presentations atom).topEdgeAtSlot 0)).2 -
          (state.1 ((presentations atom).topEdgeAtSlot 1)).2‖ ∧
      ‖(state.1 ((presentations atom).topEdgeAtSlot 1)).2 -
          (state.1 ((presentations atom).bottomEdgeAtSlot 0)).2‖ =
        ‖(state.1 ((presentations atom).topEdgeAtSlot 0)).2 -
          (state.1 ((presentations atom).topEdgeAtSlot 1)).2‖ ∧
      ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖ =
        ‖(state.1 ((presentations atom).topEdgeAtSlot 0)).2 -
          (state.1 ((presentations atom).topEdgeAtSlot 1)).2‖ := by
  filter_upwards [FixedTopContactSupport.retainedFixedTopKernel_ae_contact
    schedule hpath presentations he fixed] with state regular
  have output : (presentations atom).outgoingPhasePair state.1 =
      (presentations atom).incomingPhasePair state.1 := by
    simpa only [hO, definition73SerialOutput] using (regular atom).2.2
  change
    ‖((presentations atom).outgoingPhasePair state.1).1.2 -
        ((presentations atom).incomingPhasePair state.1).2.2‖ =
      ‖((presentations atom).outgoingPhasePair state.1).1.2 -
        ((presentations atom).outgoingPhasePair state.1).2.2‖ ∧
    ‖((presentations atom).outgoingPhasePair state.1).2.2 -
        ((presentations atom).incomingPhasePair state.1).1.2‖ =
      ‖((presentations atom).outgoingPhasePair state.1).1.2 -
        ((presentations atom).outgoingPhasePair state.1).2.2‖ ∧
    ‖((presentations atom).incomingPhasePair state.1).1.2 -
        ((presentations atom).incomingPhasePair state.1).2.2‖ =
      ‖((presentations atom).outgoingPhasePair state.1).1.2 -
        ((presentations atom).outgoingPhasePair state.1).2.2‖
  rw [output]
  exact ⟨rfl, norm_sub_rev _ _, rfl⟩

end

end Boltzmann.Molecule.ActualFixedTopVelocityPairSupport
