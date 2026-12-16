module

public import Boltzmann.Molecule.Definition73FixedTopContactSupport
public import Boltzmann.Molecule.Definition92ActualAngularPositionPairIdentities

/-!
# Original position-pair identities on every actual fixed-top source


Locked arXiv:2408.07818v3, original contact equations (9.1), the
position-pair alternative of (9.14), and its proof after (9.21), printed
75--78. The actual retained-fixed-top kernel supplies original contact
at EVERY fixed tuple and every original atom. Reconstructing its genuine
incoming angular pair permits reuse of the proved POSITION identities.
No velocity-norm identity is substituted for a position identity.

For C, the second serial position gap equals the first serial gap and
the second cross gap equals the first cross gap. No equality between
the C bottom-pair and top-pair position gaps is asserted: unlike the
corresponding velocity norms, those position gaps generally differ.
For O, the two legal cross pairs and bottom pair equal the top pair;
together with the top pair itself these are exactly the four legal
nonserial pairs. Neither excluded O serial pair is included.

All original edges, presentations and signed atom clocks remain on the
same actual source. Arbitrary atom counts and dimensions are retained.
There is no singleton/top-shape, finite-mass, supplied source law,
ambient-AE restriction, test-function or integrability premise, and no
new bound, physical profile or full Proposition9.2 closure claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedTopPositionPairSupport

open MeasureTheory RetainedFixedTopDisintegration

noncomputable section

private theorem serialOutput_C_contact_position_pairs
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (p : ℝ × (PhasePoint d × PhasePoint d))
    (radius : ‖p.2.1.1 - p.2.2.1 + p.1 • (p.2.1.2 - p.2.2.2)‖ = epsilon) :
    let q := definition73SerialOutput .C epsilon p
    ‖q.2.1 - p.2.2.1‖ = ‖q.1.1 - p.2.1.1‖ ∧
      ‖q.2.1 - p.2.1.1‖ = ‖q.1.1 - p.2.2.1‖ := by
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
  have pairs := ActualAngularPositionPairIdentities.serialOutput_C_angular_remaining_position_pairs
    he p.2.1 p.1 omega p.2.2.2
  rw [angular_input] at pairs
  dsimp only at pairs ⊢
  constructor
  · calc
      _ = ‖p.2.2.1 - (definition73SerialOutput .C epsilon p).2.1‖ :=
        norm_sub_rev _ _
      _ = ‖p.2.1.1 - (definition73SerialOutput .C epsilon p).1.1‖ := pairs.1
      _ = _ := norm_sub_rev _ _
  · calc
      _ = ‖p.2.1.1 - (definition73SerialOutput .C epsilon p).2.1‖ :=
        norm_sub_rev _ _
      _ = ‖p.2.2.1 - (definition73SerialOutput .C epsilon p).1.1‖ := pairs.2.symm
      _ = _ := norm_sub_rev _ _

/-- At every actual fixed-top tuple, the original C second serial and
second cross position gaps equal the corresponding first gaps. -/
theorem retainedFixedTopKernel_ae_C_position_pairs
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedTopPhase d M)
    (atom : M.Atom) (hC : M.atomKind atom = .C) :
    ∀ᵐ state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed,
      ‖(state.1 ((presentations atom).topEdgeAtSlot 1)).1 -
          (state.1 ((presentations atom).bottomEdgeAtSlot 1)).1‖ =
        ‖(state.1 ((presentations atom).topEdgeAtSlot 0)).1 -
          (state.1 ((presentations atom).bottomEdgeAtSlot 0)).1‖ ∧
      ‖(state.1 ((presentations atom).topEdgeAtSlot 1)).1 -
          (state.1 ((presentations atom).bottomEdgeAtSlot 0)).1‖ =
        ‖(state.1 ((presentations atom).topEdgeAtSlot 0)).1 -
          (state.1 ((presentations atom).bottomEdgeAtSlot 1)).1‖ := by
  filter_upwards [FixedTopContactSupport.retainedFixedTopKernel_ae_contact
    schedule hpath presentations he fixed] with state regular
  let p := (state.2 atom, (presentations atom).incomingPhasePair state.1)
  have radius : ‖p.2.1.1 - p.2.2.1 + p.1 • (p.2.1.2 - p.2.2.2)‖ = epsilon :=
    (regular atom).2.1
  have output : (presentations atom).outgoingPhasePair state.1 =
      definition73SerialOutput .C epsilon p := by
    simpa only [p, hC] using (regular atom).2.2
  change
    ‖((presentations atom).outgoingPhasePair state.1).2.1 - p.2.2.1‖ =
      ‖((presentations atom).outgoingPhasePair state.1).1.1 - p.2.1.1‖ ∧
    ‖((presentations atom).outgoingPhasePair state.1).2.1 - p.2.1.1‖ =
      ‖((presentations atom).outgoingPhasePair state.1).1.1 - p.2.2.1‖
  rw [output]
  exact serialOutput_C_contact_position_pairs he p radius

/-- At every actual fixed-top tuple, both legal O cross position gaps
and the bottom gap equal the top gap. No excluded serial gap is used. -/
theorem retainedFixedTopKernel_ae_O_nonserial_position_pairs
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedTopPhase d M)
    (atom : M.Atom) (hO : M.atomKind atom = .O) :
    ∀ᵐ state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed,
      ‖(state.1 ((presentations atom).topEdgeAtSlot 0)).1 -
          (state.1 ((presentations atom).bottomEdgeAtSlot 1)).1‖ =
        ‖(state.1 ((presentations atom).topEdgeAtSlot 0)).1 -
          (state.1 ((presentations atom).topEdgeAtSlot 1)).1‖ ∧
      ‖(state.1 ((presentations atom).topEdgeAtSlot 1)).1 -
          (state.1 ((presentations atom).bottomEdgeAtSlot 0)).1‖ =
        ‖(state.1 ((presentations atom).topEdgeAtSlot 0)).1 -
          (state.1 ((presentations atom).topEdgeAtSlot 1)).1‖ ∧
      ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).1 -
          (state.1 ((presentations atom).bottomEdgeAtSlot 1)).1‖ =
        ‖(state.1 ((presentations atom).topEdgeAtSlot 0)).1 -
          (state.1 ((presentations atom).topEdgeAtSlot 1)).1‖ := by
  filter_upwards [FixedTopContactSupport.retainedFixedTopKernel_ae_contact
    schedule hpath presentations he fixed] with state regular
  have output : (presentations atom).outgoingPhasePair state.1 =
      (presentations atom).incomingPhasePair state.1 := by
    simpa only [hO, definition73SerialOutput] using (regular atom).2.2
  change
    ‖((presentations atom).outgoingPhasePair state.1).1.1 -
        ((presentations atom).incomingPhasePair state.1).2.1‖ =
      ‖((presentations atom).outgoingPhasePair state.1).1.1 -
        ((presentations atom).outgoingPhasePair state.1).2.1‖ ∧
    ‖((presentations atom).outgoingPhasePair state.1).2.1 -
        ((presentations atom).incomingPhasePair state.1).1.1‖ =
      ‖((presentations atom).outgoingPhasePair state.1).1.1 -
        ((presentations atom).outgoingPhasePair state.1).2.1‖ ∧
    ‖((presentations atom).incomingPhasePair state.1).1.1 -
        ((presentations atom).incomingPhasePair state.1).2.1‖ =
      ‖((presentations atom).outgoingPhasePair state.1).1.1 -
        ((presentations atom).outgoingPhasePair state.1).2.1‖
  rw [output]
  exact ⟨rfl, norm_sub_rev _ _, rfl⟩

end

end Boltzmann.Molecule.ActualFixedTopPositionPairSupport
