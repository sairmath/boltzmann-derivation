module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525Carrier

/-!
# Paper-root physical carrier for equation (5.25)

The proof of Proposition 5.10 fixes the root-particle set to `[s]`.  The
established physical equation-(5.25) source carrier does not store this
condition, so this file adds it as a conservative subtype rather than changing
the broad carrier.

The broad-carrier counterexample motivating this restriction uses a source
whose intrinsic base-root set is not `[s]`.  It therefore diagnoses the
missing carrier field only; it is not a counterexample to the paper-facing
statement on the subtype defined here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Raw paper-root sources -/

/-- The paper-facing root condition on a raw equation-(5.25) source: the
intrinsic root labels of its physical base are exactly `[s]`. -/
def Definition510Equation525PhysicalSourceHasPaperRoots
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) : Prop :=
  Definition57RootLabelsAreInitialSegment s
    (definition510BaseLabeledMolecule
      (definition510Equation525PhysicalUnderlyingBase source.1))

/-- The additive raw source subtype matching the `[s]` root convention in
the proof of Proposition 5.10. -/
abbrev Definition510Equation525PhysicalPaperRootSourceRepresentative
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) :=
  {source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N //
    Definition510Equation525PhysicalSourceHasPaperRoots source}

/-- A realized equation-(5.25) target has paper roots exactly when its base
does.  Thus the restriction may equivalently be imposed at either endpoint
of a certified creation trace. -/
theorem definition510Equation525PhysicalSource_hasPaperRoots_iff_target
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalSourceHasPaperRoots source ↔
      Definition57RootLabelsAreInitialSegment s source.2.2.1 := by
  rcases source.2.2.2 with ⟨schedule, ⟨trace⟩⟩
  unfold Definition510Equation525PhysicalSourceHasPaperRoots
  unfold Definition57RootLabelsAreInitialSegment
  rw [trace.target_rootLabelSet_eq_base]

/-! ## Paper-root created classes -/

/-- Root-initial-segment status is invariant under complete physical
label-preserving molecule isomorphism. -/
private theorem definition57RootLabelsAreInitialSegment_iff_of_physicalIso
    {s : ℕ} {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) :
    Definition57RootLabelsAreInitialSegment s source ↔
      Definition57RootLabelsAreInitialSegment s target := by
  unfold Definition57RootLabelsAreInitialSegment
  rw [iso.rootLabelSet_eq]

/-- The paper-root condition on a created quotient class.  It is well defined
because complete physical isomorphisms preserve intrinsic root labels and all
particle labels. -/
def Definition510Equation525PhysicalCreatedClassHasPaperRoots
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (createdClass : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N) : Prop :=
  Quotient.liftOn createdClass
    (fun target ↦ Definition57RootLabelsAreInitialSegment s target.1)
    (by
      intro first second equivalent
      apply propext
      rcases equivalent with ⟨iso⟩
      exact definition57RootLabelsAreInitialSegment_iff_of_physicalIso iso)

@[simp]
theorem definition510Equation525PhysicalCreatedClassHasPaperRoots_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalCreatedClassHasPaperRoots
        (definition510Equation525PhysicalCreatedClass target) ↔
      Definition57RootLabelsAreInitialSegment s target.1 :=
  Iff.rfl

/-- The created quotient subcarrier matching the root convention in the
proof of Proposition 5.10. -/
abbrev Definition510Equation525PhysicalPaperRootCreatedClass
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) :=
  {createdClass : Definition510Equation525PhysicalCreatedClass
      N ell s parameters s_le_N //
    Definition510Equation525PhysicalCreatedClassHasPaperRoots createdClass}

/-- Every paper-root raw source forgets to a paper-root created class. -/
private theorem
    definition510Equation525PhysicalPaperRootSource_forgetClass_hasPaperRoots
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalPaperRootSourceRepresentative
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalCreatedClassHasPaperRoots
      (definition510Equation525PhysicalForgetClass source.1) := by
  change Definition57RootLabelsAreInitialSegment s source.1.2.2.1
  exact
    (definition510Equation525PhysicalSource_hasPaperRoots_iff_target
      source.1).mp source.2

/-- Forget a paper-root source to the exact paper-root created subcarrier. -/
def definition510Equation525PhysicalPaperRootForgetClass
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalPaperRootSourceRepresentative
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalPaperRootCreatedClass
      N ell s parameters s_le_N :=
  ⟨definition510Equation525PhysicalForgetClass source.1,
    definition510Equation525PhysicalPaperRootSource_forgetClass_hasPaperRoots
      source⟩

/-- The paper-root created quotient remains image-defined: every class in it
has a raw source whose base has root set `[s]`. -/
theorem definition510Equation525PhysicalPaperRootForgetClass_surjective
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Function.Surjective
      (definition510Equation525PhysicalPaperRootForgetClass
        (N := N) (ell := ell) (s := s)
        (parameters := parameters) (s_le_N := s_le_N)) := by
  rintro ⟨createdClass, createdRoots⟩
  rcases definition510Equation525PhysicalForgetClass_surjective createdClass with
    ⟨source, hsource⟩
  have targetRoots :
      Definition57RootLabelsAreInitialSegment s source.2.2.1 := by
    have rootsAtForget :
        Definition510Equation525PhysicalCreatedClassHasPaperRoots
          (definition510Equation525PhysicalForgetClass source) := by
      rw [hsource]
      exact createdRoots
    exact rootsAtForget
  let paperSource :
      Definition510Equation525PhysicalPaperRootSourceRepresentative
        N ell s parameters s_le_N :=
    ⟨source,
      (definition510Equation525PhysicalSource_hasPaperRoots_iff_target
        source).mpr targetRoots⟩
  refine ⟨paperSource, Subtype.ext ?_⟩
  exact hsource

end

end Boltzmann.HardSphere
