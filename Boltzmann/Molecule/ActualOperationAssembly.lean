module

public import Boltzmann.Molecule.ActualOperationBranch
public import Boltzmann.Molecule.ActualDeletionPrefixCutConsumer
public import Boltzmann.Molecule.ActualNativeTerminalLiteralInput
public import Boltzmann.Molecule.ActualPartialDeletionSplitConsumer

/-!
# Proposition 8.18, (8.8) and (8.9), on legal operation trees

Locked source: arXiv:2408.07818v3, Proposition 8.18, printed pp. 70–74.

The legal operation tree of Definition 8.10 (deletions first, then an
`OperationTree` of cuts and splittings on the deleted molecule) is
consumed as follows.

* The deletions form an existing certified `ODeletionPrefix`; every split
  that happens before or between deletions is retained inside the ORIGINAL
  full observable `Q_M 1_P` (as a measurable subset of the original real
  associated variables), and the deleted clocks are restored by the existing
  `restoredObservable`.
* The cuts and splittings after the deletions form a `SplitCertified`
  `OperationTree` on the target molecule.  Its branches carry the actual cut
  trees `Branch.toCutTree` and the cells `Branch.cells`, which partition the
  target variables (`leafSplitting`).
* Each branch's summand is the integral of the restored observable,
  restricted to the branch cell, against the actual positive terminal joint
  measure of the branch's actual cut tree.  Every complete terminal
  component, including isolated empty edges, is retained by that measure and
  by the terminal charts.

(8.9) is `literal_indicator_eq_sum_branches`: the equality of the original
integral with the finite sum over branches.  (8.8) for a pure cutting
sequence is `cutting_sequence_literal_indicator_eq`, a genuine equality
(with the `≤` corollary `cutting_sequence_literal_indicator_le`); after a
deletion prefix the inequality of Proposition 8.13 is
`literal_le_sum_branches` / `cutting_sequence_after_deletion_le`, whose
right side uses the target's own literal `Q_{M'}`.

The realization of every branch's terminal measure by the actual native
ordered word (I_{M_1} ∘ … ∘ I_{M_k} of (8.7), Remark 8.15) is the existing
C825 theorem instantiated at `Branch.toCutTree`:
`branch_native_realization`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualProfileCutTree.P818

open Classical MeasureTheory Set Filter
open ActualProfileCutTree ActualTerminalDistributionRealization
open ActualODeletionPrefixClockBlock NonfullFixedCoordinateTransfer
open ActualDeletionPrefixCutConsumer ActualNativeTerminalCanonicalPairing
open ActualNativeTerminalLiteralInput
open RawIncidence RawIncidence.OperationTree RawIncidence.OperationTree.P818
open scoped ENNReal Topology CompactlySupported

noncomputable section

variable {V : Type}

/-! ## 1. Cutting sequences: a single branch with the whole cell -/

/-- The unique branch of a cutting sequence. -/
def cuttingBranch {M : RawIncidence} :
    (t : OperationTree M V) → t.IsCuttingSequence → Branch t
  | .leaf, _ => .leaf
  | .cut _ _ next, h => .cut (cuttingBranch next h)
  | .split _ _ _, h => False.elim h

theorem cells_cuttingBranch {M : RawIncidence} :
    ∀ (t : OperationTree M V) (h : t.IsCuttingSequence),
      Branch.cells (cuttingBranch t h) = Set.univ
  | .leaf, _ => rfl
  | .cut _ _ next, h => cells_cuttingBranch next h
  | .split _ _ _, h => False.elim h

theorem eq_cuttingBranch {M : RawIncidence} :
    ∀ (t : OperationTree M V) (h : t.IsCuttingSequence) (b : Branch t), b = cuttingBranch t h
  | .leaf, _, Branch.leaf => rfl
  | .cut _ _ next, h, Branch.cut b => congrArg Branch.cut (eq_cuttingBranch next h b)
  | .split _ _ _, h, _ => False.elim h

theorem splitCertified_of_isCuttingSequence {M : RawIncidence} [MeasurableSpace V] :
    ∀ (t : OperationTree M V), t.IsCuttingSequence → SplitCertified t
  | .leaf, _ => trivial
  | .cut _ _ next, h => splitCertified_of_isCuttingSequence next h
  | .split _ _ _, h => False.elim h

/-- A sum over the branches of a cutting sequence is its single term. -/
theorem sum_branch_cutting {M : RawIncidence} {β : Type*} [AddCommMonoid β]
    (t : OperationTree M V) (h : t.IsCuttingSequence) (f : Branch t → β) :
    ∑ b : Branch t, f b = f (cuttingBranch t h) := by
  rw [Fintype.sum_eq_single (cuttingBranch t h)]
  intro b hb
  exact absurd (eq_cuttingBranch t h b) hb

/-! ## 2. (8.9): the original integral through deletions, splittings and cuts -/

section Deletion

variable {source target : MoleculeData} {d : ℕ}

/-- **(8.9).**  The original full regular integral of `Q_M 1_P` equals the
sum, over the branches of a certified operation tree on the deleted
molecule, of the integral of the restored observable on the branch cell
against the actual terminal joint measure of the branch's actual cut tree.
Every split that precedes or interleaves the deletions is carried by the
original event `P`; the deleted clocks are restored, not forgotten. -/
theorem literal_indicator_eq_sum_branches
    (trace : ODeletionPrefix source target) (hfull : source.IsFull)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ}
    (initialLinks : AdmissibleInitialLinkFactor (d := d)
      trace.source_wellFormed labels epsilon)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) (hepsilon : 0 < epsilon)
    (vectorProfiles : target.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : target.incidence.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (hevent : MeasurableSet event)
    (t : OperationTree target.incidence (Definition73RealAssociatedVariables d target.incidence))
    (hcert : SplitCertified t) :
    let originalQ := event.indicator (fun input => ENNReal.ofReal
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks) input))
    let allEdgeQ := fun state : Definition73AllEdgeRealAssociatedVariables d source.incidence =>
      originalQ ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state)
    let targetQ := restoredObservable trace sourceSchedule sourcePresentations epsilon allEdgeQ
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        trace.source_wellFormed.linePathWellFormed sourcePresentations epsilon originalQ =
      ∑ b : Branch t, ∫⁻ joint,
        {input | input.1 ∈ Branch.cells b}.indicator
          (fun input => targetQ
            ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := target.incidence)).symm input))
          joint
          ∂terminalDistributionMeasure (Branch.toCutTree trace.target_wellFormed b)
            targetSchedule targetPresentations hd hepsilon
            vectorProfiles radialProfiles vectorNonnegative radialNonnegative
            vectorCompact radialCompact vectorMass radialMass := by
  intro originalQ allEdgeQ targetQ
  have key := literal_indicator_eq_sum_restored_terminal trace hfull lowest labels tau fA
    initialLinks sourceSchedule targetSchedule sourcePresentations targetPresentations hd hepsilon
    vectorProfiles radialProfiles vectorNonnegative radialNonnegative
    vectorCompact radialCompact vectorMass radialMass event hevent
    (leafSplitting t hcert) (measurable_leafSplitting_subCase t hcert)
    (fun j => Branch.toCutTree trace.target_wellFormed ((branchEquivFin t).symm j))
  refine key.trans ?_
  refine Fintype.sum_equiv (branchEquivFin t).symm _ _ ?_
  intro j
  exact congrArg
    (fun S : Set (Definition73RealAssociatedVariables d target.incidence ×
        Definition73FixedPhaseConfiguration d target.incidence) =>
      ∫⁻ joint, S.indicator
        (fun input => targetQ
          ((nonfullFixedCoordinateMeasurableEquiv (d := d) (M := target.incidence)).symm input))
        joint
        ∂terminalDistributionMeasure
          (Branch.toCutTree trace.target_wellFormed ((branchEquivFin t).symm j))
          targetSchedule targetPresentations hd hepsilon
          vectorProfiles radialProfiles vectorNonnegative radialNonnegative
          vectorCompact radialCompact vectorMass radialMass)
    (Set.ext fun input => leafSplitting_part_iff t hcert j input.1)

/-- **Proposition 8.13 form after a deletion prefix.**  The original literal
integral is at most the branch sum of the TARGET's own literal `Q_{M'}`
on each branch cell; this is the inequality that deletions introduce. -/
theorem literal_le_sum_branches
    (trace : ODeletionPrefix source target) (hfull : source.IsFull)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ}
    (initialLinks : AdmissibleInitialLinkFactor (d := d)
      trace.source_wellFormed labels epsilon)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) (hepsilon : 0 < epsilon)
    (vectorProfiles : target.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : target.incidence.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1)
    (t : OperationTree target.incidence (Definition73RealAssociatedVariables d target.incidence))
    (hcert : SplitCertified t) :
    let targetLowest : 1 ≤ target.layers.bounds.ellLo :=
      by simpa only [← trace.bounds_eq] using lowest
    let targetLabels := trace.transportNormalizedLineLabeling labels
    let targetLinks :=
      trace.definition73TransportAdmissibleInitialLinkFactor labels epsilon initialLinks
    let targetQ := fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input (trace.target_isFull hfull)
        targetLowest targetLabels tau fA targetLinks) input)
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        trace.source_wellFormed.linePathWellFormed sourcePresentations epsilon
        (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks) input)) ≤
      ∑ b : Branch t, ∫⁻ joint,
        (Branch.cells b).indicator targetQ joint.1
          ∂terminalDistributionMeasure (Branch.toCutTree trace.target_wellFormed b)
            targetSchedule targetPresentations hd hepsilon
            vectorProfiles radialProfiles vectorNonnegative radialNonnegative
            vectorCompact radialCompact vectorMass radialMass := by
  intro targetLowest targetLabels targetLinks targetQ
  have key := trace.literalRegularAssociatedLIntegral_le_sum_terminalDistribution hfull lowest
    labels tau fA initialLinks sourceSchedule targetSchedule sourcePresentations
    targetPresentations hd hepsilon vectorProfiles radialProfiles vectorNonnegative
    radialNonnegative vectorCompact radialCompact vectorMass radialMass
    (leafSplitting t hcert) (measurable_leafSplitting_subCase t hcert)
    (fun j => Branch.toCutTree trace.target_wellFormed ((branchEquivFin t).symm j))
  refine key.trans_eq ?_
  refine Fintype.sum_equiv (branchEquivFin t).symm _ _ ?_
  intro j
  exact congrArg
    (fun S : Set (Definition73RealAssociatedVariables d target.incidence) =>
      ∫⁻ joint, S.indicator targetQ joint.1
        ∂terminalDistributionMeasure
          (Branch.toCutTree trace.target_wellFormed ((branchEquivFin t).symm j))
          targetSchedule targetPresentations hd hepsilon
          vectorProfiles radialProfiles vectorNonnegative radialNonnegative
          vectorCompact radialCompact vectorMass radialMass)
    (Set.ext fun input => leafSplitting_part_iff t hcert j input)

/-- **(8.8) after deletions:** for a pure cutting sequence on the deleted
molecule the branch sum is one term with the whole cell. -/
theorem cutting_sequence_after_deletion_le
    (trace : ODeletionPrefix source target) (hfull : source.IsFull)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ}
    (initialLinks : AdmissibleInitialLinkFactor (d := d)
      trace.source_wellFormed labels epsilon)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) (hepsilon : 0 < epsilon)
    (vectorProfiles : target.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : target.incidence.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1)
    (t : OperationTree target.incidence (Definition73RealAssociatedVariables d target.incidence))
    (hcut : t.IsCuttingSequence) :
    let targetLowest : 1 ≤ target.layers.bounds.ellLo :=
      by simpa only [← trace.bounds_eq] using lowest
    let targetLabels := trace.transportNormalizedLineLabeling labels
    let targetLinks :=
      trace.definition73TransportAdmissibleInitialLinkFactor labels epsilon initialLinks
    let targetQ := fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input (trace.target_isFull hfull)
        targetLowest targetLabels tau fA targetLinks) input)
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        trace.source_wellFormed.linePathWellFormed sourcePresentations epsilon
        (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks) input)) ≤
      ∫⁻ joint, targetQ joint.1
        ∂terminalDistributionMeasure
          (Branch.toCutTree trace.target_wellFormed (cuttingBranch t hcut))
          targetSchedule targetPresentations hd hepsilon
          vectorProfiles radialProfiles vectorNonnegative radialNonnegative
          vectorCompact radialCompact vectorMass radialMass := by
  intro targetLowest targetLabels targetLinks targetQ
  have key := literal_le_sum_branches trace hfull lowest labels tau fA initialLinks
    sourceSchedule targetSchedule sourcePresentations targetPresentations hd hepsilon
    vectorProfiles radialProfiles vectorNonnegative radialNonnegative
    vectorCompact radialCompact vectorMass radialMass t
    (splitCertified_of_isCuttingSequence t hcut)
  refine key.trans_eq ?_
  rw [sum_branch_cutting t hcut, cells_cuttingBranch t hcut]
  simp only [Set.indicator_univ]
  rfl

end Deletion

/-! ## 3. (8.8): a pure cutting sequence without deletions is an equality -/

section Cutting

variable {data : MoleculeData} (wf : data.WellFormed) {d : ℕ}

/-- **(8.8) as an equality.**  For a pure cutting sequence (no deletion, no
splitting) the original full regular integral of the literal `Q_M 1_P`
EQUALS its integral against the actual positive terminal joint measure of
the branch's actual cut tree, for any admissible profile family.  The
measure is realized by the actual native ordered word
(`branch_native_realization`). -/
theorem cutting_sequence_literal_indicator_eq
    (t : OperationTree data.incidence (Definition73RealAssociatedVariables d data.incidence))
    (hcut : t.IsCuttingSequence)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (vectorProfiles : data.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : data.incidence.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1)
    (hfull : data.IsFull) (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (hevent : MeasurableSet event) :
    let literalQ := definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks)
    schedule.definition73FullRegularAssociatedLIntegral hfull wf.linePathWellFormed
      presentations epsilon (event.indicator (fun input => ENNReal.ofReal (literalQ input))) =
      ∫⁻ joint, event.indicator (fun input => ENNReal.ofReal (literalQ input)) joint.1
        ∂terminalDistributionMeasure (Branch.toCutTree wf (cuttingBranch t hcut))
          schedule presentations hd hepsilon vectorProfiles radialProfiles
          vectorNonnegative radialNonnegative vectorCompact radialCompact
          vectorMass radialMass := by
  intro literalQ
  have key := (native_terminal_realization_and_literal_indicator
    (Branch.toCutTree wf (cuttingBranch t hcut)) schedule presentations hd hepsilon
    hfull lowest labels tau fA initialLinks event hevent).2
  rw [terminalDistributionMeasure_eq_original] at key
  rw [terminalDistributionMeasure_eq_original]
  exact key

/-- The `≤` form of (8.8) for a pure cutting sequence. -/
theorem cutting_sequence_literal_indicator_le
    (t : OperationTree data.incidence (Definition73RealAssociatedVariables d data.incidence))
    (hcut : t.IsCuttingSequence)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (vectorProfiles : data.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : data.incidence.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1)
    (hfull : data.IsFull) (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (hevent : MeasurableSet event) :
    let literalQ := definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks)
    schedule.definition73FullRegularAssociatedLIntegral hfull wf.linePathWellFormed
      presentations epsilon (event.indicator (fun input => ENNReal.ofReal (literalQ input))) ≤
      ∫⁻ joint, event.indicator (fun input => ENNReal.ofReal (literalQ input)) joint.1
        ∂terminalDistributionMeasure (Branch.toCutTree wf (cuttingBranch t hcut))
          schedule presentations hd hepsilon vectorProfiles radialProfiles
          vectorNonnegative radialNonnegative vectorCompact radialCompact
          vectorMass radialMass :=
  le_of_eq (cutting_sequence_literal_indicator_eq wf t hcut schedule presentations hd hepsilon
    vectorProfiles radialProfiles vectorNonnegative radialNonnegative vectorCompact
    radialCompact vectorMass radialMass hfull lowest labels tau fA initialLinks event hevent)

/-! ## 4. Every branch measure is the actual native ordered word (C825) -/

/-- **Remark 8.15 / (8.7) at every branch.**  The actual canonical native
ordered word of the branch's actual cut tree (free blocks before fixed
blocks, every complete terminal component retained) equals the existing
complete terminal pairing at every positive scale and converges to the
integral against the branch's terminal joint measure, for every compact
test and any admissible profile family of that measure. -/
theorem branch_native_realization
    {t : OperationTree data.incidence V} (b : Branch t)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (vectorProfiles : data.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : data.incidence.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1)
    (Q : C_c(Definition73RealAssociatedVariables d data.incidence ×
      Definition73FixedPhaseConfiguration d data.incidence, ℝ)) :
    let phaseBump : ContDiffBump (0 : PhasePoint d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let realBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let vectors := fun (_ : data.incidence.Atom) (_ : Bool) => phaseBump.normed volume
    let radial := fun (_ : data.incidence.Atom) => realBump.normed volume
    (∀ scale : ℝ, 0 < scale →
      nativeTerminalProfilePairing (Branch.toCutTree wf b) presentations epsilon vectors radial
          Q scale =
        terminalProfilePairing (Branch.toCutTree wf b) presentations epsilon vectors radial
          Q scale) ∧
    Tendsto (nativeTerminalProfilePairing (Branch.toCutTree wf b) presentations epsilon
        vectors radial Q) atTop
      (𝓝 (∫ joint, Q joint
        ∂terminalDistributionMeasure (Branch.toCutTree wf b) schedule presentations hd hepsilon
          vectorProfiles radialProfiles vectorNonnegative radialNonnegative
          vectorCompact radialCompact vectorMass radialMass)) := by
  intro phaseBump realBump vectors radial
  have key := native_canonical_pairing_eq_and_tendsto (Branch.toCutTree wf b) schedule
    presentations hd hepsilon Q
  refine ⟨key.1, ?_⟩
  rw [terminalDistributionMeasure_eq_original]
  exact key.2

end Cutting

end

end Boltzmann.Molecule.ActualProfileCutTree.P818
