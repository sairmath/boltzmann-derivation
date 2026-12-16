module

public import Boltzmann.Molecule.PhysicalOpenGapCollisionWordBranch
public import Mathlib.Logic.Equiv.List

/-!
# Exact label changes for actual physical open-gap collision words

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.22,
Remark 3.24 and Appendix A, printed pages 27--28, 32--33 and 186--188.
A permutation of the ORIGINAL line carrier transports the entire phase
tuple and each ordered distinct pair in a word. Both pair orientation and
every complementary coordinate are retained. The actual selected contact
time sees the SAME ordered phase pair; the literal two-coordinate update
therefore commutes with this reindexing, including its totalized values.

The genuine all-pair open-gap test is equivalent under the permutation.
Induction then transports the complete word gate and its full output.
For two actual normalized labelings on the SAME molecule, the permutation
is explicitly oldLabel followed by newLabel inverse. At unchanged real
clocks, the initial and final physical charts cancel this permutation.
Thus the reindexed word has exactly the same physical source condition
and physical output, and its length is unchanged.

No incidence automorphism, phase alignment, governing rule, E-realization,
uniqueness, exceptional-set premise or disjoint coding assertion is used.
The off-source output equality is only an exact implementation identity;
it does not assign physical meaning to off-domain collision selectors.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

/-- Exact full-line reindexing: the new value at a permuted line is its
old value. This changes no phase and discards no complementary coordinate. -/
def definition73LinePhaseRelabelMeasurableEquiv
    {M : RawIncidence} {d : ℕ} (permutation : Equiv.Perm M.Line) :
    Definition73LinePhaseConfiguration d M ≃ᵐ Definition73LinePhaseConfiguration d M :=
  MeasurableEquiv.arrowCongr' permutation (MeasurableEquiv.refl (PhasePoint d))

/-- Literal function reader of the full-line reindexing. -/
theorem definition73LinePhaseRelabelMeasurableEquiv_apply
    {M : RawIncidence} {d : ℕ} (permutation : Equiv.Perm M.Line)
    (phases : Definition73LinePhaseConfiguration d M) :
    definition73LinePhaseRelabelMeasurableEquiv permutation phases =
      phases ∘ permutation.symm := rfl

/-- Reading the transported line recovers exactly the original phase. -/
theorem definition73LinePhaseRelabelMeasurableEquiv_apply_perm
    {M : RawIncidence} {d : ℕ} (permutation : Equiv.Perm M.Line)
    (phases : Definition73LinePhaseConfiguration d M) (line : M.Line) :
    definition73LinePhaseRelabelMeasurableEquiv permutation phases (permutation line) =
      phases line := by
  change phases (permutation.symm (permutation line)) = phases line
  rw [permutation.symm_apply_apply]

/-- Reindex an ORDERED distinct pair, preserving its orientation and
proving distinctness through the actual line permutation. -/
def definition73OrderedLinePairRelabelEquiv
    {M : RawIncidence} (permutation : Equiv.Perm M.Line) :
    {pair : M.Line × M.Line // pair.1 ≠ pair.2} ≃
      {pair : M.Line × M.Line // pair.1 ≠ pair.2} where
  toFun pair := ⟨(permutation pair.1.1, permutation pair.1.2),
    fun equal => pair.2 (permutation.injective equal)⟩
  invFun pair := ⟨(permutation.symm pair.1.1, permutation.symm pair.1.2),
    fun equal => pair.2 (permutation.symm.injective equal)⟩
  left_inv pair := by
    apply Subtype.ext
    exact Prod.ext (permutation.symm_apply_apply _) (permutation.symm_apply_apply _)
  right_inv pair := by
    apply Subtype.ext
    exact Prod.ext (permutation.apply_symm_apply _) (permutation.apply_symm_apply _)

/-- The bijective reindexing of the literal finite ordered-pair list. -/
def definition73CollisionWordRelabelEquiv
    {M : RawIncidence} (permutation : Equiv.Perm M.Line) :
    List {pair : M.Line × M.Line // pair.1 ≠ pair.2} ≃
      List {pair : M.Line × M.Line // pair.1 ≠ pair.2} :=
  Equiv.listEquivOfEquiv (definition73OrderedLinePairRelabelEquiv permutation)

/-- Reindexing changes no number of actual collision letters. -/
theorem definition73CollisionWordRelabelEquiv_length
    {M : RawIncidence} (permutation : Equiv.Perm M.Line)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    (definition73CollisionWordRelabelEquiv permutation word).length = word.length :=
  List.length_map _

/-- The SAME state-dependent actual collision commutes with full-line
reindexing. Its ordered input phase pair and every complement are exact. -/
theorem definition73ActualTwoLineCollisionMap_relabel
    {M : RawIncidence} {d : ℕ} (permutation : Equiv.Perm M.Line)
    (epsilon : ℝ) (first second : M.Line)
    (phases : Definition73LinePhaseConfiguration d M) :
    definition73ActualTwoLineCollisionMap epsilon (permutation first) (permutation second)
        (definition73LinePhaseRelabelMeasurableEquiv permutation phases) =
      definition73LinePhaseRelabelMeasurableEquiv permutation
        (definition73ActualTwoLineCollisionMap epsilon first second phases) := by
  classical
  simp only [definition73ActualTwoLineCollisionMap,
    definition73LinePhaseRelabelMeasurableEquiv_apply,
    Function.comp_apply, Equiv.symm_apply_apply]
  rw [Function.update_comp_equiv, Function.update_comp_equiv]
  rfl

/-- The genuine OPEN gap tests all original pairs, so bijective reindexing
preserves and reflects it, with the real clocks unchanged. -/
theorem definition73ActualCollisionOpenGapGate_relabel_iff
    {M : RawIncidence} {d : ℕ} (permutation : Equiv.Perm M.Line)
    (epsilon start stop : ℝ) (phases : Definition73LinePhaseConfiguration d M) :
    definition73ActualCollisionOpenGapGate epsilon start stop
        (definition73LinePhaseRelabelMeasurableEquiv permutation phases) ↔
      definition73ActualCollisionOpenGapGate epsilon start stop phases := by
  constructor
  · intro gate first second different
    have mappedDifferent : permutation first ≠ permutation second :=
      fun equal => different (permutation.injective equal)
    simpa only [definition73LinePhaseRelabelMeasurableEquiv_apply_perm] using
      gate (permutation first) (permutation second) mappedDifferent
  · intro gate first second different
    have originalDifferent : permutation.symm first ≠ permutation.symm second :=
      fun equal => different (permutation.symm.injective equal)
    simpa only [definition73LinePhaseRelabelMeasurableEquiv_apply,
      Function.comp_apply] using
      gate (permutation.symm first) (permutation.symm second) originalDifferent

/-- Full actual word output covariance follows from the literal ordered
two-line update, not from any trajectory or governing-rule equivariance. -/
theorem definition73ActualCollisionWordBranch_relabel
    {M : RawIncidence} {d : ℕ} (permutation : Equiv.Perm M.Line)
    {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (phases : Definition73LinePhaseConfiguration d M) :
    definition73ActualCollisionWordBranch he (definition73CollisionWordRelabelEquiv permutation word)
        (definition73LinePhaseRelabelMeasurableEquiv permutation phases) =
      definition73LinePhaseRelabelMeasurableEquiv permutation
        (definition73ActualCollisionWordBranch he word phases) := by
  induction word generalizing phases with
  | nil => rfl
  | cons pair word ih =>
      change definition73ActualCollisionWordBranch he
          (definition73CollisionWordRelabelEquiv permutation word)
          (definition73ActualTwoLineCollisionMap epsilon
            (permutation pair.1.1) (permutation pair.1.2)
            (definition73LinePhaseRelabelMeasurableEquiv permutation phases)) =
        definition73LinePhaseRelabelMeasurableEquiv permutation
          (definition73ActualCollisionWordBranch he word
            (definition73ActualTwoLineCollisionMap epsilon pair.1.1 pair.1.2 phases))
      rw [definition73ActualTwoLineCollisionMap_relabel]
      exact ih _

/-- The complete recursive gate, INCLUDING its terminal open gap, is
equivalent after simultaneous phase and ordered-word reindexing. -/
theorem definition73ActualCollisionWordOpenGapGate_relabel_iff
    {M : RawIncidence} {d : ℕ} (permutation : Equiv.Perm M.Line)
    {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (start stop : ℝ) (phases : Definition73LinePhaseConfiguration d M) :
    definition73ActualCollisionWordOpenGapGate he
        (definition73CollisionWordRelabelEquiv permutation word) start stop
        (definition73LinePhaseRelabelMeasurableEquiv permutation phases) ↔
      definition73ActualCollisionWordOpenGapGate he word start stop phases := by
  induction word generalizing start phases with
  | nil => exact definition73ActualCollisionOpenGapGate_relabel_iff permutation epsilon start stop phases
  | cons pair word ih =>
      change
        ((definition73LinePhaseRelabelMeasurableEquiv permutation phases (permutation pair.1.1),
            definition73LinePhaseRelabelMeasurableEquiv permutation phases (permutation pair.1.2)) ∈
          definition73StrictIncomingContactDomain epsilon ∧
        start ≤ definition73ActualCollisionContactTime epsilon
          (definition73LinePhaseRelabelMeasurableEquiv permutation phases (permutation pair.1.1),
            definition73LinePhaseRelabelMeasurableEquiv permutation phases (permutation pair.1.2)) ∧
        definition73ActualCollisionContactTime epsilon
          (definition73LinePhaseRelabelMeasurableEquiv permutation phases (permutation pair.1.1),
            definition73LinePhaseRelabelMeasurableEquiv permutation phases (permutation pair.1.2)) < stop ∧
        definition73ActualCollisionOpenGapGate epsilon start
          (definition73ActualCollisionContactTime epsilon
            (definition73LinePhaseRelabelMeasurableEquiv permutation phases (permutation pair.1.1),
              definition73LinePhaseRelabelMeasurableEquiv permutation phases (permutation pair.1.2)))
          (definition73LinePhaseRelabelMeasurableEquiv permutation phases) ∧
        definition73ActualCollisionWordOpenGapGate he
          (definition73CollisionWordRelabelEquiv permutation word)
          (definition73ActualCollisionContactTime epsilon
            (definition73LinePhaseRelabelMeasurableEquiv permutation phases (permutation pair.1.1),
              definition73LinePhaseRelabelMeasurableEquiv permutation phases (permutation pair.1.2)))
          stop (definition73ActualTwoLineCollisionMap epsilon
            (permutation pair.1.1) (permutation pair.1.2)
            (definition73LinePhaseRelabelMeasurableEquiv permutation phases))) ↔
        ((phases pair.1.1, phases pair.1.2) ∈ definition73StrictIncomingContactDomain epsilon ∧
        start ≤ definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2) ∧
        definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2) < stop ∧
        definition73ActualCollisionOpenGapGate epsilon start
          (definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2)) phases ∧
        definition73ActualCollisionWordOpenGapGate he word
          (definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2)) stop
          (definition73ActualTwoLineCollisionMap epsilon pair.1.1 pair.1.2 phases))
      simp only [definition73LinePhaseRelabelMeasurableEquiv_apply_perm]
      rw [definition73ActualCollisionOpenGapGate_relabel_iff,
        definition73ActualTwoLineCollisionMap_relabel, ih]

/-- Changing labels at the SAME physical point and clock is exactly the
full-line reindexing oldLabel followed by newLabel inverse. -/
theorem definition73PhysicalLineClockMeasurableEquiv_relabel
    {M : RawIncidence} {d : ℕ} (sourceLabels targetLabels : NormalizedLineLabeling M)
    (clock : ℝ) (initial : Configuration d M.lineCount) :
    definition73PhysicalLineClockMeasurableEquiv targetLabels clock initial =
      definition73LinePhaseRelabelMeasurableEquiv (sourceLabels.trans targetLabels.symm)
        (definition73PhysicalLineClockMeasurableEquiv sourceLabels clock initial) := by
  funext line
  change Kinetic.freeTransport (-clock) (initial (targetLabels line)) =
    Kinetic.freeTransport (-clock) (initial (sourceLabels (sourceLabels.symm (targetLabels line))))
  rw [sourceLabels.apply_symm_apply]

/-- The SAME final physical chart cancels the actual full-line reindexing;
there is no relabeling of the physical particle configuration itself. -/
theorem definition73PhysicalLineClockMeasurableEquiv_symm_relabel
    {M : RawIncidence} {d : ℕ} (sourceLabels targetLabels : NormalizedLineLabeling M)
    (clock : ℝ) (phases : Definition73LinePhaseConfiguration d M) :
    (definition73PhysicalLineClockMeasurableEquiv targetLabels clock).symm
        (definition73LinePhaseRelabelMeasurableEquiv
          (sourceLabels.trans targetLabels.symm) phases) =
      (definition73PhysicalLineClockMeasurableEquiv sourceLabels clock).symm phases := by
  funext particle
  rw [definition73PhysicalLineClockMeasurableEquiv_symm_apply,
    definition73PhysicalLineClockMeasurableEquiv_symm_apply]
  change Kinetic.freeTransport clock
      (phases (sourceLabels.symm (targetLabels (targetLabels.symm particle)))) =
    Kinetic.freeTransport clock (phases (sourceLabels.symm particle))
  rw [targetLabels.apply_symm_apply]

/-- Exact physical source equivalence for the explicitly reindexed word,
on the SAME original physical initial configuration and real clocks. -/
theorem definition73PhysicalOpenGapCollisionWordBranch_source_relabel_iff
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (sourceLabels targetLabels : NormalizedLineLabeling M) (start stop : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (initial : Configuration d M.lineCount) :
    initial ∈ (definition73PhysicalOpenGapCollisionWordBranch he targetLabels start stop
        (definition73CollisionWordRelabelEquiv (sourceLabels.trans targetLabels.symm) word)).source ↔
      initial ∈ (definition73PhysicalOpenGapCollisionWordBranch
        he sourceLabels start stop word).source := by
  rw [definition73PhysicalOpenGapCollisionWordBranch_source,
    definition73PhysicalOpenGapCollisionWordBranch_source]
  change definition73ActualCollisionWordOpenGapGate he
      (definition73CollisionWordRelabelEquiv (sourceLabels.trans targetLabels.symm) word) start stop
      (definition73PhysicalLineClockMeasurableEquiv targetLabels start initial) ↔
    definition73ActualCollisionWordOpenGapGate he word start stop
      (definition73PhysicalLineClockMeasurableEquiv sourceLabels start initial)
  rw [definition73PhysicalLineClockMeasurableEquiv_relabel sourceLabels targetLabels,
    definition73ActualCollisionWordOpenGapGate_relabel_iff]

/-- The two literal physical implementations have IDENTICAL output after
the same exact word relabeling. No flow or E-realization is assumed. -/
theorem definition73PhysicalOpenGapCollisionWordBranch_apply_relabel
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (sourceLabels targetLabels : NormalizedLineLabeling M) (start stop : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (initial : Configuration d M.lineCount) :
    definition73PhysicalOpenGapCollisionWordBranch he targetLabels start stop
        (definition73CollisionWordRelabelEquiv (sourceLabels.trans targetLabels.symm) word) initial =
      definition73PhysicalOpenGapCollisionWordBranch he sourceLabels start stop word initial := by
  change (definition73PhysicalLineClockMeasurableEquiv targetLabels stop).symm
      (definition73ActualCollisionWordBranch he
        (definition73CollisionWordRelabelEquiv (sourceLabels.trans targetLabels.symm) word)
        (definition73PhysicalLineClockMeasurableEquiv targetLabels start initial)) =
    (definition73PhysicalLineClockMeasurableEquiv sourceLabels stop).symm
      (definition73ActualCollisionWordBranch he word
        (definition73PhysicalLineClockMeasurableEquiv sourceLabels start initial))
  rw [definition73PhysicalLineClockMeasurableEquiv_relabel sourceLabels targetLabels,
    definition73ActualCollisionWordBranch_relabel,
    definition73PhysicalLineClockMeasurableEquiv_symm_relabel]

end

end Boltzmann.Molecule
