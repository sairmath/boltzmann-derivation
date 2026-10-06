module

public import Boltzmann.HardSphere.Section5MarkedCoordinateRelabeling
public import Boltzmann.HardSphere.Definition514MarkedNormalizedOrbitAverage
public import Boltzmann.HardSphere.TruncatedCorrelation
public import Boltzmann.Molecule.Remark513OrbitAverage

/-!
# The complete coherent error-mark row has the original factorial average

For one original Definition-5.7 error representative, sum the geometric
unsigned mixed source step over EVERY subset of its actual particle labels.
The factor and the coherent cumulant are replaced by their absolute values.
A nonroot permutation only renames these auxiliary labels: the actual
deletion, physical data, nonroot volume and epsilon factor stay the same.
Reindexing ALL marks therefore makes every complete row identical, and
the original inverse nonroot factorial gives coefficient one.

This is the coherent E_H contribution only. It does not include an absolute
residual row, assert symmetry of that residual, make a single marked or
signed Penrose summand constant, or read an actual anchor into the chosen
error representative. The latter physical AE transport remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ErrorMarkedPermutationAverage
open Classical Boltzmann.Molecule
open Section5MarkedCoordinateRelabeling
open scoped BigOperators NNReal
noncomputable section

private instance marksFintype {incidence : RawIncidence} (labels : LineLabeling incidence ℕ) :
    Fintype {previous : Finset ℕ // previous ⊆ labels.labelSet} :=
  Fintype.subtype labels.labelSet.powerset (fun _ => Finset.mem_powerset)

private theorem marks_inverse {incidence : RawIncidence}
    (source target : LineLabeling incidence ℕ) (previous : Finset ℕ)
    (included : previous ⊆ source.labelSet) :
    definition514PreviousLabelsUnderLabeling target source
      (definition514PreviousLabelsUnderLabeling source target previous) = previous := by
  ext label
  by_cases belongs : label ∈ source.labelSet
  · obtain ⟨line, named⟩ := (source.mem_labelSet label).mp belongs
    rw [← named]
    exact (definition514_mem_previousLabelsUnderLabeling_iff target source
      (definition514PreviousLabelsUnderLabeling source target previous) line).trans
        (definition514_mem_previousLabelsUnderLabeling_iff source target previous line)
  · constructor
    · intro member
      exact False.elim (belongs
        (definition514PreviousLabelsUnderLabeling_subset_labelSet target source _ member))
    · intro member
      exact False.elim (belongs (included member))

def marksEquiv {incidence : RawIncidence} (source target : LineLabeling incidence ℕ) :
    {previous : Finset ℕ // previous ⊆ source.labelSet} ≃
      {previous : Finset ℕ // previous ⊆ target.labelSet} where
  toFun previous := ⟨definition514PreviousLabelsUnderLabeling source target previous.1,
    definition514PreviousLabelsUnderLabeling_subset_labelSet source target previous.1⟩
  invFun previous := ⟨definition514PreviousLabelsUnderLabeling target source previous.1,
    definition514PreviousLabelsUnderLabeling_subset_labelSet target source previous.1⟩
  left_inv previous := Subtype.ext (marks_inverse source target previous.1 previous.2)
  right_inv previous := Subtype.ext (marks_inverse target source previous.1 previous.2)

theorem selectedLines {incidence : RawIncidence}
    (source target : LineLabeling incidence ℕ)
    (previous : {previous : Finset ℕ // previous ⊆ source.labelSet}) :
    target.linesLabeledBy (marksEquiv source target previous).1 = source.linesLabeledBy previous.1 := by
  ext line
  rw [target.mem_linesLabeledBy, source.mem_linesLabeledBy]
  exact definition514_mem_previousLabelsUnderLabeling_iff source target previous.1 line

private theorem rootConfiguration_eq (M : LabeledMolecule)
    (permutation : NonrootLinePermutation M) (Q : Finset ℕ)
    (roots : M.labels.rootLabelSet M.data.layers = Q)
    (newRoots : (M.relabelByNonrootPermutation permutation).labels.rootLabelSet M.data.layers = Q)
    {d : ℕ} (phases : LabelConfiguration d Q) :
    rootConfiguration M (M.relabelByNonrootPermutation permutation).labels Q Q roots newRoots phases = phases := by
  let oldNames : RootLine M.data.layers ≃ {label : ℕ // label ∈ Q} :=
    (LineLabeling.rootLineEquivRootLabelSet M).trans
      (Equiv.subtypeEquivRight (fun label => by rw [roots]))
  funext label
  obtain ⟨line, rfl⟩ := oldNames.surjective label
  apply congrArg phases
  apply Subtype.ext
  change (M.relabelByNonrootPermutation permutation).labels
      (oldNames.symm (oldNames line)).1 = M.labels line.1
  rw [Equiv.symm_apply_apply]
  exact M.relabelByNonrootPermutation_rootLabel permutation line.1 line.2

variable {caps : Definition57Parameters} {ell s d : ℕ}
  (M : Definition57ExactFError caps ell s)
  (deleted : AllODeletedCMolecule M.1.data)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (factor : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d)

private theorem permutation_roots (permutation : NonrootLinePermutation M.1) :
    (M.1.relabelByNonrootPermutation permutation).labels.rootLabelSet M.1.data.layers = Finset.Icc 1 s :=
  (relabelByNonrootPermutation_rootLabelSet M.1 permutation).trans M.2.1.2.2.1

/-- The complete original error geometric row over ALL previous-label
subsets, with absolute factor and absolute coherent E_H. The actual
deletion, native nonroot integral and original epsilon power are unchanged. -/
def markedPermutationRow (permutation : NonrootLinePermutation M.1)
    (root : LabelConfiguration d (Finset.Icc 1 s)) : ℝ :=
  ∑ previous : {previous : Finset ℕ // previous ⊆
      (M.1.relabelByNonrootPermutation permutation).labels.labelSet},
    Section5GeometricMixedSourceWeight.sourceStep
      (M.1.relabelByNonrootPermutation permutation) deleted previous.1 (Finset.Icc 1 s)
      previous.2 (permutation_roots M permutation) hd positive tau (fun point => |factor point|)
      (fun phases => |cumulant.value previous.1 phases|) root

private theorem corresponding_mark_eq (permutation : NonrootLinePermutation M.1)
    (previous : {previous : Finset ℕ // previous ⊆ M.1.labels.labelSet})
    (root : LabelConfiguration d (Finset.Icc 1 s)) :
    let target := M.1.relabelByNonrootPermutation permutation
    let mapped := marksEquiv M.1.labels target.labels previous
    Section5GeometricMixedSourceWeight.sourceStep target deleted mapped.1 (Finset.Icc 1 s)
      mapped.2 (permutation_roots M permutation) hd positive tau (fun point => |factor point|)
      (fun phases => |cumulant.value mapped.1 phases|) root =
    Section5GeometricMixedSourceWeight.sourceStep M.1 deleted previous.1 (Finset.Icc 1 s)
      previous.2 M.2.1.2.2.1 hd positive tau (fun point => |factor point|)
      (fun phases => |cumulant.value previous.1 phases|) root := by
  let target := M.1.relabelByNonrootPermutation permutation
  let mapped := marksEquiv M.1.labels target.labels previous
  have sameLines := selectedLines M.1.labels target.labels previous
  have prior : (fun phases => |cumulant.value mapped.1 phases|) =
      (fun phases => |cumulant.value previous.1 phases|) ∘
        previousConfiguration M.1 target.labels previous.1 mapped.1 previous.2 mapped.2 sameLines := by
    funext phases
    exact congrArg abs (cumulant.natural
      (previousLabelEquiv M.1 target.labels previous.1 mapped.1 previous.2 mapped.2 sameLines) phases)
  have natural := sourceStep_relabel M.1 target.labels previous.1 mapped.1 previous.2 mapped.2 sameLines
    deleted (Finset.Icc 1 s) (Finset.Icc 1 s) M.2.1.2.2.1 (permutation_roots M permutation)
    hd positive tau (fun point => |factor point|) (fun phases => |cumulant.value previous.1 phases|) root
  rw [← prior, rootConfiguration_eq M.1 permutation (Finset.Icc 1 s)] at natural
  exact natural

/-- Each complete ALL-mark row equals the identity row pointwise. The
marking itself is transported through its actual intrinsic particle lines;
no equality of individual fixed-H summands or signed Penrose terms is used. -/
theorem markedPermutationRow_eq_identity (permutation : NonrootLinePermutation M.1)
    (root : LabelConfiguration d (Finset.Icc 1 s)) :
    markedPermutationRow M deleted hd positive tau factor cumulant permutation root =
      markedPermutationRow M deleted hd positive tau factor cumulant 1 root := by
  unfold markedPermutationRow
  let names := marksEquiv M.1.labels (M.1.relabelByNonrootPermutation permutation).labels
  let targetValue (previous : {previous : Finset ℕ // previous ⊆
      (M.1.relabelByNonrootPermutation permutation).labels.labelSet}) : ℝ :=
    Section5GeometricMixedSourceWeight.sourceStep
      (M.1.relabelByNonrootPermutation permutation) deleted previous.1 (Finset.Icc 1 s)
      previous.2 (permutation_roots M permutation) hd positive tau (fun point => |factor point|)
      (fun phases => |cumulant.value previous.1 phases|) root
  refine (names.sum_comp targetValue).symm.trans ?_
  apply Finset.sum_congr rfl
  intro previous _
  exact corresponding_mark_eq M deleted hd positive tau factor cumulant permutation previous root

/-- The COMPLETE original nonroot permutation sum, with its original
inverse factorial, has coefficient one on the complete coherent error-mark
row. This also covers zero nonroot lines and requires no integrability,
nonzero weight, terminal root descent or additional fullness premise. -/
theorem markedPermutationAverage_eq_identity (root : LabelConfiguration d (Finset.Icc 1 s)) :
    definition48InverseFactorialReal M.1.data.layers.nonrootLineNumber *
      (∑ permutation : NonrootLinePermutation M.1,
        markedPermutationRow M deleted hd positive tau factor cumulant permutation root) =
      markedPermutationRow M deleted hd positive tau factor cumulant 1 root := by
  have total : (∑ permutation : NonrootLinePermutation M.1,
      markedPermutationRow M deleted hd positive tau factor cumulant permutation root) =
      (M.1.data.layers.nonrootLineNumber.factorial : ℝ) *
        markedPermutationRow M deleted hd positive tau factor cumulant 1 root := by
    calc
      _ = ∑ _permutation : NonrootLinePermutation M.1,
          markedPermutationRow M deleted hd positive tau factor cumulant 1 root := by
        apply Finset.sum_congr rfl
        intro permutation _
        exact markedPermutationRow_eq_identity M deleted hd positive tau factor cumulant permutation root
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, NonrootLinePermutation.card, nsmul_eq_mul]
  rw [total, definition48InverseFactorialReal_eq, ← mul_assoc]
  rw [inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero M.1.data.layers.nonrootLineNumber), one_mul]

end
end Boltzmann.HardSphere.Section5ErrorMarkedPermutationAverage
