module

public import Boltzmann.HardSphere.Section5GeometricMixedSourceWeight

/-!
# Literal marked coordinates under relabeling of the same molecule data

Terminal anchoring renames intermediate boundaries while retaining the
same actual particle lines. The previous-H and current-root coordinate
maps here follow those lines. The complete original marked input and
mixed nonroot integral commute pointwise with those actual maps, retaining
the same supplied deletion and canonical physical configuration chart.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5MarkedCoordinateRelabeling
open Classical Boltzmann.Molecule MeasureTheory
open Section5GeometricCSourceWeight
open scoped NNReal BigOperators
noncomputable section

/-- Change physical names while keeping the whole original molecule data. -/
def relabel (M : LabeledMolecule) (names : LineLabeling M.data.incidence ℕ) : LabeledMolecule :=
  ⟨M.data, M.wellFormed, names⟩

variable (M : LabeledMolecule) (names : LineLabeling M.data.incidence ℕ)
  (oldPrevious newPrevious : Finset ℕ)
  (oldIncluded : oldPrevious ⊆ M.labels.labelSet)
  (newIncluded : newPrevious ⊆ names.labelSet)
  (sameLines : names.linesLabeledBy newPrevious = M.labels.linesLabeledBy oldPrevious)

/-- Equivalence of the actual two previous-label carriers through the SAME
selected lines, derived from their complete selected-line identity. -/
def previousLabelEquiv : {label : ℕ // label ∈ oldPrevious} ≃ {label : ℕ // label ∈ newPrevious} :=
  (M.labels.linesLabeledByEquiv oldPrevious oldIncluded).symm.trans
    ((Equiv.subtypeEquivRight (fun line => by rw [sameLines])).trans
      (names.linesLabeledByEquiv newPrevious newIncluded))

private theorem previousLine_read (label : {label : ℕ // label ∈ oldPrevious}) :
    ((names.linesLabeledByEquiv newPrevious newIncluded).symm
      (previousLabelEquiv M names oldPrevious newPrevious oldIncluded newIncluded sameLines label)).1 =
        ((M.labels.linesLabeledByEquiv oldPrevious oldIncluded).symm label).1 := by
  unfold previousLabelEquiv
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Read an original previous-H configuration from the renamed boundary. -/
def previousConfiguration {d : ℕ} (phases : LabelConfiguration d newPrevious) :
    LabelConfiguration d oldPrevious :=
  fun label => phases (previousLabelEquiv M names oldPrevious newPrevious oldIncluded newIncluded sameLines label)

/-- The previous-H coordinate map preserves the original product volume. -/
theorem previousConfiguration_preserving (d : ℕ) :
    MeasurePreserving (previousConfiguration M names oldPrevious newPrevious oldIncluded newIncluded sameLines (d := d))
      volume volume := by
  let index := previousLabelEquiv M names oldPrevious newPrevious oldIncluded newIncluded sameLines
  let chart := MeasurableEquiv.piCongrLeft (fun _ : {label : ℕ // label ∈ oldPrevious} => PhasePoint d) index.symm
  have preserving : MeasurePreserving chart volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : {label : ℕ // label ∈ oldPrevious} => PhasePoint d) index.symm
  convert preserving using 1
  funext phases label
  have read := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : {label : ℕ // label ∈ oldPrevious} => PhasePoint d) index.symm phases (index label)
  rw [Equiv.symm_apply_apply] at read
  exact read.symm

/-- The renamed marked input is EXACTLY the original input on the same
full physical configuration. The complementary tensor keeps each actual
line, and the joint prior uses the derived previous-label coordinate map. -/
theorem sourceInput_relabel {d : ℕ} (fA : PhasePoint d → ℝ)
    (prior : LabelConfiguration d oldPrevious → ℝ) :
    sourceInput (relabel M names) newPrevious newIncluded fA
        (prior ∘ previousConfiguration M names oldPrevious newPrevious oldIncluded newIncluded sameLines) =
      sourceInput M oldPrevious oldIncluded fA prior := by
  funext phases
  have membership (line : M.data.incidence.Line) : names line ∈ newPrevious ↔ M.labels line ∈ oldPrevious := by
    rw [← names.mem_linesLabeledBy, ← M.labels.mem_linesLabeledBy, sameLines]
  have tensor :
      (∏ line : M.data.incidence.Line, if names line ∈ newPrevious then 1 else fA (phases line.val)) =
      ∏ line : M.data.incidence.Line, if M.labels line ∈ oldPrevious then 1 else fA (phases line.val) := by
    apply Fintype.prod_congr
    intro line
    by_cases selected : M.labels line ∈ oldPrevious
    · exact (ite_eq_left ((membership line).mpr selected)).trans (ite_eq_left selected).symm
    · exact (ite_eq_right (fun chosen => selected ((membership line).mp chosen))).trans (ite_eq_right selected).symm
  have joint : previousConfiguration M names oldPrevious newPrevious oldIncluded newIncluded sameLines
      (fun label => phases (((names.linesLabeledByEquiv newPrevious newIncluded).symm label).1.val)) =
      fun label => phases (((M.labels.linesLabeledByEquiv oldPrevious oldIncluded).symm label).1.val) := by
    funext label
    exact congrArg (fun line : M.data.incidence.Line => phases line.val)
      (previousLine_read M names oldPrevious newPrevious oldIncluded newIncluded sameLines label)
  exact congrArg₂ (fun first second : ℝ => first * second) tensor (congrArg prior joint)

private def rootNames (M : LabeledMolecule) (Q : Finset ℕ)
    (roots : M.labels.rootLabelSet M.data.layers = Q) :
    RootLine M.data.layers ≃ {label : ℕ // label ∈ Q} :=
  (LineLabeling.rootLineEquivRootLabelSet M).trans
    (Equiv.subtypeEquivRight (fun label => by rw [roots]))

/-- The actual root-label equivalence reads the SAME original root line. -/
def rootLabelEquiv (oldRoot newRoot : Finset ℕ)
    (oldRoots : M.labels.rootLabelSet M.data.layers = oldRoot)
    (newRoots : names.rootLabelSet M.data.layers = newRoot) :
    {label : ℕ // label ∈ oldRoot} ≃ {label : ℕ // label ∈ newRoot} :=
  (rootNames M oldRoot oldRoots).symm.trans (rootNames (relabel M names) newRoot newRoots)

/-- Read the original roots from the renamed literal current boundary. -/
def rootConfiguration (oldRoot newRoot : Finset ℕ)
    (oldRoots : M.labels.rootLabelSet M.data.layers = oldRoot)
    (newRoots : names.rootLabelSet M.data.layers = newRoot)
    {d : ℕ} (phases : LabelConfiguration d newRoot) : LabelConfiguration d oldRoot :=
  fun label => phases (rootLabelEquiv M names oldRoot newRoot oldRoots newRoots label)

private theorem rootConfiguration_read (oldRoot newRoot : Finset ℕ)
    (oldRoots : M.labels.rootLabelSet M.data.layers = oldRoot)
    (newRoots : names.rootLabelSet M.data.layers = newRoot)
    {d : ℕ} (phases : LabelConfiguration d newRoot) :
    rootConfigurationFromLabels M oldRoots
        (rootConfiguration M names oldRoot newRoot oldRoots newRoots phases) =
      rootConfigurationFromLabels (relabel M names) newRoots phases := by
  funext line
  change phases ((rootNames (relabel M names) newRoot newRoots)
    ((rootNames M oldRoot oldRoots).symm ((rootNames M oldRoot oldRoots) line))) =
      phases ((rootNames (relabel M names) newRoot newRoots) line)
  rw [Equiv.symm_apply_apply]

/-- Exact original mixed source-step covariance under auxiliary renaming.
The SAME selected deletion, physical input, root/nonroot carrier, volume
and epsilon factor are used. This is pointwise, including totalized real
integrals, and needs no C-only, integrability or kernel hypothesis. -/
theorem sourceStep_relabel (deleted : AllODeletedCMolecule M.data)
    (oldRoot newRoot : Finset ℕ)
    (oldRoots : M.labels.rootLabelSet M.data.layers = oldRoot)
    (newRoots : names.rootLabelSet M.data.layers = newRoot)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (prior : LabelConfiguration d oldPrevious → ℝ)
    (root : LabelConfiguration d newRoot) :
    Section5GeometricMixedSourceWeight.sourceStep (relabel M names) deleted newPrevious newRoot
        newIncluded newRoots hd positive tau fA
        (prior ∘ previousConfiguration M names oldPrevious newPrevious oldIncluded newIncluded sameLines) root =
      Section5GeometricMixedSourceWeight.sourceStep M deleted oldPrevious oldRoot
        oldIncluded oldRoots hd positive tau fA prior
        (rootConfiguration M names oldRoot newRoot oldRoots newRoots root) := by
  unfold Section5GeometricMixedSourceWeight.sourceStep
  rw [sourceInput_relabel M names oldPrevious newPrevious oldIncluded newIncluded sameLines,
    rootConfiguration_read]
  rfl

end
end Boltzmann.HardSphere.Section5MarkedCoordinateRelabeling
