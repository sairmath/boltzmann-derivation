module

public import Boltzmann.Molecule.Section15PrescribedWordBranch

/-!
# Prescribed history decisions ignore only collision-pair orientation

The original normalized physical unordered word determines the matcher.
Equal such pasts therefore give identical future history filters. Appending
the same unordered event preserves that equality at the original position;
no reordering or deletion of repeated events is allowed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Boltzmann.HardSphere
noncomputable section

/-- Append one original unordered event, preserving the preceding physical
word and every repeated event identity. Ordered witnesses may be reversed. -/
theorem section15PrescribedPhysicalWordOfLines_append_event_eq
    {data : MoleculeData} (labels : NormalizedLineLabeling data.incidence)
    {first second : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2}}
    (same : section15PrescribedPhysicalWordOfLines labels first =
      section15PrescribedPhysicalWordOfLines labels second)
    (left right : {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2})
    (event : Sym2.mk left.1.1 left.1.2 = Sym2.mk right.1.1 right.1.2) :
    section15PrescribedPhysicalWordOfLines labels (first ++ [left]) =
      section15PrescribedPhysicalWordOfLines labels (second ++ [right]) := by
  have physical : distinctParticlePair (labels left.1.1) (labels left.1.2)
      (labels.injective.ne left.2) =
      distinctParticlePair (labels right.1.1) (labels right.1.2) (labels.injective.ne right.2) := by
    apply Subtype.ext
    exact congrArg (Sym2.map labels) event
  simp only [section15PrescribedPhysicalWordOfLines, List.map_append, List.map_cons,
    List.map_nil] at same ⊢
  rw [same, physical]

private theorem filter_congr_past
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence)
    (word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2})
    {first second : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2}}
    (same : section15PrescribedPhysicalWordOfLines labels first =
      section15PrescribedPhysicalWordOfLines labels second)
    (start stop : ℝ) (phases : Definition73LinePhaseConfiguration d data.incidence) :
    definition73HistoryWordFilter positive (section15PrescribedLineWordEnabled labels)
        word first start stop phases ↔
      definition73HistoryWordFilter positive (section15PrescribedLineWordEnabled labels)
        word second start stop phases := by
  induction word generalizing first second start phases with
  | nil =>
    simp only [definition73HistoryWordFilter, definition73HistoryWordOpenGap,
      section15PrescribedLineWordEnabled, same]
  | cons pair word ih =>
    have tail := ih (section15PrescribedPhysicalWordOfLines_append_event_eq labels same pair pair rfl)
      (definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2))
      (definition73ActualCollisionBranch positive pair.1.1 pair.1.2 pair.2 phases)
    simp only [definition73HistoryWordFilter, definition73HistoryWordOpenGap,
      section15PrescribedLineWordEnabled, same] at ⊢
    exact and_congr Iff.rfl (and_congr Iff.rfl tail)

/-- The complete gate uses the same original physical past regardless of
the chosen orientation of each collision pair. Failed matching is retained. -/
theorem section15PrescribedHistoryWordGate_congr_past
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence)
    (word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2})
    {first second : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2}}
    (same : section15PrescribedPhysicalWordOfLines labels first =
      section15PrescribedPhysicalWordOfLines labels second)
    (start stop : ℝ) (phases : Definition73LinePhaseConfiguration d data.incidence) :
    definition73HistoryWordGate positive (section15PrescribedLineWordEnabled labels)
        word first start stop phases ↔
      definition73HistoryWordGate positive (section15PrescribedLineWordEnabled labels)
        word second start stop phases :=
  and_congr Iff.rfl (filter_congr_past positive labels word same start stop phases)

end
end Boltzmann.Molecule
