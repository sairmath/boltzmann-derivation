module

public import Boltzmann.HardSphere.Equation588TaggedLinePushout
public import Boltzmann.HardSphere.Equation588ExactRegularPregluingData

/-!
# Coherent literal-label freshening before equation (5.88)

A C193 representative sequence fixes each displayed root-label finset
`H_k`, includes `H_{k-1}` in the next piece, and supplies the exact
adjacent label-preserving line interfaces.  Those local fields do not imply
that two prescribed occurrences of the same natural label already belong to
one generated interface class.  The additional
`Equation588RequiredLabelKernelExact` condition introduced here is therefore
an explicit input, not a consequence of the C193 sequence.

The required lines in piece `k` are exactly those labeled by
`H_{k-1} ∪ H_k`.  At `k = 1`, the pregluing equality identifies `H_0`
with precisely the labels of lines involved in initial links.  A collision
between two required equal labels outside the interface closure is proved to
be a conditional obstruction to every literal-preserving exact freshening.
No theorem in this file asserts that such a collision is realized by an
actual Definition-5.7 sequence in the current library.

Under the required-label kernel, prescribed pushout classes retain their
literal labels and every other class receives a fresh natural label above all
old labels.  The resulting pieces remain the same source-exact Definition-5.7
representatives at the structural level and preserve every current root set,
every previous-root descent, terminal `H`, and the exact `H_0`
initial-link boundary.  The old and fresh dependent Sigma carriers are never
identified definitionally: an explicit equivalence transports interface
generators and their generated closures before the full inherited-label
kernel is concluded.

This file still does not replace matched ends, insert bonds, construct the
merged incidence or lifespan data, or prove equation (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The lines whose literal labels cannot be changed: the incoming
`H_{k-1}` line or the outgoing `H_k` root line of a selected piece. -/
def Equation588RequiredTaggedLine
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (line : Equation588TaggedLine sequence) : Prop :=
  equation588TaggedLineLabel sequence line ∈
      sequence.roots (equation587PreviousRootIndex line.1) ∨
    equation588TaggedLineLabel sequence line ∈
      sequence.roots (equation587CurrentRootIndex line.1)

/-- Exact compatibility needed only on the lines whose literal labels are
prescribed by the displayed root family.  It is weaker than asking the
original labels to have the full pushout kernel. -/
def Equation588RequiredLabelKernelExact
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H) : Prop :=
  ∀ first second : Equation588TaggedLine sequence,
    Equation588RequiredTaggedLine sequence first →
      Equation588RequiredTaggedLine sequence second →
        equation588TaggedLineLabel sequence first =
            equation588TaggedLineLabel sequence second →
          Relation.EqvGen (Equation588TaggedLineInterfaceStep sequence)
            first second

/-- A literal-label obstruction consists of two prescribed lines carrying
the same natural label in distinct adjacent-interface closure classes. -/
def Equation588RequiredLabelCollisionOutsideInterface
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H) : Prop :=
  ∃ first second : Equation588TaggedLine sequence,
    Equation588RequiredTaggedLine sequence first ∧
      Equation588RequiredTaggedLine sequence second ∧
        equation588TaggedLineLabel sequence first =
          equation588TaggedLineLabel sequence second ∧
        ¬ Relation.EqvGen (Equation588TaggedLineInterfaceStep sequence)
          first second

theorem equation588RequiredLabelCollisionOutsideInterface_iff_not_kernel
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H) :
    Equation588RequiredLabelCollisionOutsideInterface sequence ↔
      ¬ Equation588RequiredLabelKernelExact sequence := by
  classical
  constructor
  · rintro ⟨first, second, hfirst, hsecond, hlabel, hnotSame⟩ hkernel
    exact hnotSame (hkernel first second hfirst hsecond hlabel)
  · intro hnotKernel
    by_contra hnotCollision
    apply hnotKernel
    intro first second hfirst hsecond hlabel
    by_contra hnotSame
    exact hnotCollision ⟨first, second, hfirst, hsecond, hlabel, hnotSame⟩

/-- Necessity: any new global labeling which retains every prescribed
literal label and whose equality kernel is exactly the adjacent-interface
closure forces the required-label kernel condition. -/
theorem equation588RequiredLabelKernelExact_of_literal_preserving_freshening
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (freshLabel : Equation588TaggedLine sequence → ℕ)
    (preserves : ∀ line : Equation588TaggedLine sequence,
      Equation588RequiredTaggedLine sequence line →
        freshLabel line = equation588TaggedLineLabel sequence line)
    (kernel : ∀ first second : Equation588TaggedLine sequence,
      freshLabel first = freshLabel second →
        Relation.EqvGen (Equation588TaggedLineInterfaceStep sequence)
          first second) :
    Equation588RequiredLabelKernelExact sequence := by
  intro first second hfirst hsecond hlabel
  apply kernel first second
  rw [preserves first hfirst, preserves second hsecond]
  exact hlabel

/-- Therefore an explicit collision outside the interface closure rules out
every literal-preserving exact freshening, independently of how fresh labels
are chosen for the unconstrained lines. -/
theorem equation588NoLiteralPreservingExactFreshening_of_collision
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hcollision :
      Equation588RequiredLabelCollisionOutsideInterface sequence) :
    ¬ ∃ freshLabel : Equation588TaggedLine sequence → ℕ,
      (∀ line : Equation588TaggedLine sequence,
        Equation588RequiredTaggedLine sequence line →
          freshLabel line = equation588TaggedLineLabel sequence line) ∧
      (∀ first second : Equation588TaggedLine sequence,
        freshLabel first = freshLabel second →
          Relation.EqvGen (Equation588TaggedLineInterfaceStep sequence)
            first second) := by
  rintro ⟨freshLabel, preserves, kernel⟩
  exact
    (equation588RequiredLabelCollisionOutsideInterface_iff_not_kernel
      sequence).mp hcollision
      (equation588RequiredLabelKernelExact_of_literal_preserving_freshening
        sequence freshLabel preserves kernel)

/-- A pushout class is prescribed when it contains at least one line whose
literal label must remain unchanged. -/
def Equation588RequiredPushoutClass
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (line : Equation588PushoutLine sequence) : Prop :=
  ∃ source : Equation588TaggedLine sequence,
    Equation588RequiredTaggedLine sequence source ∧
      equation588PushoutLineMk sequence source = line

/-- A uniform upper bound for every source label. -/
def equation588TaggedLineLabelBound
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H) : ℕ :=
  (Finset.univ : Finset (Equation588TaggedLine sequence)).sup
    (equation588TaggedLineLabel sequence)

theorem equation588TaggedLineLabel_le_bound
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (line : Equation588TaggedLine sequence) :
    equation588TaggedLineLabel sequence line ≤
      equation588TaggedLineLabelBound sequence := by
  exact Finset.le_sup (f := equation588TaggedLineLabel sequence)
    (Finset.mem_univ line)

/-- Preserve prescribed quotient labels and place every other quotient class
strictly above every old source label. -/
def equation588FreshPushoutLabel
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (line : Equation588PushoutLine sequence) : ℕ := by
  classical
  exact if Equation588RequiredPushoutClass sequence line then
      equation588PushoutLineLabel sequence line
    else
      equation588TaggedLineLabelBound sequence + 1 +
        (Fintype.equivFin (Equation588PushoutLine sequence) line).1

theorem equation588FreshPushoutLabel_mk_of_required
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (line : Equation588TaggedLine sequence)
    (hline : Equation588RequiredTaggedLine sequence line) :
    equation588FreshPushoutLabel sequence
        (equation588PushoutLineMk sequence line) =
      equation588TaggedLineLabel sequence line := by
  classical
  rw [equation588FreshPushoutLabel, ite_eq_left]
  · rfl
  · exact ⟨line, hline, rfl⟩

theorem equation588FreshPushoutLabel_mk_of_required_class
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (line : Equation588TaggedLine sequence)
    (hline : Equation588RequiredPushoutClass sequence
      (equation588PushoutLineMk sequence line)) :
    equation588FreshPushoutLabel sequence
        (equation588PushoutLineMk sequence line) =
      equation588TaggedLineLabel sequence line := by
  classical
  rw [equation588FreshPushoutLabel, ite_eq_left hline]
  rfl

theorem equation588FreshPushoutLabel_injective
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence) :
    Function.Injective (equation588FreshPushoutLabel sequence) := by
  classical
  intro first second heq
  by_cases hfirst : Equation588RequiredPushoutClass sequence first
  · by_cases hsecond : Equation588RequiredPushoutClass sequence second
    · have hquotientLabel : equation588PushoutLineLabel sequence first =
          equation588PushoutLineLabel sequence second := by
        simpa only [equation588FreshPushoutLabel, hfirst, hsecond,
          ite_true] using heq
      rcases hfirst with ⟨firstSource, hfirstRequired, hfirstMk⟩
      rcases hsecond with ⟨secondSource, hsecondRequired, hsecondMk⟩
      have hlabel : equation588TaggedLineLabel sequence firstSource =
          equation588TaggedLineLabel sequence secondSource := by
        rw [← hfirstMk, ← hsecondMk] at hquotientLabel
        exact hquotientLabel
      have hsame := hkernel firstSource secondSource
        hfirstRequired hsecondRequired hlabel
      calc
        first = equation588PushoutLineMk sequence firstSource := hfirstMk.symm
        _ = equation588PushoutLineMk sequence secondSource :=
          (equation588PushoutLineMk_eq_iff sequence _ _).mpr hsame
        _ = second := hsecondMk
    · have hfirstClass := hfirst
      rcases hfirst with ⟨firstSource, _hfirstRequired, hfirstMk⟩
      have hle : equation588PushoutLineLabel sequence first ≤
          equation588TaggedLineLabelBound sequence := by
        rw [← hfirstMk]
        exact equation588TaggedLineLabel_le_bound sequence firstSource
      have hgt : equation588TaggedLineLabelBound sequence <
          equation588FreshPushoutLabel sequence second := by
        rw [equation588FreshPushoutLabel, ite_eq_right hsecond]
        omega
      have : equation588PushoutLineLabel sequence first =
          equation588FreshPushoutLabel sequence second := by
        rw [equation588FreshPushoutLabel, ite_eq_left hfirstClass] at heq
        exact heq
      omega
  · by_cases hsecond : Equation588RequiredPushoutClass sequence second
    · have hsecondClass := hsecond
      rcases hsecond with ⟨secondSource, _hsecondRequired, hsecondMk⟩
      have hle : equation588PushoutLineLabel sequence second ≤
          equation588TaggedLineLabelBound sequence := by
        rw [← hsecondMk]
        exact equation588TaggedLineLabel_le_bound sequence secondSource
      have hgt : equation588TaggedLineLabelBound sequence <
          equation588FreshPushoutLabel sequence first := by
        rw [equation588FreshPushoutLabel, ite_eq_right hfirst]
        omega
      have : equation588FreshPushoutLabel sequence first =
          equation588PushoutLineLabel sequence second := by
        apply heq.trans
        rw [equation588FreshPushoutLabel, ite_eq_left hsecondClass]
      omega
    · rw [equation588FreshPushoutLabel, ite_eq_right hfirst,
          equation588FreshPushoutLabel, ite_eq_right hsecond] at heq
      have hfin :
          (Fintype.equivFin (Equation588PushoutLine sequence) first).1 =
            (Fintype.equivFin (Equation588PushoutLine sequence) second).1 := by
        omega
      apply (Fintype.equivFin (Equation588PushoutLine sequence)).injective
      exact Fin.ext hfin

/-- Exact minimum-field characterization: the required-label kernel holds
if and only if some global natural labeling preserves all displayed
`H_{k-1} ∪ H_k` values and has no equality beyond the adjacent-interface
closure. -/
theorem equation588RequiredLabelKernelExact_iff_exists_literal_preserving_freshening
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H) :
    Equation588RequiredLabelKernelExact sequence ↔
      ∃ freshLabel : Equation588TaggedLine sequence → ℕ,
        (∀ line : Equation588TaggedLine sequence,
          Equation588RequiredTaggedLine sequence line →
            freshLabel line = equation588TaggedLineLabel sequence line) ∧
        (∀ first second : Equation588TaggedLine sequence,
          freshLabel first = freshLabel second →
            Relation.EqvGen (Equation588TaggedLineInterfaceStep sequence)
              first second) := by
  constructor
  · intro hkernel
    refine ⟨fun line ↦ equation588FreshPushoutLabel sequence
      (equation588PushoutLineMk sequence line), ?_, ?_⟩
    · intro line hline
      exact equation588FreshPushoutLabel_mk_of_required sequence line hline
    · intro first second hlabel
      have hquotient := equation588FreshPushoutLabel_injective
        sequence hkernel hlabel
      exact (equation588PushoutLineMk_eq_iff sequence first second).mp
        hquotient
  · rintro ⟨freshLabel, preserves, kernel⟩
    exact equation588RequiredLabelKernelExact_of_literal_preserving_freshening
      sequence freshLabel preserves kernel

/-- The fresh injective natural labeling of the abstract pushout. -/
def equation588FreshPushoutLabelEmbedding
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence) :
    Equation588PushoutLine sequence ↪ ℕ where
  toFun := equation588FreshPushoutLabel sequence
  inj' := equation588FreshPushoutLabel_injective sequence hkernel

/-- Restrict the global pushout embedding to one selected piece. -/
def equation588FreshPieceLabeling
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (k : PositiveCumulantLayerIndex ell.1) :
    LineLabeling (sequence.pieces k).1.data.incidence ℕ where
  toEmbedding :=
    { toFun := fun line ↦
        equation588FreshPushoutLabelEmbedding sequence hkernel
          (equation588PushoutLineMk sequence ⟨k, line⟩)
      inj' := by
        intro first second heq
        have hquotient : equation588PushoutLineMk sequence ⟨k, first⟩ =
            equation588PushoutLineMk sequence ⟨k, second⟩ :=
          (equation588FreshPushoutLabelEmbedding sequence hkernel).injective heq
        have hlabel := congrArg (equation588PushoutLineLabel sequence) hquotient
        exact (sequence.pieces k).1.labels.injective hlabel }

theorem equation588FreshPieceLabeling_apply_of_required
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (k : PositiveCumulantLayerIndex ell.1)
    (line : (sequence.pieces k).1.data.incidence.Line)
    (hline : Equation588RequiredTaggedLine sequence ⟨k, line⟩) :
    equation588FreshPieceLabeling sequence hkernel k line =
      (sequence.pieces k).1.labels line := by
  exact equation588FreshPushoutLabel_mk_of_required sequence ⟨k, line⟩ hline

theorem equation588FreshPieceLabeling_apply_of_required_class
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (k : PositiveCumulantLayerIndex ell.1)
    (line : (sequence.pieces k).1.data.incidence.Line)
    (hclass : Equation588RequiredPushoutClass sequence
      (equation588PushoutLineMk sequence ⟨k, line⟩)) :
    equation588FreshPieceLabeling sequence hkernel k line =
      (sequence.pieces k).1.labels line := by
  exact equation588FreshPushoutLabel_mk_of_required_class
    sequence ⟨k, line⟩ hclass

theorem equation588TaggedLineLabelBound_lt_freshPieceLabeling_of_not_required_class
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (k : PositiveCumulantLayerIndex ell.1)
    (line : (sequence.pieces k).1.data.incidence.Line)
    (hclass : ¬ Equation588RequiredPushoutClass sequence
      (equation588PushoutLineMk sequence ⟨k, line⟩)) :
    equation588TaggedLineLabelBound sequence <
      equation588FreshPieceLabeling sequence hkernel k line := by
  change equation588TaggedLineLabelBound sequence <
    equation588FreshPushoutLabel sequence
      (equation588PushoutLineMk sequence ⟨k, line⟩)
  rw [equation588FreshPushoutLabel, ite_eq_right hclass]
  omega

theorem equation588FreshPieceLabeling_apply_root
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (k : PositiveCumulantLayerIndex ell.1)
    (line : (sequence.pieces k).1.data.incidence.Line)
    (hroot : (sequence.pieces k).1.data.layers.IsRootLine line) :
    equation588FreshPieceLabeling sequence hkernel k line =
      (sequence.pieces k).1.labels line := by
  apply equation588FreshPieceLabeling_apply_of_required
  exact Or.inr (by
    rw [← sequence.piece_rootLabelSet_eq k]
    exact ((sequence.pieces k).1.labels.mem_rootLabelSet
      (sequence.pieces k).1.data.layers _).mpr ⟨line, hroot, rfl⟩)

theorem equation588FreshPieceLabeling_apply_previous
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (k : PositiveCumulantLayerIndex ell.1)
    (line : (sequence.pieces k).1.data.incidence.Line)
    (hprevious : (sequence.pieces k).1.labels line ∈
      sequence.roots (equation587PreviousRootIndex k)) :
    equation588FreshPieceLabeling sequence hkernel k line =
      (sequence.pieces k).1.labels line := by
  apply equation588FreshPieceLabeling_apply_of_required
  exact Or.inl hprevious

/-- The relabeled piece keeps all molecule carriers and well-formedness
certificates definitionally unchanged. -/
def equation588FreshPiece
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (k : PositiveCumulantLayerIndex ell.1) : LabeledMolecule where
  data := (sequence.pieces k).1.data
  wellFormed := (sequence.pieces k).1.wellFormed
  labels := equation588FreshPieceLabeling sequence hkernel k

@[simp] theorem equation588FreshPiece_data
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (k : PositiveCumulantLayerIndex ell.1) :
    (equation588FreshPiece sequence hkernel k).data =
      (sequence.pieces k).1.data :=
  rfl

@[simp] theorem equation588FreshPiece_label
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (k : PositiveCumulantLayerIndex ell.1)
    (line : (sequence.pieces k).1.data.incidence.Line) :
    (equation588FreshPiece sequence hkernel k).labels line =
      equation588FreshPieceLabeling sequence hkernel k line :=
  rfl

theorem equation588FreshPiece_rootLabelSet_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (k : PositiveCumulantLayerIndex ell.1) :
    (equation588FreshPiece sequence hkernel k).labels.rootLabelSet
        (equation588FreshPiece sequence hkernel k).data.layers =
      (sequence.pieces k).1.labels.rootLabelSet
        (sequence.pieces k).1.data.layers := by
  ext label
  simp only [LineLabeling.mem_rootLabelSet]
  constructor
  · rintro ⟨line, hroot, hlabel⟩
    refine ⟨line, hroot, ?_⟩
    rw [equation588FreshPiece_label,
      equation588FreshPieceLabeling_apply_root sequence hkernel k line hroot]
      at hlabel
    exact hlabel
  · rintro ⟨line, hroot, hlabel⟩
    refine ⟨line, hroot, ?_⟩
    rw [equation588FreshPiece_label,
      equation588FreshPieceLabeling_apply_root sequence hkernel k line hroot]
    exact hlabel

theorem equation588FreshPiece_rootLabelSet_eq_current
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (k : PositiveCumulantLayerIndex ell.1) :
    (equation588FreshPiece sequence hkernel k).labels.rootLabelSet
        (equation588FreshPiece sequence hkernel k).data.layers =
      sequence.roots (equation587CurrentRootIndex k) :=
  (equation588FreshPiece_rootLabelSet_eq sequence hkernel k).trans
    (sequence.piece_rootLabelSet_eq k)

theorem equation588PreviousRootLabel_le_bound
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (k : PositiveCumulantLayerIndex ell.1) (label : ℕ)
    (hlabel : label ∈
      sequence.roots (equation587PreviousRootIndex k)) :
    label ≤ equation588TaggedLineLabelBound sequence := by
  have hlabelSet := sequence.previousRoot_subset_labelSet k hlabel
  rcases ((sequence.pieces k).1.labels.mem_labelSet label).mp hlabelSet with
    ⟨line, hline⟩
  rw [← hline]
  exact equation588TaggedLineLabel_le_bound sequence ⟨k, line⟩

theorem equation588FreshPiece_linesLabeledBy_previous_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (k : PositiveCumulantLayerIndex ell.1) :
    (equation588FreshPiece sequence hkernel k).labels.linesLabeledBy
        (sequence.roots (equation587PreviousRootIndex k)) =
      (sequence.pieces k).1.labels.linesLabeledBy
        (sequence.roots (equation587PreviousRootIndex k)) := by
  change (equation588FreshPieceLabeling sequence hkernel k).linesLabeledBy
      (sequence.roots (equation587PreviousRootIndex k)) =
    (sequence.pieces k).1.labels.linesLabeledBy
      (sequence.roots (equation587PreviousRootIndex k))
  ext line
  rw [LineLabeling.mem_linesLabeledBy,
    LineLabeling.mem_linesLabeledBy]
  constructor
  · intro hfresh
    by_cases hclass : Equation588RequiredPushoutClass sequence
        (equation588PushoutLineMk sequence ⟨k, line⟩)
    · rw [equation588FreshPieceLabeling_apply_of_required_class
        sequence hkernel k line hclass] at hfresh
      exact hfresh
    · have hle : equation588FreshPieceLabeling sequence hkernel k line ≤
          equation588TaggedLineLabelBound sequence := by
        exact equation588PreviousRootLabel_le_bound sequence k _ hfresh
      have hgt : equation588TaggedLineLabelBound sequence <
          equation588FreshPieceLabeling sequence hkernel k line := by
        exact
          equation588TaggedLineLabelBound_lt_freshPieceLabeling_of_not_required_class
            sequence hkernel k line hclass
      omega
  · intro hold
    rw [equation588FreshPieceLabeling_apply_previous
        sequence hkernel k line hold]
    exact hold

theorem equation588FreshPiece_previousRoot_subset_labelSet
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (k : PositiveCumulantLayerIndex ell.1) :
    sequence.roots (equation587PreviousRootIndex k) ⊆
      (equation588FreshPiece sequence hkernel k).labels.labelSet := by
  intro label hlabel
  have hold := sequence.previousRoot_subset_labelSet k hlabel
  rcases ((sequence.pieces k).1.labels.mem_labelSet label).mp hold with
    ⟨line, hline⟩
  apply ((equation588FreshPiece sequence hkernel k).labels.mem_labelSet label).mpr
  refine ⟨line, ?_⟩
  rw [equation588FreshPiece_label,
    equation588FreshPieceLabeling_apply_previous
      sequence hkernel k line (hline ▸ hlabel)]
  exact hline

theorem equation588FreshPiece_isFRepresentativeAtRoot
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (k : PositiveCumulantLayerIndex ell.1) :
    Definition57ExactIsFRepresentativeAtRoot
      (parameters.definition57ParametersAt
        (equation587AmbientPositiveLayer ell k))
      k.1 (sequence.roots (equation587CurrentRootIndex k))
      (equation588FreshPiece sequence hkernel k) := by
  rcases (sequence.pieces k).2 with
    ⟨⟨hlower, hsingle, _hroot, hcomponents, hbounds, hforest⟩, hregular⟩
  exact ⟨⟨hlower, hsingle,
    (equation588FreshPiece_rootLabelSet_eq sequence hkernel k).trans
      (sequence.piece_rootLabelSet_eq k),
    hcomponents, hbounds, hforest⟩, hregular⟩

/-- The complete freshened sequence, before comparing its interface
generator to the original one. -/
def equation588FreshSequence
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence) :
    Equation587ExactRegularRepresentativeSequence parameters ell H where
  roots := sequence.roots
  pieces := fun k ↦ ⟨equation588FreshPiece sequence hkernel k,
    equation588FreshPiece_isFRepresentativeAtRoot sequence hkernel k⟩
  rootDescends := fun k ↦ ⟨
    equation588FreshPiece_previousRoot_subset_labelSet sequence hkernel k,
    by
      rw [equation588FreshPiece_linesLabeledBy_previous_eq]
      exact (sequence.rootDescends k).2⟩
  terminalRoot_eq := sequence.terminalRoot_eq

@[simp] theorem equation588FreshSequence_roots
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (i : CumulantLayerIndex ell.1) :
    (equation588FreshSequence sequence hkernel).roots i = sequence.roots i :=
  rfl

@[simp] theorem equation588FreshSequence_piece
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (k : PositiveCumulantLayerIndex ell.1) :
    ((equation588FreshSequence sequence hkernel).pieces k).1 =
      equation588FreshPiece sequence hkernel k :=
  rfl

@[simp] theorem equation588FreshSequence_piece_data
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (k : PositiveCumulantLayerIndex ell.1) :
    ((equation588FreshSequence sequence hkernel).pieces k).1.data =
      (sequence.pieces k).1.data :=
  rfl

theorem equation588FreshSequence_rootDescends
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (k : PositiveCumulantLayerIndex ell.1) :
    Definition514RootDescendsIntoLabels
      ((equation588FreshSequence sequence hkernel).pieces k).1
      ((equation588FreshSequence sequence hkernel).roots
        (equation587PreviousRootIndex k)) :=
  (equation588FreshSequence sequence hkernel).rootDescends k

theorem equation588FreshSequence_terminalRoot_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence) :
    (equation588FreshSequence sequence hkernel).roots
        (equation587TerminalRootIndex ell) = H :=
  (equation588FreshSequence sequence hkernel).terminalRoot_eq

/-- Explicit identity-on-piece-and-raw-line bridge between the freshened and
original tagged carriers.  Its presence prevents a later proof from silently
identifying the two dependent Sigma implementations. -/
def equation588FreshTaggedLineEquiv
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence) :
    Equation588TaggedLine (equation588FreshSequence sequence hkernel) ≃
      Equation588TaggedLine sequence where
  toFun := fun line ↦ ⟨line.1, line.2⟩
  invFun := fun line ↦ ⟨line.1, line.2⟩
  left_inv := by
    intro line
    rfl
  right_inv := by
    intro line
    rfl

@[simp] theorem equation588FreshTaggedLineEquiv_piece
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (line : Equation588TaggedLine
      (equation588FreshSequence sequence hkernel)) :
    (equation588FreshTaggedLineEquiv sequence hkernel line).1 = line.1 :=
  rfl

@[simp] theorem equation588FreshTaggedLineEquiv_line
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (line : Equation588TaggedLine
      (equation588FreshSequence sequence hkernel)) :
    (equation588FreshTaggedLineEquiv sequence hkernel line).2 = line.2 :=
  rfl

theorem equation588FreshSequence_interfaceLineEquiv_val
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (current next : PositiveCumulantLayerIndex ell.1)
    (hnext : current.1 + 1 = next.1)
    (line : RootLine (sequence.pieces current).1.data.layers) :
    ((equation588FreshSequence sequence hkernel).interfaceLineEquiv
        current next hnext ⟨line.1, line.2⟩).1 =
      (sequence.interfaceLineEquiv current next hnext line).1 := by
  let oldTarget :=
    (sequence.interfaceLineEquiv current next hnext line).1
  have holdTarget : (sequence.pieces next).1.labels oldTarget ∈
      sequence.roots (equation587PreviousRootIndex next) := by
    rw [← equation587CurrentRootIndex_eq_previousRootIndex_of_succ
      current next hnext]
    exact ((sequence.pieces next).1.labels.mem_linesLabeledBy
      (sequence.roots (equation587CurrentRootIndex current)) oldTarget).mp
        (sequence.interfaceLineEquiv current next hnext line).2
  apply ((equation588FreshSequence sequence hkernel).pieces next).1.labels.injective
  calc
    ((equation588FreshSequence sequence hkernel).pieces next).1.labels
        (((equation588FreshSequence sequence hkernel).interfaceLineEquiv
          current next hnext ⟨line.1, line.2⟩).1) =
      ((equation588FreshSequence sequence hkernel).pieces current).1.labels
        line.1 :=
      (equation588FreshSequence sequence hkernel).interfaceLineEquiv_label
        current next hnext ⟨line.1, line.2⟩
    _ = (sequence.pieces current).1.labels line.1 :=
      equation588FreshPieceLabeling_apply_root sequence hkernel current
        line.1 line.2
    _ = (sequence.pieces next).1.labels oldTarget :=
      (sequence.interfaceLineEquiv_label current next hnext line).symm
    _ = ((equation588FreshSequence sequence hkernel).pieces next).1.labels
        oldTarget :=
      (equation588FreshPieceLabeling_apply_previous sequence hkernel next
        oldTarget holdTarget).symm

/-- The explicit tagged-carrier equivalence transports one fresh interface
generator to exactly one original generator, and conversely. -/
theorem equation588FreshTaggedLineInterfaceStep_iff
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (first second : Equation588TaggedLine
      (equation588FreshSequence sequence hkernel)) :
    Equation588TaggedLineInterfaceStep
        (equation588FreshSequence sequence hkernel) first second ↔
      Equation588TaggedLineInterfaceStep sequence
        (equation588FreshTaggedLineEquiv sequence hkernel first)
        (equation588FreshTaggedLineEquiv sequence hkernel second) := by
  constructor
  · rintro ⟨current, next, hnext, line, hfirst, hsecond⟩
    refine ⟨current, next, hnext, ⟨line.1, line.2⟩, ?_, ?_⟩
    · change equation588FreshTaggedLineEquiv sequence hkernel first =
        ⟨current, line.1⟩
      rw [hfirst]
      rfl
    ·
      rw [hsecond]
      exact Sigma.ext rfl (heq_of_eq
        (equation588FreshSequence_interfaceLineEquiv_val
          sequence hkernel current next hnext ⟨line.1, line.2⟩))
  · rintro ⟨current, next, hnext, line, hfirst, hsecond⟩
    let freshLine : RootLine
        ((equation588FreshSequence sequence hkernel).pieces current).1.data.layers :=
      ⟨line.1, line.2⟩
    refine ⟨current, next, hnext, freshLine, ?_, ?_⟩
    · apply (equation588FreshTaggedLineEquiv sequence hkernel).injective
      calc
        equation588FreshTaggedLineEquiv sequence hkernel first =
            ⟨current, line.1⟩ := hfirst
        _ = equation588FreshTaggedLineEquiv sequence hkernel
            ⟨current, freshLine.1⟩ := rfl
    · apply (equation588FreshTaggedLineEquiv sequence hkernel).injective
      rw [hsecond]
      exact Sigma.ext rfl (heq_of_eq
        (equation588FreshSequence_interfaceLineEquiv_val
          sequence hkernel current next hnext line).symm)

/-- The same bridge at the generated equivalence-closure level. -/
theorem equation588FreshTaggedLineEqvGen_iff
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (first second : Equation588TaggedLine
      (equation588FreshSequence sequence hkernel)) :
    Relation.EqvGen (Equation588TaggedLineInterfaceStep
        (equation588FreshSequence sequence hkernel)) first second ↔
      Relation.EqvGen (Equation588TaggedLineInterfaceStep sequence)
        (equation588FreshTaggedLineEquiv sequence hkernel first)
        (equation588FreshTaggedLineEquiv sequence hkernel second) := by
  constructor
  · intro hsame
    induction hsame with
    | rel first second hstep =>
        exact Relation.EqvGen.rel _ _
          ((equation588FreshTaggedLineInterfaceStep_iff
            sequence hkernel first second).mp hstep)
    | refl line => exact Relation.EqvGen.refl _
    | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans first second third _ _ ihFirst ihSecond =>
        exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond
  · intro hsame
    have lift : ∀ {oldFirst oldSecond : Equation588TaggedLine sequence},
        Relation.EqvGen (Equation588TaggedLineInterfaceStep sequence)
            oldFirst oldSecond →
          Relation.EqvGen (Equation588TaggedLineInterfaceStep
              (equation588FreshSequence sequence hkernel))
            ((equation588FreshTaggedLineEquiv sequence hkernel).symm oldFirst)
            ((equation588FreshTaggedLineEquiv sequence hkernel).symm oldSecond) := by
      intro oldFirst oldSecond hold
      induction hold with
      | rel oldFirst oldSecond hstep =>
          apply Relation.EqvGen.rel _ _
          apply (equation588FreshTaggedLineInterfaceStep_iff sequence hkernel
            ((equation588FreshTaggedLineEquiv sequence hkernel).symm oldFirst)
            ((equation588FreshTaggedLineEquiv sequence hkernel).symm oldSecond)).mpr
          simpa using hstep
      | refl oldLine => exact Relation.EqvGen.refl _
      | symm oldFirst oldSecond _ ih =>
          exact Relation.EqvGen.symm _ _ ih
      | trans oldFirst oldSecond oldThird _ _ ihFirst ihSecond =>
          exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond
    have hsame' := lift hsame
    simpa only [Equiv.symm_apply_apply] using hsame'

/-- The fresh tagged-line label is exactly the fresh embedding of the old
pushout class selected through the explicit tagged-carrier bridge. -/
theorem equation588FreshTaggedLineLabel
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (line : Equation588TaggedLine
      (equation588FreshSequence sequence hkernel)) :
    equation588TaggedLineLabel
        (equation588FreshSequence sequence hkernel) line =
      equation588FreshPushoutLabel sequence
        (equation588PushoutLineMk sequence
          (equation588FreshTaggedLineEquiv sequence hkernel line)) :=
  rfl

/-- After freshening, equality of arbitrary source labels is exactly equality
in the adjacent-interface closure.  Thus the weaker required-label kernel is
sufficient to manufacture the full inherited-label kernel. -/
theorem equation588FreshSequence_inheritedLabelKernelExact
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence) :
    Equation588InheritedLabelKernelExact
      (equation588FreshSequence sequence hkernel) := by
  intro first second hlabel
  have hfreshLabel :
      equation588FreshPushoutLabel sequence
          (equation588PushoutLineMk sequence
            (equation588FreshTaggedLineEquiv sequence hkernel first)) =
        equation588FreshPushoutLabel sequence
          (equation588PushoutLineMk sequence
            (equation588FreshTaggedLineEquiv sequence hkernel second)) := by
    rw [← equation588FreshTaggedLineLabel sequence hkernel first,
      ← equation588FreshTaggedLineLabel sequence hkernel second]
    exact hlabel
  have hquotient :=
    equation588FreshPushoutLabel_injective sequence hkernel hfreshLabel
  have holdEqv :=
    (equation588PushoutLineMk_eq_iff sequence
      (equation588FreshTaggedLineEquiv sequence hkernel first)
      (equation588FreshTaggedLineEquiv sequence hkernel second)).mp hquotient
  exact (equation588FreshTaggedLineEqvGen_iff
    sequence hkernel first second).mpr holdEqv

/-! ## Preservation of the exact `H_0` initial-link boundary -/

theorem equation588FreshFirstPiece_initialLinkLabelSet_eq_old
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact
      data.toEquation587ExactRegularRepresentativeSequence) :
    initialLinkLabelSet
        (equation588FreshPiece
          data.toEquation587ExactRegularRepresentativeSequence hkernel
          (equation588FirstPositiveLayer ell)) =
      initialLinkLabelSet
        (data.pieces (equation588FirstPositiveLayer ell)).1 := by
  let sequence := data.toEquation587ExactRegularRepresentativeSequence
  let first := equation588FirstPositiveLayer ell
  ext label
  rw [mem_initialLinkLabelSet, mem_initialLinkLabelSet]
  constructor
  · rintro ⟨line, hlink, hlabel⟩
    have holdSupport : (data.pieces first).1.labels line ∈
        initialLinkLabelSet (data.pieces first).1 :=
      (mem_initialLinkLabelSet (data.pieces first).1 _).mpr
        ⟨line, hlink, rfl⟩
    have hprevious : (data.pieces first).1.labels line ∈
        sequence.roots (equation587PreviousRootIndex first) := by
      rw [equation588PreviousRootIndex_first_eq_zeroRootIndex]
      rw [← data.firstInitialLinkLabelSet_eq]
      exact holdSupport
    refine ⟨line, hlink, ?_⟩
    rw [equation588FreshPiece_label,
      equation588FreshPieceLabeling_apply_previous
        sequence hkernel first line hprevious] at hlabel
    exact hlabel
  · rintro ⟨line, hlink, hlabel⟩
    have holdSupport : (data.pieces first).1.labels line ∈
        initialLinkLabelSet (data.pieces first).1 :=
      (mem_initialLinkLabelSet (data.pieces first).1 _).mpr
        ⟨line, hlink, rfl⟩
    have hprevious : (data.pieces first).1.labels line ∈
        sequence.roots (equation587PreviousRootIndex first) := by
      rw [equation588PreviousRootIndex_first_eq_zeroRootIndex]
      rw [← data.firstInitialLinkLabelSet_eq]
      exact holdSupport
    refine ⟨line, hlink, ?_⟩
    rw [equation588FreshPiece_label,
      equation588FreshPieceLabeling_apply_previous
        sequence hkernel first line hprevious]
    exact hlabel

theorem equation588FreshFirstPiece_initialLinkLabelSet_eq_H0
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact
      data.toEquation587ExactRegularRepresentativeSequence) :
    initialLinkLabelSet
        (equation588FreshPiece
          data.toEquation587ExactRegularRepresentativeSequence hkernel
          (equation588FirstPositiveLayer ell)) =
      data.roots (equation588ZeroRootIndex ell) :=
  (equation588FreshFirstPiece_initialLinkLabelSet_eq_old data hkernel).trans
    data.firstInitialLinkLabelSet_eq

/-- The exact pregluing package survives the freshening: every Definition-5.7
piece, every root-descent field, terminal `H`, and the literal `H_0`
initial-link equality are retained. -/
def equation588FreshPregluingData
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact
      data.toEquation587ExactRegularRepresentativeSequence) :
    Equation588ExactRegularPregluingData parameters ell H where
  toEquation587ExactRegularRepresentativeSequence :=
    equation588FreshSequence
      data.toEquation587ExactRegularRepresentativeSequence hkernel
  firstInitialLinkLabelSet_eq :=
    equation588FreshFirstPiece_initialLinkLabelSet_eq_H0 data hkernel

theorem equation588FreshPregluingData_inheritedLabelKernelExact
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact
      data.toEquation587ExactRegularRepresentativeSequence) :
    Equation588InheritedLabelKernelExact
      (equation588FreshPregluingData data hkernel).toEquation587ExactRegularRepresentativeSequence
    :=
  equation588FreshSequence_inheritedLabelKernelExact
    data.toEquation587ExactRegularRepresentativeSequence hkernel

end

end Boltzmann.HardSphere
