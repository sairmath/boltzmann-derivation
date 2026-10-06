module

public import Boltzmann.HardSphere.Section5ActualMarkedClassPaperBound
public import Boltzmann.HardSphere.Section5ActualNextLayerScalars
public import Boltzmann.HardSphere.Section5FullSourcePaperHistory

/-!
# Original raw cumulant classes enter the native source-choice sum

Every original eligible marked class has a representative on the existing
Q-normalized section of its unmarked class. Transport its actual previous
lines and root descent through the old physical-isomorphism theorem.
Choosing one such original Choice gives an injection from the original
eligible classes. The already proved class PAPER bound and nonnegative
finite image enlargement retain coefficient one and all admissible marks.

Each full choice supplies its own complete deletion; nonfull choices have
zero weight. This is the one-layer finite row needed by the SourceChoice
induction. It does not assume or assert an initial-cumulant forest
expansion, a first-piece forest realization, or an equality with the old
unweighted geometric source sum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualRawCumulantPaperSum
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Equation587OriginalClassSections Equation587OriginalRecursiveChoices
open Section5FullSourcePaperHistory
open Definition514MarkedExactFAtRootIso
open scoped NNReal BigOperators
noncomputable section

private abbrev Eligible (caps : Definition57Parameters) (layer : ℕ) (Q : Finset ℕ) :=
  {cls : Definition514AnyRootMarkedExactFClass caps layer //
    definition514AnyRootMarkedExactFClassRootLabels caps layer cls = Q ∧
      Definition514Equation561RetainedClassEligible caps layer cls}

section ClassChoice

variable {caps : Definition57Parameters} {layer : ℕ} {Q : Finset ℕ}
  (selector : RepresentativeSection caps layer Q)

private def choiceMarked (choice : Choice selector) : Definition514MarkedExactFAtRoot caps layer Q where
  molecule := selector.choose choice.1
  previousLabels := (choiceLiteralEquiv selector choice).2.1
  previousLabels_subset := (choiceLiteralEquiv selector choice).2.2.1

private theorem choiceQualified (choice : Choice selector) :
    Definition514RootDescendsIntoLabels (choiceMarked selector choice).molecule.1
      (choiceMarked selector choice).previousLabels :=
  (choiceLiteralEquiv selector choice).2.2

private def classOfChoice (choice : Choice selector) : Eligible caps layer Q :=
  ⟨definition514AnyRootMarkedExactFClass caps layer ⟨Q, choiceMarked selector choice⟩,
    rfl, ⟨⟨Q, choiceMarked selector choice⟩, rfl, choiceQualified selector choice⟩⟩

private theorem classOfChoice_surjective : Function.Surjective (classOfChoice selector) := by
  intro retained
  obtain ⟨representative, sameClass, qualified⟩ := retained.2.2
  have sameRoots : representative.rootLabels = Q := by
    calc
      _ = definition514AnyRootMarkedExactFClassRootLabels caps layer
          (definition514AnyRootMarkedExactFClass caps layer representative) := rfl
      _ = definition514AnyRootMarkedExactFClassRootLabels caps layer retained.1 :=
        congrArg (definition514AnyRootMarkedExactFClassRootLabels caps layer) sameClass
      _ = Q := retained.2.1
  rcases representative with ⟨roots, marked⟩
  change roots = Q at sameRoots
  subst roots
  let cls := definition511FAtRootClass caps layer Q marked.molecule
  let target := selector.choose cls
  let iso : LabeledMoleculeIso marked.molecule.1 target.1 :=
    Classical.choice ((definition511FAtRootClass_eq_iff caps layer Q marked.molecule target).mp
      (selector.class_choose cls).symm)
  let pulled := iso.dataIso.pulledLabeledMolecule marked.molecule.1 target.1.wellFormed
  let physical := iso.dataIso.toPulledPhysicalIso marked.molecule.1 target.1.wellFormed
  have descends : Definition514RootDescendsIntoLabels pulled marked.previousLabels :=
    (physical.definition514RootDescendsIntoLabels_iff marked.previousLabels).mpr qualified
  let selected := pulled.labels.linesLabeledBy marked.previousLabels
  let choice : Choice selector := ⟨cls, selected, descends.2⟩
  have markedIso : Definition514MarkedExactFAtRootIso marked (choiceMarked selector choice) := {
    moleculeIso := iso
    previous_mem_map := by
      intro line
      change target.1.labels (iso.dataIso.incidenceIso.lineEquiv line) ∈ selected.image target.1.labels ↔
        marked.molecule.1.labels line ∈ marked.previousLabels
      rw [Finset.mem_image]
      simp only [target.1.labels.injective.eq_iff, exists_eq_right]
      change iso.dataIso.incidenceIso.lineEquiv line ∈ pulled.labels.linesLabeledBy marked.previousLabels ↔ _
      exact (pulled.labels.mem_linesLabeledBy marked.previousLabels
        (physical.dataIso.incidenceIso.lineEquiv line)).trans
          (Iff.of_eq (congrArg (fun label => label ∈ marked.previousLabels) (physical.label_map line))) }
  refine ⟨choice, Subtype.ext ?_⟩
  have classes : definition514AnyRootMarkedExactFClass caps layer ⟨Q, marked⟩ =
      definition514AnyRootMarkedExactFClass caps layer ⟨Q, choiceMarked selector choice⟩ :=
    Quotient.sound (show Nonempty (Definition514AnyRootMarkedExactFIso
      ⟨Q, marked⟩ ⟨Q, choiceMarked selector choice⟩) from ⟨{
        moleculeIso := markedIso.moleculeIso
        previous_mem_map := markedIso.previous_mem_map }⟩)
  exact classes.symm.trans sameClass

private def chosenChoice (retained : Eligible caps layer Q) : Choice selector :=
  Classical.choose (classOfChoice_surjective selector retained)

private theorem chosenChoice_class (retained : Eligible caps layer Q) :
    classOfChoice selector (chosenChoice selector retained) = retained :=
  Classical.choose_spec (classOfChoice_surjective selector retained)

private theorem chosenChoice_injective : Function.Injective (chosenChoice selector) := by
  intro first second same
  exact (chosenChoice_class selector first).symm.trans
    ((congrArg (classOfChoice selector) same).trans (chosenChoice_class selector second))

end ClassChoice

variable (parameters : Proposition325Parameters) (layer : ℕ) (Q : Finset ℕ)
  (positiveQ : ∀ label ∈ Q, 1 ≤ label)

private abbrev selectedSection := normalizedSections parameters layer Q
private abbrev StepChoice := Choice (selectedSection parameters layer Q)

private instance choicesFinite : Finite (StepChoice parameters layer Q) :=
  choice_finite (selectedSection parameters layer Q)
private instance choicesFintype : Fintype (StepChoice parameters layer Q) := Fintype.ofFinite _
private instance classesFinite : Finite (Eligible (layerCaps parameters layer) layer Q) :=
  definition514Equation561EligibleRetainedClass_finite Q
private instance classesFintype : Fintype (Eligible (layerCaps parameters layer) layer Q) := Fintype.ofFinite _

private abbrev markedChoice (choice : StepChoice parameters layer Q) :=
  choiceMarked (selectedSection parameters layer Q) choice

private def choiceDeletion (choice : StepChoice parameters layer Q)
    (full : (markedChoice parameters layer Q choice).molecule.1.data.IsFull) :
    AllODeletedCMolecule (markedChoice parameters layer Q choice).molecule.1.data :=
  Classical.choice (allODeletedCMolecule_nonempty_of_isFull _
    (markedChoice parameters layer Q choice).molecule.1.wellFormed full)

include positiveQ in
private theorem choiceBounds (choice : StepChoice parameters layer Q)
    (line : (markedChoice parameters layer Q choice).molecule.1.data.incidence.Line) :
    (markedChoice parameters layer Q choice).molecule.1.labels line ∈
      Finset.Icc 1 ((markedChoice parameters layer Q choice).molecule.1.labels.labelSet.sup id) := by
  let M := (markedChoice parameters layer Q choice).molecule.1
  have member : M.labels line ∈ M.labels.labelSet := (M.labels.mem_labelSet _).mpr ⟨line, rfl⟩
  refine Finset.mem_Icc.mpr ⟨?_, Finset.le_sup (f := id) member⟩
  change M.labels line ∈ (definition514QNormalizedLabeledMolecule
    (⟨Quotient.out choice.1, ∅, Finset.empty_subset _⟩ :
      Definition514MarkedExactFAtRoot (layerCaps parameters layer) layer Q)).labels.labelSet at member
  rw [definition514QNormalizedLabeledMolecule_labelSet] at member
  rcases Finset.mem_union.mp member with root | nonroot
  · exact positiveQ _ root
  · have lower : Q.sup id + 1 ≤ M.labels line := (Finset.mem_Icc.mp nonroot).1
    exact (by omega : 1 ≤ Q.sup id + 1).trans lower

variable {d : ℕ} (two : 2 ≤ parameters.Lambda layer) (hd : 2 ≤ d)
  {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)

private def choiceWeight (choice : StepChoice parameters layer Q)
    (root : Definition514RootLabelConfiguration d Q) : ℝ :=
  if full : (markedChoice parameters layer Q choice).molecule.1.data.IsFull then
    ∫ nonroot : MoleculeNonrootConfiguration d (markedChoice parameters layer Q choice).molecule.1.data,
      markedPaperStepKernel (markedChoice parameters layer Q choice) (choiceDeletion parameters layer Q choice full)
        (choiceBounds parameters layer Q positiveQ choice) hd positive tau (fun point => |fA point|)
        (fun previous => |cumulant.coherent.value (markedChoice parameters layer Q choice).previousLabels previous|)
        root nonroot
  else 0

/-- The complete original one-step Choice row on the existing normalized
section. Full choices use their own canonical deletion and weighted native
PAPER integral; every nonfull choice remains present with weight zero. -/
def normalizedChoicePaperSum (root : Definition514RootLabelConfiguration d Q) : ℝ :=
  ∑ choice : StepChoice parameters layer Q,
    choiceWeight parameters layer Q positiveQ hd positive tau fA cumulant choice root

variable (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (factorL1 : Integrable fA) (previousL1 : ∀ previous : Finset ℕ, Integrable (cumulant.coherent.value previous))

include two f0 finite factorL1 previousL1

private theorem ae_choiceWeight_nonnegative (choice : StepChoice parameters layer Q) :
    ∀ᵐ root : Definition514RootLabelConfiguration d Q ∂volume,
      0 ≤ choiceWeight parameters layer Q positiveQ hd positive tau fA cumulant choice root := by
  by_cases full : (markedChoice parameters layer Q choice).molecule.1.data.IsFull
  · have bound := ae_abs_actualMarkedRepresentativeOrbitScalar_le_paperStep
      (markedChoice parameters layer Q choice) (choiceDeletion parameters layer Q choice full)
      (choiceBounds parameters layer Q positiveQ choice)
      (choiceQualified (selectedSection parameters layer Q) choice) two hd positive tau fA cumulant.coherent
      f0 finite factorL1 (previousL1 _)
    filter_upwards [bound] with root good
    exact (abs_nonneg _).trans (by simpa only [choiceWeight, dite_eq_left full] using good)
  · exact Filter.Eventually.of_forall (fun _ => by simp only [choiceWeight, dite_eq_right full, le_refl])

private theorem ae_class_bound (retained : Eligible (layerCaps parameters layer) layer Q) :
    ∀ᵐ root : Definition514RootLabelConfiguration d Q ∂volume,
      |actualEligibleMarkedClassOrbitScalar retained two hd positive tau fA cumulant.coherent root| ≤
        choiceWeight parameters layer Q positiveQ hd positive tau fA cumulant
          (chosenChoice (selectedSection parameters layer Q) retained) root := by
  let choice := chosenChoice (selectedSection parameters layer Q) retained
  let marked := markedChoice parameters layer Q choice
  have sameClass : definition514AnyRootMarkedExactFClass (layerCaps parameters layer) layer ⟨Q, marked⟩ = retained.1 :=
    congrArg Subtype.val (chosenChoice_class (selectedSection parameters layer Q) retained)
  by_cases full : (markedChoice parameters layer Q
      (chosenChoice (selectedSection parameters layer Q) retained)).molecule.1.data.IsFull
  · have bound := ae_abs_actualEligibleMarkedClassOrbitScalar_le_paperStep marked
      (choiceDeletion parameters layer Q choice full) (choiceBounds parameters layer Q positiveQ choice)
      (choiceQualified (selectedSection parameters layer Q) choice) two hd positive tau fA cumulant.coherent
      retained sameClass f0 finite factorL1 (previousL1 _)
    filter_upwards [bound] with root good
    exact (by simpa only [choiceWeight, dite_eq_left full] using good)
  · have unsupported : ¬ (marked.molecule.1.data.IsFull ∧ marked.molecule.1.data.incidence.linkCount = 0) :=
      fun both => full both.1
    filter_upwards [ae_actualEligibleMarkedClassOrbitScalar_readback retained marked sameClass
      (choiceQualified (selectedSection parameters layer Q) choice) two hd positive tau fA cumulant.coherent]
      with root same
    rw [same, actualMarkedRepresentativeOrbitScalar, dite_eq_right unsupported, abs_zero]
    simp only [choiceWeight, dite_eq_right full, le_refl]

/-- The ORIGINAL raw eligible-class cumulant sum is bounded by the finite
native PAPER Choice row with coefficient one. The original class orbit
averages have already been bounded individually with their full factorials;
this step only enlarges their injective chosen image to all admissible marks. -/
theorem ae_abs_actualNextLayerRawCumulant_le_normalizedChoicePaperSum :
    ∀ᵐ root : Definition514RootLabelConfiguration d Q ∂volume,
      |actualNextLayerRawCumulant (layerCaps parameters layer) layer two hd positive tau fA cumulant Q root| ≤
        normalizedChoicePaperSum parameters layer Q positiveQ hd positive tau fA cumulant root := by
  have bounds := ae_all_iff.mpr (fun retained : Eligible (layerCaps parameters layer) layer Q =>
    ae_class_bound parameters layer Q positiveQ two hd positive tau fA cumulant f0 finite factorL1 previousL1 retained)
  have positiveRows := ae_all_iff.mpr (fun choice : StepChoice parameters layer Q =>
    ae_choiceWeight_nonnegative parameters layer Q positiveQ two hd positive tau fA cumulant
      f0 finite factorL1 previousL1 choice)
  filter_upwards [bounds, positiveRows] with root bounded nonnegative
  unfold actualNextLayerRawCumulant
  rw [tsum_fintype]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun retained _ => bounded retained)).trans
  let embed := chosenChoice (selectedSection parameters layer Q)
  calc
    (∑ retained : Eligible (layerCaps parameters layer) layer Q,
        choiceWeight parameters layer Q positiveQ hd positive tau fA cumulant (embed retained) root) =
      ∑ choice ∈ Finset.univ.image embed,
        choiceWeight parameters layer Q positiveQ hd positive tau fA cumulant choice root := by
          symm
          exact Finset.sum_image (fun _ _ _ _ equal =>
            chosenChoice_injective (selectedSection parameters layer Q) equal)
    _ ≤ normalizedChoicePaperSum parameters layer Q positiveQ hd positive tau fA cumulant root := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro choice _ _
      exact nonnegative choice

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualRawCumulantPaperSum

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualRawCumulantPaperSum

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Equation587OriginalClassSections Equation587OriginalRecursiveChoices
open Section5FullSourcePaperHistory
open Definition514MarkedExactFAtRootIso
open scoped NNReal BigOperators
noncomputable section

variable (parameters : Proposition325Parameters) (Q : Finset ℕ)
  (positiveQ : ∀ label ∈ Q, 1 ≤ label)
  {d : ℕ} (two : 2 ≤ parameters.Lambda 1) (hd : 2 ≤ d)
  {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : PhasePoint d → ℝ)
  (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)

/-- The original first-layer native PAPER Choice row restricted to the
actual full/no-initial-link support. Every retained weight is unchanged,
including its original deletion, complete fiber, and previous-label input.
The literal initial forest has not yet been attached. -/
def normalizedNoLinkChoicePaperSum
    (root : Definition514RootLabelConfiguration d Q) : ℝ :=
  ∑ choice : StepChoice parameters 1 Q,
    if (markedChoice parameters 1 Q choice).molecule.1.data.IsFull ∧
        (markedChoice parameters 1 Q choice).molecule.1.data.incidence.linkCount = 0 then
      choiceWeight parameters 1 Q positiveQ hd positive tau fA cumulant choice root
    else 0

variable (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (factorL1 : Integrable fA)
  (previousL1 : ∀ previous : Finset ℕ, Integrable (cumulant.coherent.value previous))

include two f0 finite factorL1 previousL1 in
/-- The actual first-layer raw cumulant is bounded by only its original
full/no-initial-link PAPER Choice row. The old eligible-class injection and
finite image enlargement are retained; unsupported original class scalars
vanish by their existing representative readback. -/
theorem ae_abs_actualNextLayerRawCumulant_le_normalizedNoLinkChoicePaperSum :
    ∀ᵐ root : Definition514RootLabelConfiguration d Q ∂volume,
      |actualNextLayerRawCumulant (layerCaps parameters 1) 1 two hd positive tau fA cumulant Q root| ≤
        normalizedNoLinkChoicePaperSum parameters Q positiveQ hd positive tau fA cumulant root := by
  let row := fun (choice : StepChoice parameters 1 Q)
      (root : Definition514RootLabelConfiguration d Q) =>
    if (markedChoice parameters 1 Q choice).molecule.1.data.IsFull ∧
        (markedChoice parameters 1 Q choice).molecule.1.data.incidence.linkCount = 0 then
      choiceWeight parameters 1 Q positiveQ hd positive tau fA cumulant choice root
    else 0
  have eachClass : ∀ retained : Eligible (layerCaps parameters 1) 1 Q,
      ∀ᵐ root : Definition514RootLabelConfiguration d Q ∂volume,
        |actualEligibleMarkedClassOrbitScalar retained two hd positive tau fA cumulant.coherent root| ≤
          row (chosenChoice (selectedSection parameters 1 Q) retained) root := by
    intro retained
    let choice := chosenChoice (selectedSection parameters 1 Q) retained
    let marked := markedChoice parameters 1 Q choice
    by_cases supported : marked.molecule.1.data.IsFull ∧
        marked.molecule.1.data.incidence.linkCount = 0
    · filter_upwards [ae_class_bound parameters 1 Q positiveQ two hd positive tau fA cumulant
        f0 finite factorL1 previousL1 retained] with root bounded
      change |actualEligibleMarkedClassOrbitScalar retained two hd positive tau fA cumulant.coherent root| ≤
        if marked.molecule.1.data.IsFull ∧ marked.molecule.1.data.incidence.linkCount = 0 then
          choiceWeight parameters 1 Q positiveQ hd positive tau fA cumulant choice root
        else 0
      rw [ite_eq_left supported]
      exact bounded
    · have sameClass :
          definition514AnyRootMarkedExactFClass (layerCaps parameters 1) 1 ⟨Q, marked⟩ = retained.1 :=
        congrArg Subtype.val (chosenChoice_class (selectedSection parameters 1 Q) retained)
      filter_upwards [ae_actualEligibleMarkedClassOrbitScalar_readback retained marked sameClass
        (choiceQualified (selectedSection parameters 1 Q) choice) two hd positive tau fA cumulant.coherent]
        with root same
      rw [same, actualMarkedRepresentativeOrbitScalar, dite_eq_right supported, abs_zero]
      change 0 ≤
        if marked.molecule.1.data.IsFull ∧ marked.molecule.1.data.incidence.linkCount = 0 then
          choiceWeight parameters 1 Q positiveQ hd positive tau fA cumulant choice root
        else 0
      simp only [ite_eq_right supported, le_refl]
  have eachRow : ∀ choice : StepChoice parameters 1 Q,
      ∀ᵐ root : Definition514RootLabelConfiguration d Q ∂volume,
        0 ≤ row choice root := by
    intro choice
    filter_upwards [ae_choiceWeight_nonnegative parameters 1 Q positiveQ two hd positive tau fA cumulant
      f0 finite factorL1 previousL1 choice] with root nonnegative
    dsimp only [row]
    split_ifs
    · exact nonnegative
    · exact le_rfl
  have bounds := ae_all_iff.mpr eachClass
  have positiveRows := ae_all_iff.mpr eachRow
  filter_upwards [bounds, positiveRows] with root bounded nonnegative
  unfold actualNextLayerRawCumulant
  rw [tsum_fintype]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun retained _ => bounded retained)).trans
  let embed := chosenChoice (selectedSection parameters 1 Q)
  calc
    (∑ retained : Eligible (layerCaps parameters 1) 1 Q, row (embed retained) root) =
        ∑ choice ∈ Finset.univ.image embed, row choice root := by
      symm
      exact Finset.sum_image (fun _ _ _ _ equal =>
        chosenChoice_injective (selectedSection parameters 1 Q) equal)
    _ ≤ normalizedNoLinkChoicePaperSum parameters Q positiveQ hd positive tau fA cumulant root := by
      change (∑ choice ∈ Finset.univ.image embed, row choice root) ≤ ∑ choice, row choice root
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro choice _ _
      exact nonnegative choice

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualRawCumulantPaperSum
