module

public import Boltzmann.HardSphere.Proposition72TCompleteCode
public import Boltzmann.HardSphere.ExactDefinition320TErrorRootFiberFinite
public import Boltzmann.Molecule.Section14TErrorGeometry

/-!
# The Proposition 7.2 count for the corrected error family `T^err`

Locked source: arXiv:2408.07818v3, Section 14.3, printed page 175: for the
sub-leading molecules `M`, including `M ∈ T^err_{Lambda_ell}`, "The same
proof of Proposition 7.2 allows us to bound the number of molecules `M` by
`C^n |log eps|^{C* rho}`", where `n = |M|` and the extra O-atom of an error
molecule creates a cycle.

Every corrected `T^err` representative is a single-layer molecule with no
initial link and a unique root labeled one. Its complete original singleton
incidence code (fixed atom number, `rho - 1` extra edges, empty-edge count,
line carrier) and one root mark therefore determine its Definition-3.3 class,
exactly as for `T`. The only change from the existing `T` code is the
empty-edge coordinate: it is bounded here by the line cap, since empty edges
inject into lines, and no component clause of the target is needed.

The count is by the TARGET atom number and the TARGET Definition-7.1 `rho`.
The chosen generation certificate of each class reads back the source by
`n_source = n - 1` and `rho_source = rho - 1`.

No natural-cap logarithmic estimate, analytic bound or class-sum
estimate is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14TErrorCounting

open Classical Boltzmann.Molecule
noncomputable section

/-! ## The single-root complete code -/

/-- The complete finite code carrier of a single-layer, single-root molecule:
the bounded incidence code with `rho - 1` extra edges and at most `P` empty
edges, together with one root mark on its common line carrier. -/
abbrev SingleRootCompleteCode (totalAtoms rho P : ℕ) :=
  Σ code : Proposition72BoundedLayerCode totalAtoms (rho - 1) P P,
    Proposition72RootSubsetChoices code.realized 1

instance instFiniteSingleRootCompleteCode (totalAtoms rho P : ℕ) :
    Finite (SingleRootCompleteCode totalAtoms rho P) := inferInstance

/-- Count of the whole single-root code carrier. -/
theorem singleRootCompleteCode_card_le (totalAtoms rho P : ℕ) :
    Nat.card (SingleRootCompleteCode totalAtoms rho P) ≤
      ((3125 * 2 ^ 33) ^ totalAtoms * (4 * totalAtoms) ^ (2 * (rho - 1)) * (P + 1)) * P := by
  letI : Fintype (Proposition72BoundedLayerCode totalAtoms (rho - 1) P P) := Fintype.ofFinite _
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _code : Proposition72BoundedLayerCode totalAtoms (rho - 1) P P, P := by
      apply Finset.sum_le_sum
      intro code _
      simpa only [pow_one] using proposition72RootSubsetChoices_card_le code.realized 1 P code.lines_card_le
    _ = Nat.card (Proposition72BoundedLayerCode totalAtoms (rho - 1) P P) * P := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right P (proposition72BoundedLayerCode_card_le totalAtoms (rho - 1) P P)

/-! ## Single-layer, single-root molecules -/

/-- The three shape facts shared by corrected `T` and `T^err` representatives
that the complete code uses: one physical layer, no initial link, and a unique
root labeled one. -/
structure SingleRootShape (M : LabeledMolecule) : Prop where
  singleton : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi
  noLinks : M.data.incidence.linkCount = 0
  root : MoleculeData.HasUniqueRootLabeledOne M

/-- Empty edges inject into lines through their owners. -/
theorem emptyEdge_card_le_lineCount (M : LabeledMolecule) :
    Fintype.card (Proposition72EmptyEdge M) ≤ M.data.incidence.lineCount := by
  have injective : Function.Injective
      (fun edge : Proposition72EmptyEdge M => M.data.incidence.lineOfEdge edge.1) := by
    intro first second same
    exact Subtype.ext (M.data.lineOfEdge_injOn_emptyEnds M.wellFormed first.2 second.2 same)
  calc
    _ ≤ Fintype.card M.data.incidence.Line := Fintype.card_le_of_injective _ injective
    _ = M.data.incidence.lineCount := Identity.card

namespace SingleRootShape

variable {M : LabeledMolecule}

/-- Every atom lies in the sole layer. -/
theorem atomsAt_top_eq_univ (shape : SingleRootShape M) :
    M.data.layers.atomsAt M.data.layers.bounds.top = Finset.univ :=
  Finset.eq_univ_of_forall (proposition72Singleton_allAtoms M shape.singleton)

/-- The sole-layer recollision number is the whole-molecule one. -/
theorem layerRecollisionNumber_top_eq (shape : SingleRootShape M) :
    M.layerRecollisionNumber M.data.layers.bounds.top =
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ := by
  unfold LabeledMolecule.layerRecollisionNumber
  rw [shape.atomsAt_top_eq_univ]

/-- Definition 7.1 for a single-root molecule: `s_0 = 0`, one crossing, and
the sole-layer recollision number. -/
theorem definition71Rho_eq (shape : SingleRootShape M) :
    M.definition71Rho = 1 + (M.layerRecollisionNumber M.data.layers.bounds.top).toNat := by
  letI : Unique (AtomLayer M.data.layers.bounds) :=
    ⟨⟨M.data.layers.bounds.top⟩, fun layer => proposition72Singleton_layer_eq_top M shape.singleton layer⟩
  unfold LabeledMolecule.definition71Rho
  rw [proposition72InitialSupport_eq_zero_of_noLinks M shape.noLinks]
  simp only [Finset.univ_unique, Finset.sum_singleton, Nat.zero_add]
  exact congrArg (fun s => s + (M.layerRecollisionNumber M.data.layers.bounds.top).toNat)
    shape.root.topLayerCrossingCard_eq_one

/-- Definition 7.1's `rho` is one plus the whole recollision number. -/
theorem definition71Rho_eq_one_add_recollisionNumber (shape : SingleRootShape M) :
    M.definition71Rho =
      1 + (M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ).toNat := by
  rw [shape.definition71Rho_eq, shape.layerRecollisionNumber_top_eq]

/-- The direct singleton presentation of the original molecule. -/
def presentation (shape : SingleRootShape M) : Proposition72SingleLayerPresentation :=
  proposition72SingletonPresentation M shape.singleton

/-- The bounded incidence reader with the original atom number, `rho - 1`
extra edges and the empty count bounded by the line cap. -/
def boundedLayerCode (shape : SingleRootShape M) (totalAtoms rho P : ℕ)
    (atoms : M.data.incidence.atomCount = totalAtoms) (budget : M.definition71Rho = rho)
    (lines : M.data.incidence.lineCount ≤ P) :
    Proposition72BoundedLayerCode totalAtoms (rho - 1) P P :=
  proposition72BoundedLayerCodeOfPresentation shape.presentation totalAtoms (rho - 1) P P
    ((proposition72SingletonPresentation_atoms M shape.singleton).trans atoms)
    (by
      have profile := shape.definition71Rho_eq
      have read := proposition72SingletonPresentation_extra M shape.singleton
      change shape.presentation.incidenceCode.1.2.1 = _ at read
      omega)
    ((emptyEdge_card_le_lineCount M).trans lines) lines

/-- The reader keeps the whole actual incidence code. -/
theorem boundedLayerCode_readback (shape : SingleRootShape M) (totalAtoms rho P : ℕ)
    (atoms : M.data.incidence.atomCount = totalAtoms) (budget : M.definition71Rho = rho)
    (lines : M.data.incidence.lineCount ≤ P) :
    (shape.boundedLayerCode totalAtoms rho P atoms budget lines).realized.1 =
      shape.presentation.incidenceCode :=
  proposition72BoundedLayerCodeOfPresentation_readback _ _ _ _ _ _ _ _ _

/-- The original presentation in the code-dependent carrier. -/
def finitePresentation (shape : SingleRootShape M) (totalAtoms rho P : ℕ)
    (atoms : M.data.incidence.atomCount = totalAtoms) (budget : M.definition71Rho = rho)
    (lines : M.data.incidence.lineCount ≤ P) :
    Proposition72PresentationOfCode (shape.boundedLayerCode totalAtoms rho P atoms budget lines).realized :=
  ⟨shape.presentation, (shape.boundedLayerCode_readback totalAtoms rho P atoms budget lines).symm⟩

/-- The root subset has its original cardinality one. -/
theorem finitePresentation_roots_card (shape : SingleRootShape M) (totalAtoms rho P : ℕ)
    (atoms : M.data.incidence.atomCount = totalAtoms) (budget : M.definition71Rho = rho)
    (lines : M.data.incidence.lineCount ≤ P) :
    (shape.finitePresentation totalAtoms rho P atoms budget lines).roots.card = 1 := by
  rw [Proposition72PresentationOfCode.roots_card]
  exact M.data.layers.linesCrossingAt_top_eq_rootLines ▸ shape.root.topLayerCrossingCard_eq_one

/-- The complete actual single-root code. -/
def completeCode (shape : SingleRootShape M) (totalAtoms rho P : ℕ)
    (atoms : M.data.incidence.atomCount = totalAtoms) (budget : M.definition71Rho = rho)
    (lines : M.data.incidence.lineCount ≤ P) : SingleRootCompleteCode totalAtoms rho P :=
  ⟨shape.boundedLayerCode totalAtoms rho P atoms budget lines,
    ⟨(shape.finitePresentation totalAtoms rho P atoms budget lines).roots,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        shape.finitePresentation_roots_card totalAtoms rho P atoms budget lines⟩⟩⟩

end SingleRootShape

/-- Exact incidence and root-subset readbacks of a single-root code. -/
structure CodeRealization {M : LabeledMolecule} (shape : SingleRootShape M) {totalAtoms rho P : ℕ}
    (code : SingleRootCompleteCode totalAtoms rho P) : Prop where
  incidence : shape.presentation.incidenceCode = code.1.realized.1
  roots : Proposition72PresentationOfCode.roots (⟨shape.presentation, incidence⟩ :
    Proposition72PresentationOfCode code.1.realized) = code.2.1

namespace CodeRealization

variable {M N : LabeledMolecule} {shapeM : SingleRootShape M} {shapeN : SingleRootShape N}
variable {totalAtoms rho P : ℕ} {code : SingleRootCompleteCode totalAtoms rho P}

/-- The realization supplies the original presentation in the common fiber. -/
def presentation (readback : CodeRealization shapeM code) :
    Proposition72PresentationOfCode code.1.realized :=
  ⟨shapeM.presentation, readback.incidence⟩

private theorem links_empty (readback : CodeRealization shapeM code) :
    readback.presentation.links = ∅ := by
  apply Finset.card_eq_zero.mp
  rw [Proposition72PresentationOfCode.links_card]
  exact shapeM.noLinks

/-- Equal codes and equal physical bounds recover the molecule data. -/
def dataIso (left : CodeRealization shapeM code) (right : CodeRealization shapeN code)
    (sameBounds : M.data.layers.bounds = N.data.layers.bounds) : MoleculeDataIso M.data N.data :=
  left.presentation.moleculeIso right.presentation
    (left.links_empty.trans right.links_empty.symm) (left.roots.trans right.roots.symm)
    sameBounds shapeM.singleton

/-- The unique root label one gives the Definition-3.3 root-label law. -/
def labeledIso (left : CodeRealization shapeM code) (right : CodeRealization shapeN code)
    (sameBounds : M.data.layers.bounds = N.data.layers.bounds) : LabeledMoleculeIso M N where
  dataIso := left.dataIso right sameBounds
  rootLabel_map line root :=
    (shapeN.root.2 _ ((left.dataIso right sameBounds).isRootLine_iff line |>.mpr root)).trans
      (shapeM.root.2 line root).symm

end CodeRealization

namespace SingleRootShape

variable {M N : LabeledMolecule}

/-- Every actual complete code has its exact readbacks. -/
theorem completeCode_realization (shape : SingleRootShape M) (totalAtoms rho P : ℕ)
    (atoms : M.data.incidence.atomCount = totalAtoms) (budget : M.definition71Rho = rho)
    (lines : M.data.incidence.lineCount ≤ P) :
    CodeRealization shape (shape.completeCode totalAtoms rho P atoms budget lines) where
  incidence := (shape.boundedLayerCode_readback totalAtoms rho P atoms budget lines).symm
  roots := rfl

/-- Equal actual single-root codes, with equal physical bounds, construct the
original labeled isomorphism. -/
def completeCode_eq_labeledIso (shape : SingleRootShape M) (totalAtoms rho P : ℕ)
    (atoms : M.data.incidence.atomCount = totalAtoms) (budget : M.definition71Rho = rho)
    (lines : M.data.incidence.lineCount ≤ P) (shapeN : SingleRootShape N)
    (atomsN : N.data.incidence.atomCount = totalAtoms) (budgetN : N.definition71Rho = rho)
    (linesN : N.data.incidence.lineCount ≤ P)
    (sameBounds : M.data.layers.bounds = N.data.layers.bounds)
    (same : shape.completeCode totalAtoms rho P atoms budget lines =
      shapeN.completeCode totalAtoms rho P atomsN budgetN linesN) : LabeledMoleculeIso M N := by
  have left : CodeRealization shape (shapeN.completeCode totalAtoms rho P atomsN budgetN linesN) :=
    same ▸ shape.completeCode_realization totalAtoms rho P atoms budget lines
  exact left.labeledIso (shapeN.completeCode_realization totalAtoms rho P atomsN budgetN linesN) sameBounds

end SingleRootShape

/-! ## Corrected `T^err` representatives -/

namespace TErrorRepresentative

variable {parameters : MoleculeData.Definition320TParameters} {M : LabeledMolecule}

/-- A corrected `T^err` representative has the single-root shape. -/
theorem singleRootShape (hT : MoleculeData.ExactIsTErrorRepresentative parameters M) :
    SingleRootShape M := by
  obtain ⟨generation⟩ := hT
  have bounds := MoleculeData.ExactIsTErrorRepresentative.layers_bounds_eq ⟨generation⟩
  refine ⟨?_, generation.section14_data.2.1, generation.section14_unique_root⟩
  rw [bounds]
  rfl

end TErrorRepresentative

/-- The `T^err` classes with fixed target atom number and target
Definition-7.1 `rho`, read on the canonical representative. -/
abbrev TErrorFixedSizeRhoClass (parameters : MoleculeData.Definition320TParameters)
    (totalAtoms rho : ℕ) :=
  {errorClass : ExactDefinition320TError parameters //
    (Quotient.out errorClass).1.data.incidence.atomCount = totalAtoms ∧
      (Quotient.out errorClass).1.definition71Rho = rho}

variable (parameters : MoleculeData.Definition320TParameters) (totalAtoms rho : ℕ)

/-- The complete actual code of one fixed-size, fixed-rho `T^err` class, with
the original line cap of the `T` parameters. -/
def tErrorClassCode (errorClass : TErrorFixedSizeRhoClass parameters totalAtoms rho) :
    SingleRootCompleteCode totalAtoms rho parameters.exactTLineBound :=
  (TErrorRepresentative.singleRootShape (Quotient.out errorClass.1).2).completeCode
    totalAtoms rho parameters.exactTLineBound errorClass.2.1 errorClass.2.2
    (MoleculeData.ExactIsTErrorRepresentative.lineCount_le (Quotient.out errorClass.1).2)

/-- Equal codes are equal `T^err` classes. -/
theorem tErrorClassCode_injective :
    Function.Injective (tErrorClassCode parameters totalAtoms rho) := by
  intro first second same
  let M := Quotient.out first.1
  let N := Quotient.out second.1
  have sameBounds : M.1.data.layers.bounds = N.1.data.layers.bounds :=
    (MoleculeData.ExactIsTErrorRepresentative.layers_bounds_eq M.2).trans
      (MoleculeData.ExactIsTErrorRepresentative.layers_bounds_eq N.2).symm
  have iso := (TErrorRepresentative.singleRootShape M.2).completeCode_eq_labeledIso
    totalAtoms rho parameters.exactTLineBound first.2.1 first.2.2
    (MoleculeData.ExactIsTErrorRepresentative.lineCount_le M.2)
    (TErrorRepresentative.singleRootShape N.2) second.2.1 second.2.2
    (MoleculeData.ExactIsTErrorRepresentative.lineCount_le N.2) sameBounds same
  have classes : Quotient.mk (representativeSetoid (MoleculeData.ExactIsTErrorRepresentative parameters)) M =
      Quotient.mk (representativeSetoid (MoleculeData.ExactIsTErrorRepresentative parameters)) N :=
    Quotient.sound ⟨iso⟩
  apply Subtype.ext
  exact (Quotient.out_eq first.1).symm.trans (classes.trans (Quotient.out_eq second.1))

/-- Each fixed-size, fixed-rho `T^err` fiber is finite. -/
theorem tErrorFixedSizeRhoClass_finite : Finite (TErrorFixedSizeRhoClass parameters totalAtoms rho) :=
  Finite.of_injective _ (tErrorClassCode_injective parameters totalAtoms rho)

/-- The Proposition 7.2 code count of the `T^err` classes with fixed target
`n = |M|` and fixed target Definition-7.1 `rho`, with the original line cap
`P = A_ell Lambda_ell^2` of the `T` parameters. -/
theorem tErrorFixedSizeRhoClass_card_le :
    Nat.card (TErrorFixedSizeRhoClass parameters totalAtoms rho) ≤
      ((3125 * 2 ^ 33) ^ totalAtoms * (4 * totalAtoms) ^ (2 * (rho - 1)) *
        (parameters.exactTLineBound + 1)) * parameters.exactTLineBound :=
  (Nat.card_le_card_of_injective _ (tErrorClassCode_injective parameters totalAtoms rho)).trans
    (singleRootCompleteCode_card_le totalAtoms rho parameters.exactTLineBound)

/-! ## Readback of the chosen generation certificate -/

variable {parameters}

/-- The generation certificate chosen for the canonical representative, the
same choice as the one used by the own-root error mass. -/
def errorClassGeneration (errorClass : ExactDefinition320TError parameters) :
    ExactDefinition320TErrorGeneration parameters (Quotient.out errorClass).1 :=
  Classical.choice (Quotient.out errorClass).2

/-- A corrected `T` representative has the single-root shape. -/
theorem exactT_singleRootShape {M : LabeledMolecule}
    (hT : MoleculeData.ExactIsTRepresentative parameters M) : SingleRootShape M :=
  ⟨hT.1.trans hT.2.1.symm, hT.2.2.1, hT.2.2.2.1⟩

/-- One certified O-creation adds exactly one atom. -/
theorem generation_atomCount {M : LabeledMolecule}
    (generation : ExactDefinition320TErrorGeneration parameters M) :
    M.data.incidence.atomCount = generation.source.data.incidence.atomCount + 1 :=
  generation.section14_data.2.2.1

/-- One certified O-creation raises Definition 7.1's `rho` by exactly one. -/
theorem generation_definition71Rho {M : LabeledMolecule}
    (generation : ExactDefinition320TErrorGeneration parameters M) :
    M.definition71Rho = generation.source.definition71Rho + 1 := by
  have target := (TErrorRepresentative.singleRootShape ⟨generation⟩).definition71Rho_eq_one_add_recollisionNumber
  have source := (exactT_singleRootShape generation.source_isExactT).definition71Rho_eq_one_add_recollisionNumber
  have read := generation.section14_data.2.2.2
  have nonnegative := generation.source.data.incidence.recollisionNumber_nonneg
    generation.source.wellFormed.bondOrientation Finset.univ
  rw [target, source, read]
  omega

end
end Boltzmann.HardSphere.Section14TErrorCounting
