module

public import Boltzmann.HardSphere.Proposition72TNumericProfile
public import Boltzmann.HardSphere.Proposition72FiniteCodeCarrier
public import Boltzmann.HardSphere.Proposition72FixedCodeMoleculeIso

/-!
# Complete finite T code, actual reader and full original labeled recovery

The original T singleton has no initial links and its unique root label
is fixed to one. Its full code therefore contains the complete bounded
incidence code and the actual root subset. All other fields are recovered
from original source clauses and the established complete singleton decoder.
No source isomorphism, root/line map or reconstruction conclusion is input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
noncomputable section

/-- The entire finite T carrier, with all incidence and root alternatives. -/
abbrev Proposition72TCompleteCode (totalAtoms rho P : ℕ) :=
  Σ code : Proposition72BoundedLayerCode totalAtoms (rho - 1) 1 P,
    Proposition72RootSubsetChoices code.realized 1

/-- The complete T carrier is finite independently of its cardinality bound. -/
instance instFiniteProposition72TCompleteCode (totalAtoms rho P : ℕ) :
    Finite (Proposition72TCompleteCode totalAtoms rho P) := inferInstance

/-- Count all incidence alternatives and every possible singleton root mark. -/
theorem proposition72TCompleteCode_card_le (totalAtoms rho P : ℕ) :
    Nat.card (Proposition72TCompleteCode totalAtoms rho P) ≤
      ((3125 * 2 ^ 33) ^ totalAtoms * (4 * totalAtoms) ^ (2 * (rho - 1)) * 2) * P := by
  letI : Fintype (Proposition72BoundedLayerCode totalAtoms (rho - 1) 1 P) := Fintype.ofFinite _
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _code : Proposition72BoundedLayerCode totalAtoms (rho - 1) 1 P, P := by
      apply Finset.sum_le_sum
      intro code _
      simpa only [pow_one] using proposition72RootSubsetChoices_card_le code.realized 1 P code.lines_card_le
    _ = Nat.card (Proposition72BoundedLayerCode totalAtoms (rho - 1) 1 P) * P := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right P (proposition72BoundedLayerCode_card_le totalAtoms (rho - 1) 1 P)

variable {parameters : MoleculeData.Definition320TParameters} {M N : LabeledMolecule}
variable (source : MoleculeData.ExactIsTRepresentative parameters M)
variable (totalAtoms rho P : ℕ)
variable (atoms : M.data.incidence.atomCount = totalAtoms) (budget : M.definition71Rho = rho)
variable (lines : M.data.incidence.lineCount ≤ P)

/-- The original T presentation in the exact code-dependent canonical carrier. -/
def proposition72TFinitePresentation :
    Proposition72PresentationOfCode (proposition72TBoundedLayerCode source totalAtoms rho P atoms budget lines).realized :=
  ⟨proposition72TPresentation source,
    (proposition72TBoundedLayerCode_readback source totalAtoms rho P atoms budget lines).symm⟩

/-- The actual root subset has its original exact cardinality one. -/
theorem proposition72TFinitePresentation_roots_card :
    (proposition72TFinitePresentation source totalAtoms rho P atoms budget lines).roots.card = 1 := by
  rw [Proposition72PresentationOfCode.roots_card]
  exact M.data.layers.linesCrossingAt_top_eq_rootLines ▸ source.2.2.2.1.topLayerCrossingCard_eq_one

/-- Complete actual original T code, with no extra label or representative cost. -/
def proposition72TActualCompleteCode : Proposition72TCompleteCode totalAtoms rho P :=
  ⟨proposition72TBoundedLayerCode source totalAtoms rho P atoms budget lines,
    ⟨(proposition72TFinitePresentation source totalAtoms rho P atoms budget lines).roots,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        proposition72TFinitePresentation_roots_card source totalAtoms rho P atoms budget lines⟩⟩⟩

/-- Only exact actual incidence-code and root-subset readbacks are stored. -/
structure Proposition72TCodeRealization (code : Proposition72TCompleteCode totalAtoms rho P) : Prop where
  incidence : (proposition72TPresentation source).incidenceCode = code.1.realized.1
  roots : Proposition72PresentationOfCode.roots (⟨proposition72TPresentation source, incidence⟩ :
    Proposition72PresentationOfCode code.1.realized) = code.2.1

namespace Proposition72TCodeRealization

variable {totalAtoms rho P : ℕ} {code : Proposition72TCompleteCode totalAtoms rho P}
variable {sourceM : MoleculeData.ExactIsTRepresentative parameters M}
variable {sourceN : MoleculeData.ExactIsTRepresentative parameters N}

/-- The code realization supplies the original presentation in the common fiber. -/
def presentation (readback : Proposition72TCodeRealization sourceM totalAtoms rho P code) :
    Proposition72PresentationOfCode code.1.realized :=
  ⟨proposition72TPresentation sourceM, readback.incidence⟩

private theorem links_empty (readback : Proposition72TCodeRealization sourceM totalAtoms rho P code) :
    readback.presentation.links = ∅ := by
  apply Finset.card_eq_zero.mp
  rw [Proposition72PresentationOfCode.links_card]
  exact sourceM.2.2.1

/-- Equal actual T codes recover every original molecule-data field, using
the same literal singleton bounds and the source's absence of initial links. -/
def originalDataIso
    (left : Proposition72TCodeRealization sourceM totalAtoms rho P code)
    (right : Proposition72TCodeRealization sourceN totalAtoms rho P code) : MoleculeDataIso M.data N.data :=
  left.presentation.moleculeIso right.presentation
    (left.links_empty.trans right.links_empty.symm) (left.roots.trans right.roots.symm)
    (sourceM.layers_bounds_eq.trans sourceN.layers_bounds_eq.symm)
    (sourceM.1.trans sourceM.2.1.symm)

/-- The unique original label one proves the full Definition-3.3 root-label
law for that same decoded data isomorphism; no label map is assumed. -/
def originalLabeledIso
    (left : Proposition72TCodeRealization sourceM totalAtoms rho P code)
    (right : Proposition72TCodeRealization sourceN totalAtoms rho P code) : LabeledMoleculeIso M N where
  dataIso := left.originalDataIso right
  rootLabel_map line root :=
    (sourceN.2.2.2.1.2 _ ((left.originalDataIso right).isRootLine_iff line |>.mpr root)).trans
      (sourceM.2.2.2.1.2 line root).symm

end Proposition72TCodeRealization

/-- Every actual complete T reader has its exact source readbacks. -/
theorem proposition72TActualCompleteCode_realization :
    Proposition72TCodeRealization source totalAtoms rho P
      (proposition72TActualCompleteCode source totalAtoms rho P atoms budget lines) where
  incidence := (proposition72TBoundedLayerCode_readback source totalAtoms rho P atoms budget lines).symm
  roots := rfl

/-- Equality of the actual finite T codes constructs the ORIGINAL labeled
isomorphism, preserving the original layer number and all five raw carriers. -/
def proposition72TActualCompleteCode_eq_labeledIso
    (sourceN : MoleculeData.ExactIsTRepresentative parameters N)
    (atomsN : N.data.incidence.atomCount = totalAtoms) (budgetN : N.definition71Rho = rho)
    (linesN : N.data.incidence.lineCount ≤ P)
    (same : proposition72TActualCompleteCode source totalAtoms rho P atoms budget lines =
      proposition72TActualCompleteCode sourceN totalAtoms rho P atomsN budgetN linesN) : LabeledMoleculeIso M N := by
  have left : Proposition72TCodeRealization source totalAtoms rho P
      (proposition72TActualCompleteCode sourceN totalAtoms rho P atomsN budgetN linesN) :=
    same ▸ proposition72TActualCompleteCode_realization source totalAtoms rho P atoms budget lines
  exact left.originalLabeledIso
    (proposition72TActualCompleteCode_realization sourceN totalAtoms rho P atomsN budgetN linesN)

end
end Boltzmann.HardSphere
