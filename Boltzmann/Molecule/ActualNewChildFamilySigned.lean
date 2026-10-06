module

public import Boltzmann.Molecule.ActualNewChildFamilyCut
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Actual new-child family: signed native-root transport

Actual original/free anchor bonds recover each native root. The two root
readers are measurable embeddings and transport the already independently
defined source/selected measures. This gives genuine L1 equivalences, not
assumed measurability of an arbitrary test. The inner translated-copy law
evaluates at the SAME selected assignment. Empty families and dimension zero
are retained. No general kernel, contact measure or whole-tree law is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNewChildFamilySigned

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutAnchors
open MoleculeData.GeneralCutComponents
open ActualCutStarVectorSplit ActualBothChildClassFamily ActualBothChildFamilySource
open ActualNewChildFamilyCut

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom) (side : Bool)
  (childSelection : Finset (MoleculeData.incidence
    (generalCutOutputData data wf selection side)).Atom) (d : ℕ)

local notation "Child" => generalCutOutputData data wf selection side
local notation "ChildWF" => generalCutOutputData_wellFormed data wf selection side
local notation "Class" => ChildClassFamily data wf selection side childSelection
local notation "Roots" => Class → PhasePoint d
local notation "Original" => ChildFamilyPhases data wf selection side childSelection d
local notation "F" => FreeFamilyPhases data wf selection side childSelection d
local notation "X" => FixedFamilyPhases data wf selection side childSelection d

/-- Every actual original class root is recovered at its proved original anchor. -/
theorem measurableEmbedding_originalsFromRoots :
    MeasurableEmbedding (originalsFromRoots data wf selection side childSelection d) := by
  classical
  letI : Fintype Class := Fintype.ofFinite Class
  apply (continuous_pi fun c => continuous_pi fun _ => continuous_apply c).measurableEmbedding
  intro first second same
  funext c
  exact congrFun (congrFun same c)
    (affectedAnchorBond (ChildWF).linePathWellFormed (ChildWF).parentAcyclic childSelection c.val)

/-- The actual selected anchor recovers each root, with no nonempty-family premise. -/
theorem measurableEmbedding_freeFromRoots :
    MeasurableEmbedding (freeFromRoots data wf selection side childSelection d) := by
  classical
  letI : Fintype Class := Fintype.ofFinite Class
  apply (continuous_pi fun c => continuous_pi fun _ => continuous_apply c).measurableEmbedding
  intro first second same
  funext c
  exact congrFun (congrFun same c) (freeAnchorBond Child ChildWF childSelection c.val)

/-- Existing original chain normalization supplies the exact native source law. -/
theorem measurePreserving_originalsFromRoots :
    MeasurePreserving (originalsFromRoots data wf selection side childSelection d)
      (volume : Measure Roots) (childFamilyMeasure data wf selection side childSelection d) :=
  ⟨measurable_originalsFromRoots data wf selection side childSelection d,
    (source_eq_root_map data wf selection side childSelection d).symm⟩

/-- Existing genuine selected-chain normalization supplies the exact free law. -/
theorem measurePreserving_freeFromRoots :
    MeasurePreserving (freeFromRoots data wf selection side childSelection d)
      (volume : Measure Roots) (freeFamilyMeasure data wf selection side childSelection d) :=
  ⟨measurable_freeFromRoots data wf selection side childSelection d,
    (free_eq_root_map data wf selection side childSelection d).symm⟩

theorem integrable_originalsFromRoots_iff {Q : Original → ℝ} :
    Integrable (Q ∘ originalsFromRoots data wf selection side childSelection d)
      (volume : Measure Roots) ↔
      Integrable Q (childFamilyMeasure data wf selection side childSelection d) :=
  (measurePreserving_originalsFromRoots data wf selection side childSelection d).integrable_comp_emb
    (measurableEmbedding_originalsFromRoots data wf selection side childSelection d)

theorem integrable_freeFromRoots_iff {Q : F → ℝ} :
    Integrable (Q ∘ freeFromRoots data wf selection side childSelection d)
      (volume : Measure Roots) ↔
      Integrable Q (freeFamilyMeasure data wf selection side childSelection d) :=
  (measurePreserving_freeFromRoots data wf selection side childSelection d).integrable_comp_emb
    (measurableEmbedding_freeFromRoots data wf selection side childSelection d)

/-- Arbitrary real tests transport with the genuine Bochner-integral convention. -/
theorem integral_originalsFromRoots (Q : Original → ℝ) :
    (∫ roots : Roots, Q (originalsFromRoots data wf selection side childSelection d roots)) =
      ∫ original, Q original ∂childFamilyMeasure data wf selection side childSelection d :=
  (measurePreserving_originalsFromRoots data wf selection side childSelection d).integral_comp
    (measurableEmbedding_originalsFromRoots data wf selection side childSelection d) Q

theorem integral_freeFromRoots (Q : F → ℝ) :
    (∫ roots : Roots, Q (freeFromRoots data wf selection side childSelection d roots)) =
      ∫ free, Q free ∂freeFamilyMeasure data wf selection side childSelection d :=
  (measurePreserving_freeFromRoots data wf selection side childSelection d).integral_comp
    (measurableEmbedding_freeFromRoots data wf selection side childSelection d) Q

/-- No slice integrability hypothesis is needed for the actual copy Dirac law. -/
theorem integral_fixedFamilyFiber (free : F) (Q : X → ℝ) :
    (∫ fixed, Q fixed ∂fixedFamilyFiber data wf selection side childSelection d free) =
      Q (copiesFromFree data wf selection side childSelection d free) := by
  rw [fixedFamilyFiber_eq_dirac, integral_dirac]

/-- Reassembly of selected roots and their actual copies is the original root reader. -/
theorem familyJoin_freeFromRoots (roots : Roots) :
    familyJoin data wf selection side childSelection d
      (freeFromRoots data wf selection side childSelection d roots,
        copiesFromFree data wf selection side childSelection d
          (freeFromRoots data wf selection side childSelection d roots)) =
      originalsFromRoots data wf selection side childSelection d roots :=
  familyJoin_split data wf selection side childSelection d
    (originalsFromRoots data wf selection side childSelection d roots)

/-- Genuine source L1 is exactly selected-chain L1 of the actual copy evaluation. -/
theorem integrable_childFamily_iff_selected {Q : Original → ℝ} :
    Integrable Q (childFamilyMeasure data wf selection side childSelection d) ↔
      Integrable (fun free => Q (familyJoin data wf selection side childSelection d
        (free, copiesFromFree data wf selection side childSelection d free)))
        (freeFamilyMeasure data wf selection side childSelection d) := by
  rw [← integrable_originalsFromRoots_iff, ← integrable_freeFromRoots_iff]
  have same :
      (fun free => Q (familyJoin data wf selection side childSelection d
        (free, copiesFromFree data wf selection side childSelection d free))) ∘
          freeFromRoots data wf selection side childSelection d =
      Q ∘ originalsFromRoots data wf selection side childSelection d := by
    funext roots
    simp only [Function.comp_apply, familyJoin_freeFromRoots]
  rw [same]

/-- SAME arbitrary real observable on the original actual subfamily. The
order is genuine selected chains first, translated copies second. This
does not assert a global joint L1 theorem or interchange unrelated slices. -/
theorem integral_childFamilyMeasure_actualJoin (Q : Original → ℝ) :
    (∫ original, Q original ∂childFamilyMeasure data wf selection side childSelection d) =
      ∫ free, ∫ fixed, Q (familyJoin data wf selection side childSelection d (free, fixed))
        ∂fixedFamilyFiber data wf selection side childSelection d free
        ∂freeFamilyMeasure data wf selection side childSelection d := by
  calc
    _ = ∫ roots : Roots, Q (originalsFromRoots data wf selection side childSelection d roots) :=
      (integral_originalsFromRoots data wf selection side childSelection d Q).symm
    _ = ∫ roots : Roots, Q (familyJoin data wf selection side childSelection d
        (freeFromRoots data wf selection side childSelection d roots,
          copiesFromFree data wf selection side childSelection d
            (freeFromRoots data wf selection side childSelection d roots))) := by
      apply integral_congr_ae
      filter_upwards [] with roots
      rw [familyJoin_freeFromRoots]
    _ = ∫ free, Q (familyJoin data wf selection side childSelection d
        (free, copiesFromFree data wf selection side childSelection d free))
        ∂freeFamilyMeasure data wf selection side childSelection d :=
      integral_freeFromRoots data wf selection side childSelection d
        (fun free => Q (familyJoin data wf selection side childSelection d
          (free, copiesFromFree data wf selection side childSelection d free)))
    _ = _ := by simp_rw [integral_fixedFamilyFiber]

end

end Boltzmann.Molecule.ActualNewChildFamilySigned
