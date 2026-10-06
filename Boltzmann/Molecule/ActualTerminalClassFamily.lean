module

public import Boltzmann.Molecule.ActualTerminalAtomPartition
public import Boltzmann.Molecule.ActualTerminalOwnedChain

/-!
# Actual terminal-split original chains: one native root per original class

For the Proposition 8.18 composition, construct the finite family of genuine
original chains on the actual terminal-split class carrier. The geometric
positive-bond input is discharged internally. Independently construct the
owner selected-chain / later-copy family and prove its exact SAME-Q image
law. No new source equality, probability or diagonal-support premise occurs.

This is the finite class factor used by the whole original STAR source,
not yet the terminal native-law identification or the operation inequality.
Empty class families, atom-empty terminal indices and d=0 are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalClassFamily

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalOwnedChain
open RawIncidence.OvSegment AffectedSegmentPorts SelectedBondConditionalMeasure
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)

abbrev ClassPhases (d : ℕ) :=
  ∀ c : OriginalSplitClass tree,
    OriginalBond (canonicalOriginalSegment wf.linePathWellFormed c.val) → PhasePoint d

/-- A genuine original ordered chain; positivity is proved from actual atoms. -/
def classMeasure (d : ℕ) (c : OriginalSplitClass tree) :
    Measure (OriginalBond (canonicalOriginalSegment wf.linePathWellFormed c.val) →
      PhasePoint d) :=
  originalChainMeasure (wf := wf) c.val (splitClass_bondCount_positive tree c) d

instance classMeasure_sigmaFinite (d : ℕ) (c : OriginalSplitClass tree) :
    SigmaFinite (classMeasure tree d c) := by
  unfold classMeasure
  rw [originalChainMeasure_eq_root_map]
  exact (measurableEmbedding_constantOriginal (wf := wf) c.val
    (splitClass_bondCount_positive tree c) d).sigmaFinite_map

/-- Independent finite original-chain product, before any target comparison. -/
def familyMeasure (d : ℕ) : Measure (ClassPhases tree d) :=
  Measure.pi (classMeasure tree d)

def rootPhases (d : ℕ) (roots : OriginalSplitClass tree → PhasePoint d) :
    ClassPhases tree d := fun c _ => roots c

theorem measurable_rootPhases (d : ℕ) : Measurable (rootPhases tree d) :=
  measurable_pi_iff.mpr fun c =>
    measurable_pi_iff.mpr fun _ => measurable_pi_apply c

/-- A native root occurs exactly once, even if its class is cut many times. -/
theorem familyMeasure_eq_root_map (d : ℕ) :
    familyMeasure tree d =
      (volume : Measure (OriginalSplitClass tree → PhasePoint d)).map (rootPhases tree d) := by
  classical
  letI : ∀ c : OriginalSplitClass tree,
      SigmaFinite ((volume : Measure (PhasePoint d)).map
        (fun root : PhasePoint d =>
          fun _ : OriginalBond (canonicalOriginalSegment wf.linePathWellFormed c.val) => root)) :=
    fun c => (measurableEmbedding_constantOriginal (wf := wf) c.val
      (splitClass_bondCount_positive tree c) d).sigmaFinite_map
  calc
    _ = Measure.pi (fun c : OriginalSplitClass tree =>
        (volume : Measure (PhasePoint d)).map
          (fun root : PhasePoint d =>
            fun _ : OriginalBond (canonicalOriginalSegment wf.linePathWellFormed c.val) => root)) := by
      unfold familyMeasure
      congr 1
      funext c
      exact originalChainMeasure_eq_root_map (wf := wf) c.val
        (splitClass_bondCount_positive tree c) d
    _ = _ := (Measure.pi_map_pi
      (μ := fun _ : OriginalSplitClass tree => (volume : Measure (PhasePoint d)))
      (f := fun (c : OriginalSplitClass tree) (root : PhasePoint d)
        (_bond : OriginalBond (canonicalOriginalSegment wf.linePathWellFormed c.val)) => root)
      (fun _ => (measurable_pi_iff.mpr fun _ => measurable_id).aemeasurable)).symm

theorem lintegral_familyMeasure (d : ℕ)
    (Q : ClassPhases tree d → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ phases, Q phases ∂familyMeasure tree d) =
      ∫⁻ roots : OriginalSplitClass tree → PhasePoint d, Q (rootPhases tree d roots) := by
  rw [familyMeasure_eq_root_map]
  exact lintegral_map hQ (measurable_rootPhases tree d)

abbrev OwnerPhases (d : ℕ) (c : OriginalSplitClass tree) :=
  (OwnerBond tree c.val (splitClass_bondCount_positive tree c) → PhasePoint d) ×
    (OtherBond tree c.val (splitClass_bondCount_positive tree c) → PhasePoint d)

/-- Independent selected-chain followed by SAME-anchor copies in each class. -/
def ownerClassMeasure (d : ℕ) (c : OriginalSplitClass tree) :
    Measure (OwnerPhases tree d c) :=
  selectedComplementJointMeasure
    (canonicalOriginalSegment wf.linePathWellFormed c.val)
    (ownerBonds tree c.val (splitClass_bondCount_positive tree c)) d
    (ownerBonds_nonempty tree c.val (splitClass_bondCount_positive tree c))
    (ownerAnchor tree c.val (splitClass_bondCount_positive tree c))

instance ownerClassMeasure_sigmaFinite (d : ℕ) (c : OriginalSplitClass tree) :
    SigmaFinite (ownerClassMeasure tree d c) := by
  change SigmaFinite (selectedComplementJointMeasure
    (canonicalOriginalSegment wf.linePathWellFormed c.val)
    (ownerBonds tree c.val (splitClass_bondCount_positive tree c)) d
    (ownerBonds_nonempty tree c.val (splitClass_bondCount_positive tree c))
    (ownerAnchor tree c.val (splitClass_bondCount_positive tree c)))
  rw [← map_originalChain_ownerSplit]
  haveI : SigmaFinite (originalChainMeasure (wf := wf) c.val
      (splitClass_bondCount_positive tree c) d) := classMeasure_sigmaFinite tree d c
  exact (ownerSplit tree c.val (splitClass_bondCount_positive tree c) d).measurableEmbedding.sigmaFinite_map

def ownerFamilyMeasure (d : ℕ) : Measure (∀ c : OriginalSplitClass tree, OwnerPhases tree d c) :=
  Measure.pi (ownerClassMeasure tree d)

def familySplit (d : ℕ) :
    ClassPhases tree d ≃ᵐ (∀ c : OriginalSplitClass tree, OwnerPhases tree d c) :=
  MeasurableEquiv.piCongrRight fun c =>
    ownerSplit tree c.val (splitClass_bondCount_positive tree c) d

/-- Exact finite-family transport of independently constructed measures. -/
theorem measurePreserving_familySplit (d : ℕ) :
    MeasurePreserving (familySplit tree d) (familyMeasure tree d) (ownerFamilyMeasure tree d) := by
  exact measurePreserving_pi (classMeasure tree d) (ownerClassMeasure tree d)
    (fun c => ⟨(ownerSplit tree c.val (splitClass_bondCount_positive tree c) d).measurable,
      map_originalChain_ownerSplit tree c.val (splitClass_bondCount_positive tree c) d⟩)

/-- The full correlated observable is retained, not replaced by factorized Q. -/
theorem lintegral_family_ownerJoin (d : ℕ)
    (Q : ClassPhases tree d → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ phases, Q phases ∂familyMeasure tree d) =
      ∫⁻ assigned, Q ((familySplit tree d).symm assigned) ∂ownerFamilyMeasure tree d := by
  rw [← (measurePreserving_familySplit tree d).map_eq]
  have transported := lintegral_map (μ := familyMeasure tree d)
    (hQ.comp (familySplit tree d).symm.measurable) (familySplit tree d).measurable
  simpa only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] using transported.symm

end

end Boltzmann.Molecule.ActualTerminalClassFamily
