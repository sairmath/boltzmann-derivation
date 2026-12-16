module

public import Boltzmann.HardSphere.Section5RegularSplitRelabel

/-!
# Identify the relabelled retained operator with its actual target split

The intrinsic external-label component criterion shows that root-fixing
relabeling preserves the entire retained component union. Its canonical
restriction has the same data and exactly relabelled physical labels.
Existing complete-deletion independence identifies the actual target paper
weight and geometric operator, with the full recomputed AL-prime unchanged.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  {sigma : Equiv.Perm ℕ} (admissible : Definition537AmbientNormalizationPermutation N s sigma)
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (preserving : Definition510RootedComponentLabelOrderPreserving
    (sigma := sigma) (retainedBaseOriginal split) s_le_N split.source.2.1.1)

include admissible in
private theorem rootLabel_mem_iff (label : ℕ) : sigma label ∈ Finset.Icc 1 s ↔ label ∈ Finset.Icc 1 s := by
  constructor
  · intro member
    exact sigma.injective (admissible.fixes_root (sigma label) member) ▸ member
  · intro member
    rw [admissible.fixes_root label member]
    exact member

/-- The actual target retains exactly the same complete original components. -/
theorem regularRelabeledSplit_retainedComponents :
    (regularRelabeledSplit admissible split small preserving).trace.targetRetainedComponents s_le_N =
      split.trace.targetRetainedComponents s_le_N := by
  ext component
  refine ((regularRelabeledSplit admissible split small preserving).trace.mem_targetRetainedComponents_iff_exists_line_label_mem_Icc
    s_le_N component).trans (Iff.trans ?_
      (split.trace.mem_targetRetainedComponents_iff_exists_line_label_mem_Icc s_le_N component).symm)
  change (∃ line : split.source.2.2.1.data.incidence.Line,
    definition57ExactComponentOfLine split.source.2.2.1 line = component ∧
      sigma (split.source.2.2.1.labels line) ∈ Finset.Icc 1 s) ↔ _
  simp only [rootLabel_mem_iff admissible]

/-- The actual target's own retained molecule is the original retained
molecule with precisely the physical label action, including empty lines. -/
theorem regularRelabeledSplit_retainedPhysicalIso :
    Nonempty (PhysicalLabeledMoleculeIso
      (canonicalRelabeledOneLayer (retainedCanonicalOneLayer split) sigma).molecule
      (retainedCanonicalOneLayer (regularRelabeledSplit admissible split small preserving)).molecule) := by
  change Nonempty (PhysicalLabeledMoleculeIso
    ((restrictedActualOneLayer (sourceOriginalOneLayer split)
      (split.trace.targetRetainedComponents s_le_N)).molecule.postcomposeLabels sigma)
    (restrictedActualOneLayer (sourceOriginalOneLayer (regularRelabeledSplit admissible split small preserving))
      ((regularRelabeledSplit admissible split small preserving).trace.targetRetainedComponents s_le_N)).molecule)
  rw [regularRelabeledSplit_retainedComponents]
  exact ⟨⟨MoleculeDataIso.refl _, fun _ => rfl⟩⟩

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- The complete explicitly relabelled weight is the actual target split's
own complete Penrose weight, independently of its canonical deletion choice. -/
theorem ae_relabeledRetainedPenroseWeight_eq_target :
    relabeledRetainedPenroseWeight hd positive tau split small sigma admissible preserving =ᵐ[volume]
      retainedActualPenroseWeight hd positive tau (regularRelabeledSplit admissible split small preserving)
        (regularRelabeledSplit_small admissible split small preserving) := by
  let target := regularRelabeledSplit admissible split small preserving
  obtain ⟨iso⟩ := regularRelabeledSplit_retainedPhysicalIso admissible split small preserving
  have papers := ae_canonicalPhysical_paperWeight_eq hd positive parameters.Lambda parameters.Gamma tau.1
    (first := canonicalRelabeledOneLayer (retainedCanonicalOneLayer split) sigma)
    (second := retainedCanonicalOneLayer target)
    (retainedCanonicalDeletion split) (retainedCanonicalDeletion target)
    (canonicalRelabeled_labelBounds (retainedCanonicalOneLayer split) sigma admissible (retainedCanonical_labelBounds split))
    (retainedCanonical_labelBounds target) iso
    (canonicalRelabeledIndex (retainedCanonicalOneLayer split) sigma (retainedCanonicalIndex split))
    (retainedCanonicalIndex target)
  filter_upwards [papers] with initial paper
  rw [retainedActualPenroseWeight_eq_canonical]
  unfold relabeledRetainedPenroseWeight retainedCanonicalSignedWeight
  dsimp only [canonicalRelabeledBoundary, retainedCanonicalBoundary]
  rw [overlapAtomSign_eq_of_moleculeDataIso iso.dataIso, paper]
  rfl

/-- The original regular retained operator transforms into a genuine
actual target retained operator on ONE output conull set before ALL densities. -/
theorem ae_retainedActualPenroseOperator_regularRelabeledSplit :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        retainedActualPenroseOperator hd positive tau split small density
            (fun label => output (admissible.toParticleLabelPerm label)) =
          retainedActualPenroseOperator hd positive tau (regularRelabeledSplit admissible split small preserving)
            (regularRelabeledSplit_small admissible split small preserving)
            (fun initial => density (fun label => initial (admissible.toParticleLabelPerm label))) output := by
  let target := regularRelabeledSplit admissible split small preserving
  obtain ⟨iso⟩ := regularRelabeledSplit_retainedPhysicalIso admissible split small preserving
  have physical := ae_canonicalWeightedOperator_physical
    (first := canonicalRelabeledOneLayer (retainedCanonicalOneLayer split) sigma)
    (second := retainedCanonicalOneLayer target)
    (retainedCanonicalDeletion split) (retainedCanonicalDeletion target)
    (canonicalRelabeled_labelBounds (retainedCanonicalOneLayer split) sigma admissible (retainedCanonical_labelBounds split))
    (retainedCanonical_labelBounds target) iso hd positive tau _ _
    (ae_relabeledRetainedPenroseWeight_eq_target admissible split small preserving hd positive tau)
  filter_upwards [ae_retainedActualPenroseOperator_relabel hd positive tau split small sigma admissible preserving, physical]
    with output relabel compare
  intro density
  exact (relabel density).trans (compare _)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
