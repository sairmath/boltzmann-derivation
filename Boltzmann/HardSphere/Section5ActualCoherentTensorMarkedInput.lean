module

public import Boltzmann.HardSphere.Section5ActualCoherentTensorInput
public import Boltzmann.HardSphere.Section5CanonicalProductCoordinates
public import Boltzmann.HardSphere.Definition514LiteralOverlapOrderSplit

/-!
# The original tensor input in the actual marked molecule coordinates

At its native particle count the actual molecule uses every original
particle label. Its literal line-label bijection reindexes the unchanged
finite tensor sum into the original marked inputs of equation (5.42).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped BigOperators
noncomputable section

variable {d N ell : ℕ} {parameters : Definition57Parameters} {Q : Finset ℕ}
  (M : Definition57ExactFAtRoot parameters ell Q)
  (bounds : ∀ line, M.1.labels line ∈ Finset.Icc 1 N)
  (labelsFull : M.1.labels.labelSet = Finset.Icc 1 N)

private def lineLabels : M.1.data.incidence.Line ≃ Definition46ParticleLabel N :=
  Equiv.ofBijective (fun line => ⟨M.1.labels line, bounds line⟩) (by
    constructor
    · intro first second same
      exact M.1.labels.injective (congrArg Subtype.val same)
    · intro label
      obtain ⟨line, same⟩ := (M.1.labels.mem_labelSet label.val).mp (labelsFull.symm ▸ label.property)
      exact ⟨line, Subtype.ext same⟩)

private abbrev Marks := {H : Finset ℕ // H ∈ M.1.labels.labelSet.powerset}

private def marked (H : Marks M) : Definition514MarkedExactFAtRoot parameters ell Q where
  molecule := M
  previousLabels := H.val
  previousLabels_subset := Finset.mem_powerset.mp H.property

private theorem marked_input_read (H : Marks M) (fA : PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (initial : Definition51FullConfiguration d N) :
    definition514MarkedEquation542Input d (marked M H) fA (cumulant.coherent.value H.val)
        (canonicalPhysicalInput (definition514ExactFAtRootOneLayerMolecule M) bounds initial) =
      (∏ label : Definition46ParticleLabel N,
        if label.val ∈ H.val then 1 else fA (initial label)) *
      cumulant.coherent.value H.val
        (fun label => initial ⟨label.val, labelsFull ▸ (Finset.mem_powerset.mp H.property label.property)⟩) := by
  unfold definition514MarkedEquation542Input
  apply congrArg₂ (· * ·)
  · apply Fintype.prod_equiv (lineLabels M bounds labelsFull)
    intro line
    change (if M.1.labels line ∈ H.val then 1 else
        fA (canonicalPhysicalInput (definition514ExactFAtRootOneLayerMolecule M) bounds initial line.val)) =
      if M.1.labels line ∈ H.val then 1 else fA (initial ⟨M.1.labels line, bounds line⟩)
    have read : canonicalPhysicalInput (definition514ExactFAtRootOneLayerMolecule M) bounds initial
        line.val = initial ⟨M.1.labels line, bounds line⟩ :=
      canonicalPhysicalInput_line (definition514ExactFAtRootOneLayerMolecule M) bounds initial line
    by_cases belongs : M.1.labels line ∈ H.val
    · simp only [ite_eq_left belongs]
    · simpa only [ite_eq_right belongs] using congrArg fA read
  · apply congrArg (cumulant.coherent.value H.val)
    funext label
    change canonicalPhysicalInput (definition514ExactFAtRootOneLayerMolecule M) bounds initial
        (definition514MarkedLineOfPreviousLabel (marked M H) label).val = _
    have read := canonicalPhysicalInput_line (definition514ExactFAtRootOneLayerMolecule M) bounds initial
      (definition514MarkedLineOfPreviousLabel (marked M H) label)
    exact read.trans (congrArg initial (Subtype.ext
      (definition514MarkedLineOfPreviousLabel_label (marked M H) label)))

include labelsFull in
/-- At the actual native particle count, the full original H-sum is exactly
its sum of original marked inputs, in the literal physical input chart. -/
theorem actualCoherentTensorDensity_eq_markedInputSum
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (initial : Definition51FullConfiguration d N) :
    actualCoherentTensorDensity N fA cumulant initial =
      ∑' H : {H : Finset ℕ // H ∈ M.1.labels.labelSet.powerset},
        definition514MarkedEquation542Input d
          ⟨M, H.val, Finset.mem_powerset.mp H.property⟩ fA (cumulant.coherent.value H.val)
          (canonicalPhysicalInput (definition514ExactFAtRootOneLayerMolecule M) bounds initial) := by
  let subsets : Marks M ≃ {H : Finset ℕ // H ⊆ Finset.Icc 1 N} :=
    Equiv.subtypeEquivRight (fun H => by rw [Finset.mem_powerset, labelsFull])
  unfold actualCoherentTensorDensity
  rw [← subsets.tsum_eq]
  apply tsum_congr
  intro H
  exact (marked_input_read M bounds labelsFull H fA cumulant initial).symm

include labelsFull in
/-- The same readback on the exact product chart is pointwise. It does not
restrict an almost-everywhere identity to a prescribed complementary slice. -/
theorem actualCoherentTensorDensity_productChart_eq_markedInputSum
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (native : Configuration d M.1.data.incidence.lineCount)
    (complement : Definition51ComplementConfiguration d
      (definition510Equation517LabeledMoleculeParticleSubset N M.1)) :
    actualCoherentTensorDensity N fA cumulant
        ((canonicalProductCoordinates (definition514ExactFAtRootOneLayerMolecule M) bounds d).symm
          (native, complement)) =
      ∑' H : {H : Finset ℕ // H ∈ M.1.labels.labelSet.powerset},
        definition514MarkedEquation542Input d
          ⟨M, H.val, Finset.mem_powerset.mp H.property⟩ fA (cumulant.coherent.value H.val) native := by
  rw [actualCoherentTensorDensity_eq_markedInputSum M bounds labelsFull]
  have first := congrArg Prod.fst
    ((canonicalProductCoordinates (definition514ExactFAtRootOneLayerMolecule M) bounds d).apply_symm_apply
      (native, complement))
  rw [canonicalProductCoordinates_fst] at first
  rw [first]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
