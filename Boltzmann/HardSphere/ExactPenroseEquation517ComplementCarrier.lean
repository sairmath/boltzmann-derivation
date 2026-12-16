module

public import Boltzmann.HardSphere.ExactPenroseEquation517RetainedFibers

/-!
# Physical complement carriers for equation (5.17)

The discarded-complement fibers used toward equation (5.17) store labeled
molecules, whereas the formal carrier used for Definition 5.3 requires a
literal subset of the ambient one-based particle carrier `[N]` and an exact
equivalence from molecule lines to that subset.  This file constructs those
data canonically from the physical labels themselves.

For every discarded-complement fiber, the defining label-set equality
automatically puts all discarded labels in `[N]`.  Consequently a positive
layer index is the only additional input needed to package the discarded
molecule as a `Definition53OneLayerCMolecule`.  Its particle subset is then
proved to be the literal complement, inside `[N]`, of the retained
molecule's canonically constructed subset.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Canonical physical carrier of a labeled molecule -/

/-- The literal ambient particle subset selected by the natural-number
labels of `M`.  Membership in `[N]` is carried by the subtype itself; the
filter retains exactly those ambient labels occurring on a line of `M`. -/
def definition510Equation517LabeledMoleculeParticleSubset
    (N : ℕ) (M : LabeledMolecule) : Definition51ParticleSubset N :=
  Finset.univ.filter fun label ↦ label.1 ∈ M.labels.labelSet

@[simp]
theorem mem_definition510Equation517LabeledMoleculeParticleSubset_iff
    {N : ℕ} (M : LabeledMolecule) (label : Definition46ParticleLabel N) :
    label ∈ definition510Equation517LabeledMoleculeParticleSubset N M ↔
      label.1 ∈ M.labels.labelSet := by
  simp [definition510Equation517LabeledMoleculeParticleSubset]

/-- A line of a molecule whose labels lie in `[N]`, regarded as a member of
the molecule's canonical literal particle subset. -/
def definition510Equation517LineToSubsetLabel
    {N : ℕ} (M : LabeledMolecule)
    (labels_subset : M.labels.labelSet ⊆ Finset.Icc 1 N)
    (line : M.data.incidence.Line) :
    Definition51SubsetLabel
      (definition510Equation517LabeledMoleculeParticleSubset N M) :=
  ⟨⟨M.labels line, labels_subset (by
      exact (M.labels.mem_labelSet (M.labels line)).mpr ⟨line, rfl⟩)⟩,
    by
      rw [mem_definition510Equation517LabeledMoleculeParticleSubset_iff]
      exact (M.labels.mem_labelSet (M.labels line)).mpr ⟨line, rfl⟩⟩

@[simp]
theorem definition510Equation517LineToSubsetLabel_value
    {N : ℕ} (M : LabeledMolecule)
    (labels_subset : M.labels.labelSet ⊆ Finset.Icc 1 N)
    (line : M.data.incidence.Line) :
    (definition510Equation517LineToSubsetLabel
      M labels_subset line).1.1 = M.labels line :=
  rfl

/-- The molecule's injective line labeling is exactly an equivalence with
its canonical literal particle subset when every physical label lies in
`[N]`.  No arbitrary finite-carrier bijection is chosen. -/
def definition510Equation517LabeledMoleculeLineLabelEquiv
    {N : ℕ} (M : LabeledMolecule)
    (labels_subset : M.labels.labelSet ⊆ Finset.Icc 1 N) :
    M.data.incidence.Line ≃
      Definition51SubsetLabel
        (definition510Equation517LabeledMoleculeParticleSubset N M) :=
  Equiv.ofBijective
    (definition510Equation517LineToSubsetLabel M labels_subset)
    ⟨by
      intro first second heq
      apply M.labels.injective
      exact congrArg (fun label ↦ label.1.1) heq,
    by
      intro label
      have hlabel : label.1.1 ∈ M.labels.labelSet :=
        (mem_definition510Equation517LabeledMoleculeParticleSubset_iff
          M label.1).mp label.2
      obtain ⟨line, hline⟩ :=
        (M.labels.mem_labelSet label.1.1).mp hlabel
      refine ⟨line, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact hline⟩

@[simp]
theorem definition510Equation517LabeledMoleculeLineLabelEquiv_value
    {N : ℕ} (M : LabeledMolecule)
    (labels_subset : M.labels.labelSet ⊆ Finset.Icc 1 N)
    (line : M.data.incidence.Line) :
    (definition510Equation517LabeledMoleculeLineLabelEquiv
      M labels_subset line).1.1 = M.labels line :=
  rfl

/-! ## The discarded complement as a Definition-5.3 molecule -/

/-- Every discarded molecule in an equation-(5.17) complement fiber has
all physical labels in the ambient interval `[N]`. -/
theorem Definition510Equation517DiscardedComplementFiber.discardedLabels_subset
    {N ell : ℕ} {parameters : Definition57Parameters}
    {retained : LabeledMolecule}
    (fiber : Definition510Equation517DiscardedComplementFiber
      N ell parameters retained) :
    fiber.discarded.labels.labelSet ⊆ Finset.Icc 1 N := by
  rw [fiber.discardedLabels_eq]
  exact Finset.sdiff_subset

/-- The discarded complement, canonically packaged on the exact physical
carrier required by Definition 5.3.  The layer equalities and C-molecule
property come directly from the fiber; only positivity of `ell` is supplied
separately. -/
def Definition510Equation517DiscardedComplementFiber.toOneLayerCMolecule
    {N ell : ℕ} {parameters : Definition57Parameters}
    {retained : LabeledMolecule}
    (fiber : Definition510Equation517DiscardedComplementFiber
      N ell parameters retained)
    (ell_positive : 1 ≤ ell) : Definition53OneLayerCMolecule N ell where
  data := fiber.discarded.data
  wellFormed := fiber.discarded.wellFormed
  isCMolecule := fiber.discarded_isCMolecule
  layer_positive := ell_positive
  lowestLayer_eq := fiber.discarded_singleLayer.1
  highestLayer_eq := fiber.discarded_singleLayer.2
  particleSet :=
    definition510Equation517LabeledMoleculeParticleSubset
      N fiber.discarded
  lineLabelEquiv :=
    definition510Equation517LabeledMoleculeLineLabelEquiv
      fiber.discarded fiber.discardedLabels_subset

@[simp]
theorem Definition510Equation517DiscardedComplementFiber.toOneLayerCMolecule_data
    {N ell : ℕ} {parameters : Definition57Parameters}
    {retained : LabeledMolecule}
    (fiber : Definition510Equation517DiscardedComplementFiber
      N ell parameters retained)
    (ell_positive : 1 ≤ ell) :
    (fiber.toOneLayerCMolecule ell_positive).data = fiber.discarded.data :=
  rfl

@[simp]
theorem Definition510Equation517DiscardedComplementFiber.toOneLayerCMolecule_particleSet
    {N ell : ℕ} {parameters : Definition57Parameters}
    {retained : LabeledMolecule}
    (fiber : Definition510Equation517DiscardedComplementFiber
      N ell parameters retained)
    (ell_positive : 1 ≤ ell) :
    (fiber.toOneLayerCMolecule ell_positive).particleSet =
      definition510Equation517LabeledMoleculeParticleSubset
        N fiber.discarded :=
  rfl

/-- Exact physical complement identity: the Definition-5.3 particle set of
the discarded molecule is the complement inside `[N]` of the particle set
canonically extracted from the retained molecule's labels. -/
theorem Definition510Equation517DiscardedComplementFiber.toOneLayerCMolecule_particleSet_eq_compl
    {N ell : ℕ} {parameters : Definition57Parameters}
    {retained : LabeledMolecule}
    (fiber : Definition510Equation517DiscardedComplementFiber
      N ell parameters retained)
    (ell_positive : 1 ≤ ell) :
    (fiber.toOneLayerCMolecule ell_positive).particleSet =
      Finset.univ \
        definition510Equation517LabeledMoleculeParticleSubset N retained := by
  ext label
  rw [fiber.toOneLayerCMolecule_particleSet]
  simp only [mem_definition510Equation517LabeledMoleculeParticleSubset_iff,
    Finset.mem_sdiff, Finset.mem_univ, true_and]
  rw [fiber.discardedLabels_eq]
  simp only [Finset.mem_sdiff]
  exact and_iff_right label.2

/-- The canonical Definition-5.3 particle label on every discarded line is
literally the original physical label stored by the discarded molecule. -/
@[simp]
theorem Definition510Equation517DiscardedComplementFiber.toOneLayerCMolecule_particleLabel_value
    {N ell : ℕ} {parameters : Definition57Parameters}
    {retained : LabeledMolecule}
    (fiber : Definition510Equation517DiscardedComplementFiber
      N ell parameters retained)
    (ell_positive : 1 ≤ ell)
    (line : fiber.discarded.data.incidence.Line) :
    ((fiber.toOneLayerCMolecule ell_positive).particleLabel line).1 =
      fiber.discarded.labels line :=
  rfl

end

end Boltzmann.HardSphere
