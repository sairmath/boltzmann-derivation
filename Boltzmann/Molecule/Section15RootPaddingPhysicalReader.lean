module

public import Boltzmann.Molecule.Section15RootPaddingRegularState

/-!
# Original physical labels and initial phases of root spectators

Source: arXiv:2408.07818v3, (5.96), Definitions 3.8 and 3.22.
The original one-based labels, not a cardinality-based relabeling,
embed every padded line into the SAME ambient particle sector. The new
empty lines read those particles' original initial phases. This does not
assert that these spectators satisfy the unrestricted E collision law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

variable (M : LabeledMolecule) (ell : ℕ) (H : Finset ℕ)
  (noLinks : M.data.incidence.linkCount = 0) {N : ℕ}
  (originalLabels : M.labels.labelSet ⊆ paperParticleLabelSet N)
  (rootLabels : H ⊆ paperParticleLabelSet N)

local notation "spectators" => section15RootSpectators ell (H \ M.labels.labelSet)
local notation "padded" => section15RootPadding M ell H noLinks

include originalLabels rootLabels in
private theorem padded_label_bounds (line : (padded).data.incidence.Line) :
    1 ≤ (padded).labels line ∧ (padded).labels line ≤ N := by
  have member := ((padded).labels.mem_labelSet _).mpr ⟨line, rfl⟩
  rw [section15RootPadding_labelSet] at member
  exact Finset.mem_Icc.mp ((Finset.union_subset rootLabels originalLabels) member)

/-- The SAME original physical particle, decoded from its retained
one-based label. This embedding adds no padding of the ambient sector. -/
def section15RootPaddingPhysicalParticle : (padded).data.incidence.Line ↪ Fin N where
  toFun line := ⟨(padded).labels line - 1, by
    have bounds := padded_label_bounds M ell H noLinks originalLabels rootLabels line
    omega⟩
  inj' := by
    intro first second equal
    apply (padded).labels.injective
    have firstBounds := padded_label_bounds M ell H noLinks originalLabels rootLabels first
    have secondBounds := padded_label_bounds M ell H noLinks originalLabels rootLabels second
    have equal := congrArg Fin.val equal
    dsimp only at equal
    omega

theorem section15RootPaddingPhysicalParticle_label (line : (padded).data.incidence.Line) :
    (section15RootPaddingPhysicalParticle M ell H noLinks originalLabels rootLabels line).val + 1 =
      (padded).labels line := by
  have bounds := padded_label_bounds M ell H noLinks originalLabels rootLabels line
  change (padded).labels line - 1 + 1 = _
  omega

/-- Each missing root's virtual free phase is its original initial
phase, read through the actual right line inclusion. -/
def section15RootPaddingSpectatorPhases {d : ℕ}
    (initial : Configuration d N) : (spectators).data.incidence.Line → PhasePoint d :=
  fun line => initial (section15RootPaddingPhysicalParticle M ell H noLinks
    originalLabels rootLabels (RawIncidence.inrLine M.data.incidence (spectators).data.incidence line))

/-- The original component's physical label is unchanged by padding. -/
theorem section15RootPaddingPhysicalParticle_original (line : M.data.incidence.Line) :
    (section15RootPaddingPhysicalParticle M ell H noLinks originalLabels rootLabels
      (section15RootPaddingLine M ell H noLinks line)).val + 1 = M.labels line := by
  rw [section15RootPaddingPhysicalParticle_label, section15RootPaddingLine_label]

end
end Boltzmann.Molecule
