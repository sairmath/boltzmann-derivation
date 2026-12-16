module

public import Boltzmann.Molecule.Section15RootPaddingTopClause
public import Boltzmann.Molecule.Section15RootPaddingWord
public import Boltzmann.Molecule.Section15ComponentQualification
public import Boltzmann.Molecule.Cutting.ToyWholeAtomComponents

/-!
# Original word components supply the exceptional top structure

Source: arXiv:2408.07818v3, (5.96)--(5.97), Definition 3.20(4).
The component is the existing canonical complete-component restriction
of the same physical collision word. Its connectivity, C atoms and lack
of empty lines are derived from that restriction and a retained actual
atom. They are not assumptions on a newly chosen graph. Consequently
the actual numeric first-bad bounds imply the complete top-layer clause
after adding the missing original root particles.

This does not identify a structural component with an E trajectory or
assert the multi-layer truncation predicate before temporal splicing.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false

namespace Boltzmann.Molecule
noncomputable section
open Classical RawIncidence MoleculeData ComponentRestrictionConstruction
open scoped NNReal

variable {N : ℕ} (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
  (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
  (eventTime : Fin word.length → ℝ≥0)
  (bounded : ∀ event, eventTime event ≤ (ell : ℝ≥0) * tau.1)
  (chronological : StrictMono eventTime) (particle : Fin N)

local notation "source" => physicalCollisionWordMoleculeData word ell ellPositive tau eventTime bounded
local notation "wf" => physicalCollisionWordMoleculeData_wellFormed word ell ellPositive tau eventTime bounded chronological
local notation "owner" => (source).incidence.moleculeComponentOfLine (wf).lineEndWellFormed
  (physicalCollisionWordLineEquivIdentity word particle)
local notation "component" => section15WordComponentLabeledMolecule word ell ellPositive tau eventTime
  bounded chronological particle

/-- The original word has only C atoms and the canonical restriction keeps their kinds. -/
theorem section15WordComponent_allC : (component).data.IsCMolecule :=
  section15Component_allC wf {owner} (physicalCollisionWordRawIncidence_isCMolecule word)

/-- The selected native component has no isolated empty edge if it retains an atom. -/
theorem section15WordComponent_noEmpty
    (nonempty : Nonempty (component).data.incidence.Atom) :
    (component).data.incidence.emptyEndEdges = ∅ := by
  obtain ⟨atom⟩ := nonempty
  exact (component).data.incidence.section15_native_connected_no_empty
    (component).wellFormed.linePathWellFormed (component).wellFormed.atomsHaveTwoBottomPorts
    (section15Component_singleton_native wf owner) atom

/-- Every actual retained line has an original incident atom. -/
theorem section15WordComponent_everyLine_intersects
    (nonempty : Nonempty (component).data.incidence.Atom)
    (line : (component).data.incidence.Line) :
    (component).data.incidence.LineIntersectsAtomSet Finset.univ line := by
  have noEmpty := section15WordComponent_noEmpty word ell ellPositive tau eventTime bounded
    chronological particle nonempty
  have atoms : ((component).data.incidence.atomsOnLine line).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro absent
    have empty := (component).data.incidence.bottom_emptyEnd_of_atomsOnLine_eq_empty
      (component).wellFormed.linePathWellFormed line absent
    have member := (component).data.incidence.mem_emptyEndEdges _ |>.mpr empty
    rw [noEmpty] at member
    exact Finset.notMem_empty _ member
  obtain ⟨atom, member⟩ := atoms
  exact ⟨atom, Finset.mem_univ _, (component).data.incidence.mem_atomsOnLine line atom |>.mp member⟩

/-- The complete atom-bond graph has at most one component, by the
actual native-component equivalence, not an aggregate rank estimate. -/
theorem section15WordComponent_bondConnected
    (nonempty : Nonempty (component).data.incidence.Atom) :
    (component).data.incidence.bondComponentNumber Finset.univ ≤ 1 := by
  rw [(component).data.toy_whole_bondComponentNumber_eq_moleculeComponent_card
    (component).wellFormed (section15WordComponent_noEmpty word ell ellPositive tau eventTime
      bounded chronological particle nonempty)]
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_le_one_iff_subsingleton).mpr (section15Component_singleton_native wf owner)

/-- The same actual component, with the same original root labels,
satisfies the complete exceptional top clause from its first-bad bounds. -/
theorem section15WordComponentRootPadding_truncationTopClause
    (parameters : Definition320Parameters) (s : ℕ)
    (nonempty : Nonempty (component).data.incidence.Atom)
    (roots : s ≤ parameters.clusterCap parameters.ell)
    (particles : (component).data.incidence.particleLineNumber ≤
      2 * parameters.clusterCap parameters.ell)
    (rank : (component).data.incidence.recollisionNumber (component).wellFormed.bondOrientation
      Finset.univ ≤ (2 * parameters.recollisionCap : ℕ))
    (bad : parameters.clusterCap parameters.ell < (component).data.incidence.particleLineNumber ∨
      (parameters.recollisionCap : ℤ) < (component).data.incidence.recollisionNumber
        (component).wellFormed.bondOrientation Finset.univ) :
    let padded := section15WordComponentRootPadding word ell ellPositive tau eventTime bounded
      chronological particle parameters.ell s
    Definition320TruncationTopClause parameters padded.data padded.wellFormed := by
  apply section15RootPadding_truncationTopClause
  · exact section15WordComponent_bondConnected word ell ellPositive tau eventTime bounded
      chronological particle nonempty
  · exact section15WordComponent_everyLine_intersects word ell ellPositive tau eventTime bounded
      chronological particle nonempty
  · exact section15WordComponent_allC word ell ellPositive tau eventTime bounded chronological particle
  · simpa [paperParticleLabelSet] using roots
  · exact particles
  · exact rank
  · exact bad

end
end Boltzmann.Molecule
