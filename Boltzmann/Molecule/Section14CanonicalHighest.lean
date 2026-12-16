module

public import Boltzmann.Molecule.Section14CanonicalAtomOrder

/-!
# Proposition 14.2: the highest outsider is natural on original representatives

Among highest atoms outside the root descendants, choose the first in the
artificial order of the unpointed shape class. Existence comes from the
original acyclic parent relation. The chosen original atom is unchanged by
a C/O twist and is carried to the chosen atom by every root-label isomorphism
of a rooted connected molecule. The root atom is transported explicitly;
this does not introduce a pointed quotient or change class multiplicities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

namespace RawIncidenceIso

private theorem descendant_map {source target : RawIncidence}
    (iso : RawIncidenceIso source target) {atom root : source.Atom}
    (descendant : source.IsDescendant atom root) :
    target.IsDescendant (iso.atomEquiv atom) (iso.atomEquiv root) := by
  induction descendant with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ parent ih => exact Relation.ReflTransGen.tail ih (iso.parent parent)

private theorem precedes_map {source target : RawIncidence}
    (iso : RawIncidenceIso source target) {lower upper : source.Atom}
    (precedes : source.Precedes lower upper) :
    target.Precedes (iso.atomEquiv lower) (iso.atomEquiv upper) := by
  induction precedes with
  | single parent => exact Relation.TransGen.single (iso.parent parent)
  | tail _ parent ih => exact Relation.TransGen.tail ih (iso.parent parent)

private theorem outside_map {source target : RawIncidence}
    (iso : RawIncidenceIso source target) {atom root : source.Atom}
    (outside : atom ∈ source.atomFinset \ source.descendantsOf root) :
    iso.atomEquiv atom ∈ target.atomFinset \ target.descendantsOf (iso.atomEquiv root) := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
  intro descendant
  have pulled := descendant_map iso.symm ((target.mem_descendantsOf _ _).mp descendant)
  apply (Finset.mem_sdiff.mp outside).2
  rw [source.mem_descendantsOf]
  simpa [RawIncidenceIso.symm] using pulled

/-- Highest atoms outside the original root descendants transport under
an actual incidence isomorphism. No target order certificate is assumed. -/
theorem section14HighestOutside_map {source target : RawIncidence}
    (iso : RawIncidenceIso source target) {root current : source.Atom}
    (highest : source.IsHighestIn (source.atomFinset \ source.descendantsOf root) current) :
    target.IsHighestIn (target.atomFinset \ target.descendantsOf (iso.atomEquiv root))
      (iso.atomEquiv current) := by
  refine ⟨outside_map iso highest.1, ?_⟩
  intro candidate member precedes
  have member' := outside_map iso.symm member
  have precedes' := precedes_map iso.symm precedes
  apply highest.2 (iso.atomEquiv.symm candidate)
  · simpa [RawIncidenceIso.symm] using member'
  · simpa [RawIncidenceIso.symm] using precedes'

end RawIncidenceIso

namespace LabeledMolecule

private theorem exists_highest_min_rank (M : LabeledMolecule)
    (root : M.data.incidence.Atom)
    (outside : (M.data.incidence.atomFinset \ M.data.incidence.descendantsOf root).Nonempty) :
    ∃ current : M.data.incidence.Atom,
      M.data.incidence.IsHighestIn
        (M.data.incidence.atomFinset \ M.data.incidence.descendantsOf root) current ∧
      ∀ candidate, M.data.incidence.IsHighestIn
        (M.data.incidence.atomFinset \ M.data.incidence.descendantsOf root) candidate →
        M.section14AtomRank current ≤ M.section14AtomRank candidate := by
  let candidates := M.data.incidence.atomFinset.filter (fun current =>
    M.data.incidence.IsHighestIn
      (M.data.incidence.atomFinset \ M.data.incidence.descendantsOf root) current)
  obtain ⟨current, highest⟩ :=
    M.data.incidence.exists_isHighestIn M.wellFormed.parentAcyclic outside
  have nonempty : candidates.Nonempty :=
    ⟨current, Finset.mem_filter.mpr ⟨Finset.mem_univ _, highest⟩⟩
  obtain ⟨chosen, member, minimal⟩ := candidates.exists_min_image M.section14AtomRank nonempty
  exact ⟨chosen, (Finset.mem_filter.mp member).2,
    fun candidate highest => minimal candidate
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, highest⟩)⟩

/-- The highest outsider selected by the artificial order of the original
unpointed shape class. -/
def section14CanonicalHighestOutside (M : LabeledMolecule)
    (root : M.data.incidence.Atom)
    (outside : (M.data.incidence.atomFinset \ M.data.incidence.descendantsOf root).Nonempty) :
    M.data.incidence.Atom :=
  Classical.choose (exists_highest_min_rank M root outside)

/-- The selection is an actual highest original atom outside the descendants. -/
theorem section14CanonicalHighestOutside_spec (M : LabeledMolecule)
    (root : M.data.incidence.Atom)
    (outside : (M.data.incidence.atomFinset \ M.data.incidence.descendantsOf root).Nonempty) :
    M.data.incidence.IsHighestIn
      (M.data.incidence.atomFinset \ M.data.incidence.descendantsOf root)
      (M.section14CanonicalHighestOutside root outside) :=
  (Classical.choose_spec (exists_highest_min_rank M root outside)).1

private theorem canonicalHighest_min (M : LabeledMolecule)
    (root : M.data.incidence.Atom)
    (outside : (M.data.incidence.atomFinset \ M.data.incidence.descendantsOf root).Nonempty)
    (candidate : M.data.incidence.Atom)
    (highest : M.data.incidence.IsHighestIn
      (M.data.incidence.atomFinset \ M.data.incidence.descendantsOf root) candidate) :
    M.section14AtomRank (M.section14CanonicalHighestOutside root outside) ≤
      M.section14AtomRank candidate :=
  (Classical.choose_spec (exists_highest_min_rank M root outside)).2 candidate highest

/-- The same original atom is selected after any C/O change. -/
theorem section14CanonicalHighestOutside_twist_eq (M : LabeledMolecule)
    (root current : M.data.incidence.Atom)
    (outside : (M.data.incidence.atomFinset \ M.data.incidence.descendantsOf root).Nonempty) :
    (M.section14TwistAt current).section14CanonicalHighestOutside root outside =
      M.section14CanonicalHighestOutside root outside := by
  rfl

end LabeledMolecule

namespace LabeledMoleculeIso

/-- The artificial choice respects the original root-label isomorphism.
Only the source's actual root/component condition is required. -/
theorem section14CanonicalHighestOutside_map {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target) (rootLine : source.data.incidence.Line)
    (isRoot : source.data.layers.IsRootLine rootLine)
    (connected : ∀ line : source.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine source rootLine =
        HardSphere.definition57ExactComponentOfLine source line)
    (root : source.data.incidence.Atom)
    (sourceOutside :
      (source.data.incidence.atomFinset \ source.data.incidence.descendantsOf root).Nonempty)
    (targetOutside : (target.data.incidence.atomFinset \
      target.data.incidence.descendantsOf (iso.dataIso.incidenceIso.atomEquiv root)).Nonempty) :
    iso.dataIso.incidenceIso.atomEquiv (source.section14CanonicalHighestOutside root sourceOutside) =
      target.section14CanonicalHighestOutside (iso.dataIso.incidenceIso.atomEquiv root)
        targetOutside := by
  let raw := iso.dataIso.incidenceIso
  let selected := target.section14CanonicalHighestOutside (raw.atomEquiv root) targetOutside
  have selectedHighest := target.section14CanonicalHighestOutside_spec
    (raw.atomEquiv root) targetOutside
  have pulledHighest : source.data.incidence.IsHighestIn
      (source.data.incidence.atomFinset \ source.data.incidence.descendantsOf root)
      (raw.atomEquiv.symm selected) := by
    have pulled := raw.symm.section14HighestOutside_map selectedHighest
    simpa [RawIncidenceIso.symm, selected] using pulled
  have sourceMinimal := source.canonicalHighest_min root sourceOutside _ pulledHighest
  have mappedHighest := raw.section14HighestOutside_map
    (source.section14CanonicalHighestOutside_spec root sourceOutside)
  have targetMinimal := target.canonicalHighest_min (raw.atomEquiv root) targetOutside _ mappedHighest
  have sourceRank := iso.section14AtomRank_map rootLine isRoot connected
    (source.section14CanonicalHighestOutside root sourceOutside)
  have targetRank := iso.section14AtomRank_map rootLine isRoot connected (raw.atomEquiv.symm selected)
  have targetRank' : target.section14AtomRank selected =
      source.section14AtomRank (raw.atomEquiv.symm selected) := by
    simpa only [raw, Equiv.apply_symm_apply] using targetRank
  apply target.section14AtomRank_injective
  apply Nat.le_antisymm
  · exact sourceRank.trans_le (sourceMinimal.trans_eq targetRank'.symm)
  · exact targetMinimal

end LabeledMoleculeIso

end

end Boltzmann.Molecule
