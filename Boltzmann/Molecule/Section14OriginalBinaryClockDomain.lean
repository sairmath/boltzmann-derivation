module

public import Boltzmann.Molecule.Section14OriginalChildren
public import Boltzmann.Molecule.ActualRootClockDomain

/-!
# Proposition 14.4: the original D_t splits at the root time

The paper's first-layer whole D_t is exactly the root interval together
with the domains of the occupied original bottom branches. The upper
endpoint of each child domain is the actual root clock. The existing
Chapter 9 root-domain theorem is reused, including all parent inequalities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical ActualRootClockDomain
noncomputable section

/-- The literal original first-layer D_t decomposition used in (14.20).
An absent original child imposes no child-domain condition. -/
theorem section14_original_binary_clock_domain (M : LabeledMolecule)
    (root : M.data.incidence.Atom)
    (allDescendants : M.data.incidence.descendantsOf root = Finset.univ)
    (presentation : M.data.incidence.Definition73AtomBranchPresentation root)
    (tau : PositiveLayerWidth)
    (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = 1)
    (time : ℝ) (times : Definition73RealAtomTimes M.data.incidence) :
    (times ∈ definition73RealAssociatedTimeDomain M.data.layers tau ∧ ∀ atom, times atom < time) ↔
      (0 < times root ∧ times root < (tau.1 : ℝ) ∧ times root < time) ∧
        ∀ (slot : Fin 2) (child : M.data.incidence.Atom),
          M.section14OriginalChildAtSlot root presentation slot = some child →
          times ∈ rootClockDomain M.data.incidence child 0 (times root) := by
  have domain : rootClockDomain M.data.incidence root 0 (tau.1 : ℝ) =
      definition73RealAssociatedTimeDomain M.data.layers tau := by
    simpa only [Nat.cast_one, sub_self, zero_mul, one_mul] using
      rootClockDomain_eq_realAssociatedTimeDomain_of_single_layer M.data.incidence M.data.layers tau root allDescendants 1 singleLayer
  constructor
  · rintro ⟨member, before⟩
    have rootMember : times ∈ rootClockDomain M.data.incidence root 0 (tau.1 : ℝ) := domain.symm ▸ member
    have split := (mem_rootClockDomain_iff_root_children M.data.incidence root 0 (tau.1 : ℝ) times).mp rootMember
    refine ⟨⟨split.1.1, split.1.2, before root⟩, ?_⟩
    intro slot child childAtSlot
    exact split.2 child ((M.section14_parent_iff_original_child_slot root child presentation).mpr ⟨slot, childAtSlot⟩)
  · rintro ⟨rootBounds, branches⟩
    have rootMember : times ∈ rootClockDomain M.data.incidence root 0 (tau.1 : ℝ) := by
      apply (mem_rootClockDomain_iff_root_children M.data.incidence root 0 (tau.1 : ℝ) times).mpr
      refine ⟨⟨rootBounds.1, rootBounds.2.1⟩, ?_⟩
      intro child parent
      obtain ⟨slot, childAtSlot⟩ := (M.section14_parent_iff_original_child_slot root child presentation).mp parent
      exact branches slot child childAtSlot
    refine ⟨domain ▸ rootMember, ?_⟩
    intro atom
    have member : atom ∈ M.data.incidence.descendantsOf root := by rw [allDescendants]; exact Finset.mem_univ _
    rcases (M.data.incidence.isDescendant_iff_eq_or_precedes atom root).mp
      ((M.data.incidence.mem_descendantsOf root atom).mp member) with same | before
    · simpa only [same] using rootBounds.2.2
    · exact (time_lt_of_precedes rootMember (M.data.incidence.self_mem_descendantsOf root) before).trans rootBounds.2.2

end
end Boltzmann.Molecule.LabeledMolecule
