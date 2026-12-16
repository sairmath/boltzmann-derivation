module

public import Boltzmann.Molecule.Section15RankPreservingGrowth
public import Boltzmann.Molecule.Cutting.Up

/-!
# The actual initial transversal tree in Proposition 15.1

Locked source: arXiv:2408.07818v3, printed page 185, construction of A1.
Start at a genuine lowest original atom, whose singleton is transversal
and has original integer rank zero. The recorded one-bond growth then
constructs A1, with no supplied terminal set or rank-zero hypothesis.
This is the initial graph construction, not the good/bad cutting result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- A lowest original atom has a genuine singleton transversal witness. -/
def section15LowestSingletonWitness {M : RawIncidence} {n : M.Atom}
    (lowest : M.IsLowestIn Finset.univ n) : M.Section15TransversalWitness {n} where
  plus := Finset.univ \ {n}
  minus := ∅
  disjoint := Finset.disjoint_empty_right _
  cover := Finset.union_empty _
  minus_not_parent := by simp
  base_not_parent := by
    intro a ha b _ parent
    have haEq := Finset.mem_singleton.mp ha
    subst a
    exact lowest.2 b (Finset.mem_univ _) (Relation.TransGen.single parent)

theorem section15_singleton_preconnected (M : RawIncidence) (n : M.Atom) :
    (M.bondSimpleGraph {n}).Preconnected := by
  intro a b
  have eq : a = b := Subtype.ext
    ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)
  subst b
  exact SimpleGraph.Reachable.refl _

/-- Acyclic parent order excludes an original self-bond at a singleton. -/
theorem section15_singleton_recollisionNumber (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (acyclic : M.ParentAcyclic)
    (n : M.Atom) : M.recollisionNumber orientation {n} = 0 := by
  have empty : M.bondsWithin orientation {n} = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e member
    obtain ⟨hp, hc⟩ := (M.mem_bondsWithin orientation {n} e).mp member
    have parent := orientation.parentVia_endpoints e
    rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hc] at parent
    exact (acyclic.parent_ne ⟨e.1, parent⟩) rfl
  have components := section15_bondComponentNumber_eq_one
    (Finset.singleton_nonempty n) (M.section15_singleton_preconnected n)
  simp only [recollisionNumber, bondNumberWithin, empty, Finset.card_empty,
    Finset.card_singleton, components]
  decide

/-- Construct the paper's first tree and its actual ordered one-bond
additions. It reaches the entire molecule or an actual nonempty X-zero. -/
theorem section15_exists_initial_tree (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (acyclic : M.ParentAcyclic)
    (ambientConnected : (M.bondSimpleGraph Finset.univ).Preconnected)
    (nonempty : (Finset.univ : Finset M.Atom).Nonempty) :
    ∃ (n : M.Atom) (steps : List M.Atom) (A : Finset M.Atom),
      M.IsLowestIn Finset.univ n ∧
      M.Section15OneBondGrowth orientation {n} steps A ∧
      A.Nonempty ∧ M.Section15IsTransversal A ∧
      (M.bondSimpleGraph A).Preconnected ∧ M.recollisionNumber orientation A = 0 ∧
      A.card = 1 + steps.length ∧
      (A = Finset.univ ∨ M.section15XZero orientation A ≠ ∅) := by
  obtain ⟨n, lowest⟩ := M.exists_isLowestIn acyclic nonempty
  obtain ⟨steps, A, growth, transversal, connected, rank, terminal⟩ :=
    section15_exists_recorded_rank_preserving_growth orientation acyclic ambientConnected
      (Finset.singleton_nonempty n) (M.section15_singleton_preconnected n)
      ⟨section15LowestSingletonWitness lowest⟩
  refine ⟨n, steps, A, lowest, growth,
    (Finset.singleton_nonempty n).mono growth.subset, transversal, connected,
    rank.trans (M.section15_singleton_recollisionNumber orientation acyclic n), ?_, terminal⟩
  simpa only [Finset.card_singleton] using growth.card_eq

end
end Boltzmann.Molecule.RawIncidence
