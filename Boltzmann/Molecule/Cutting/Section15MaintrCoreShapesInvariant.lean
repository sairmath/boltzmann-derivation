module

public import Boltzmann.Molecule.Cutting.Section15MaintrUpExecution
public import Boltzmann.Molecule.Cutting.Section15TransInvariantTerminal
public import Boltzmann.Molecule.Cutting.ToyMainElementary

/-!
# Actual upper-port invariants of the MAINTRUP core

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 2(3)--(4)
and Proposition 15.10, pages 184--185. The removed original upper seed
forces every subsequently lowest upper atom to have degree at most three.
No-top-fixed-end assertions are derived from the original transversal
order and preserved by literal core cuts, including greedy lower repairs.
These are port and original-carrier statements, not physical goodness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- Every upper-closure member retains its original pair of activating
child bonds, now viewed in the full closure union the base. -/
theorem section15MaintrCore_upper_activation
    (orientation : M.BondOrientationWellFormed) {A : Finset M.Atom} {n : M.Atom}
    (member : n ∈ M.section15XPlus orientation A) :
    M.Section15TwoChildrenIn orientation (M.section15XPlus orientation A ∪ A) n := by
  obtain ⟨q, stage⟩ := (Finset.mem_filter.mp member).2
  induction q with
  | zero =>
      obtain ⟨e, f, different, first, second⟩ := (Finset.mem_filter.mp stage).2.2
      exact ⟨e, f, different, ⟨first.1, Finset.mem_union_right _ first.2⟩,
        ⟨second.1, Finset.mem_union_right _ second.2⟩⟩
  | succ q ih =>
      rcases (Finset.mem_filter.mp stage).2.2 with old | activated
      · exact ih old
      · obtain ⟨e, f, different, first, second⟩ := activated
        have lift : M.section15XPlusStage orientation A q ∪ A ⊆
            M.section15XPlus orientation A ∪ A := by
          intro a member
          rcases Finset.mem_union.mp member with earlier | base
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, earlier⟩)
          · exact Finset.mem_union_right _ base
        exact ⟨e, f, different, ⟨first.1, lift first.2⟩, ⟨second.1, lift second.2⟩⟩

/-- A non-seed upper atom has an original child in the upper closure;
when it is lowest among survivors, that child has already been removed. -/
theorem section15MaintrCore_lowest_missing_child
    (orientation : M.BondOrientationWellFormed) {A S : Finset M.Atom} {n : M.Atom}
    (lowest : M.IsLowestIn (S ∩ M.section15XPlus orientation A) n)
    (notSeed : n ∉ M.section15XPlusZero orientation A) :
    ∃ child ∉ S, M.Parent n child := by
  have upper := (Finset.mem_inter.mp lowest.1).2
  obtain ⟨e, f, different, first, second⟩ := M.section15MaintrCore_upper_activation orientation upper
  have one {edge : M.BondEdge} (parent : orientation.parentAtom edge = n)
      (child : orientation.childAtom edge ∈ M.section15XPlus orientation A) :
      ∃ c ∉ S, M.Parent n c := by
    have relation : M.Parent n (orientation.childAtom edge) := by
      rw [← parent]
      exact ⟨edge.1, orientation.parentVia_endpoints edge⟩
    exact ⟨orientation.childAtom edge, fun live =>
      lowest.2 _ (Finset.mem_inter.mpr ⟨live, child⟩) (M.precedes_of_parent relation), relation⟩
  rcases Finset.mem_union.mp first.2 with upperChild | baseChild
  · exact one first.1 upperChild
  rcases Finset.mem_union.mp second.2 with upperChild | otherBase
  · exact one second.1 upperChild
  · exfalso
    apply notSeed
    obtain ⟨q, stage⟩ := (Finset.mem_filter.mp upper).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      M.section15XPlusStage_not_mem orientation A q stage,
      e, f, different, ⟨first.1, baseChild⟩, ⟨second.1, otherBase⟩⟩

/-- The omitted degree-four branch in the printed core is justified by
the actually removed seed and a missing original child bond. -/
theorem section15MaintrCore_lowest_degree_le_three
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S : Finset M.Atom} {n : M.Atom}
    (lowest : M.IsLowestIn (S ∩ M.section15XPlus orientation A) n)
    (notSeed : n ∉ M.section15XPlusZero orientation A) : M.degreeIn S n ≤ 3 := by
  obtain ⟨child, absent, parent⟩ := M.section15MaintrCore_lowest_missing_child orientation lowest notSeed
  exact M.toy_degree_le_three_of_missing_neighbor path acyclic allC top bottom
    (Finset.mem_univ n) (Finset.mem_univ child) absent (Or.inl parent)

/-- Base atoms are not parents of upper-closure atoms, on their original
identities rather than a post-cut neighbor abstraction. -/
theorem section15MaintrCore_noReverse
    (orientation : M.BondOrientationWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A) :
    ∀ a ∈ A, ∀ u ∈ M.section15XPlus orientation A, ¬ M.Parent a u := by
  intro a base u upper
  rw [(M.section15X_oriented_eq orientation top bottom w).1] at upper
  exact w.base_not_parent a base u (Finset.mem_inter.mp upper).2

/-- Removing only base atoms and original upper-seed atoms preserves all
upper top ports. Each seed's two bottom bonds already terminate in A. -/
theorem section15MaintrCore_initial_noTop
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (full : M.IsFull) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S : Finset M.Atom}
    (w : M.Section15TransversalWitness A)
    (removed : Finset.univ \ S ⊆ A ∪ M.section15XPlusZero orientation A) :
    M.NoCTopFixedEndIn S (S ∩ M.section15XPlus orientation A) := by
  have start := M.toy_full_initial_noTop full
    (Finset.univ ∩ M.section15XPlus orientation A)
  have result := M.toy_noTop_cut path acyclic allC start (A := Finset.univ \ S) (by
    intro a cut q live parent
    have upper := (Finset.mem_inter.mp live).2
    rcases Finset.mem_union.mp (removed cut) with base | seed
    · exact M.section15MaintrCore_noReverse orientation top bottom w a base q upper parent
    · have child := M.section15TwoChildrenIn_all_children orientation top bottom
        (Finset.mem_filter.mp seed).2.2 parent
      exact (Finset.disjoint_left.mp (M.section15MaintrSelectedState_disjoint orientation A)) child upper)
  simpa only [Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)] using result

/-- Every literal core step preserves the genuine upper no-top invariant,
including both members of an upper pair and all greedy repair atoms. -/
theorem Section15MaintrCoreStep.noTop {A U S T : Finset M.Atom} {op : ToyMainAction M}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (reverse : ∀ a ∈ A, ∀ u ∈ U, ¬ M.Parent a u)
    (step : M.Section15MaintrCoreStep A U S op T)
    (noTop : M.NoCTopFixedEndIn S (S ∩ U)) : M.NoCTopFixedEndIn T (T ∩ U) := by
  rw [step.remaining_eq]
  apply M.toy_noTop_cut path acyclic allC noTop
  intro a selected q surviving parent
  have live : q ∈ S ∩ U := Finset.mem_inter.mpr
    ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp surviving).1).1, (Finset.mem_inter.mp surviving).2⟩
  cases step with
  | upperSingle _ lowest _ =>
      exact lowest.2 q live (M.precedes_of_parent ((Finset.mem_singleton.mp selected) ▸ parent))
  | upperPair _ lowest inBase _ _ =>
      rcases Finset.mem_insert.mp selected with rfl | selected
      · exact lowest.2 q live (M.precedes_of_parent parent)
      · have same := Finset.mem_singleton.mp selected
        exact reverse _ (Finset.mem_inter.mp inBase).2 q (Finset.mem_inter.mp live).2 (same ▸ parent)
  | repair _ legal =>
      exact reverse a (Finset.mem_inter.mp (legal.atoms_subset selected)).2 q
        (Finset.mem_inter.mp live).2 parent
  | finalSingle _ _ inBase _ =>
      have same := Finset.mem_singleton.mp selected
      exact reverse _ (Finset.mem_inter.mp inBase).2 q (Finset.mem_inter.mp live).2 (same ▸ parent)

end
end Boltzmann.Molecule.RawIncidence
