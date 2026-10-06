module

public import Boltzmann.Molecule.Cutting.ToyLayerChainNumerics

/-!
# Literal occurrence and initial-root clauses for the finite chain

Every original particle line occurs in each of the two physical layers.
This is lifespan membership, including root lines whose upper-layer atom
carrier is empty. The original lower crossing set is consequently the
intersection of the two occurrence sets.

The canonical initial-root set is empty. The source initial-root condition
on the link degree of its original bottom ends therefore holds by empty
membership elimination. No requirement on the other bottom ends is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyLayerChainFixture

noncomputable section

/-- Every original line has lifespan membership in each physical layer;
this does not assert an atom on that line in that layer. -/
theorem chain_linesOccurringAt_eq_univ
    (n : ℕ) (layer : AtomLayer bounds) :
    (layers n).linesOccurringAt layer = Finset.univ := by
  ext line
  simp only [LayerData.mem_linesOccurringAt, Finset.mem_univ, iff_true]
  change 1 ≤ layer.val ∧
    (if 1 ≤ line.val.val ∧ line.val.val ≤ n
      then FinishLayer.physical bounds.top else FinishLayer.rootSentinel).Contains layer
  refine ⟨layer.lower_le, ?_⟩
  split_ifs
  · exact layer.le_upper
  · trivial

/-- The unique adjacent physical-layer pair has exactly the source
crossing/intersection identity on the original line carrier. -/
theorem chain_adjacent_crossing_eq_intersection (n : ℕ) :
    (layers n).linesCrossingAt bounds.bottom =
      (layers n).linesOccurringAt bounds.bottom ∩
        (layers n).linesOccurringAt bounds.top := by
  rw [cross_bottom, chain_linesOccurringAt_eq_univ, chain_linesOccurringAt_eq_univ]
  exact (Finset.inter_self _).symm

/-- The initial-root link-degree condition uses the original line label,
its actual bottom end and the existing link carrier. For this fixture its
premise is false because the canonical initial-root set is empty. -/
theorem chain_initial_root_bottom_link_degree
    (n : ℕ) (hn : 0 < n) (line : (raw n).Line)
    (hline : (labeled n hn).labels line ∈ initialLinkLabelSet (labeled n hn)) :
    let bottom := (wellFormed n hn).lineEndWellFormed.bottomEndOf line
    ((moleculeData n).links.linksAtEnd bottom).card = 1 ∨
      ((moleculeData n).links.linksAtEnd bottom).card = 2 := by
  rw [initial_link_label_set n hn] at hline
  exact (Finset.notMem_empty _ hline).elim

end
end Boltzmann.Molecule.ToyLayerChainFixture
