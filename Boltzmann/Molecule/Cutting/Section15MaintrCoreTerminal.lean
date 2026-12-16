module

public import Boltzmann.Molecule.Cutting.Section15MaintrCore
public import Boltzmann.Molecule.Section15TransversalOriented

/-!
# Section 15: exact terminal condition and the full-base obstruction

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 2(3)--(4), page 184,
and Definition 13.12(8), page 163. The latter permits degree-three cuts only.
Under the local degree-three/four condition, a terminal literal core has
exhausted its upper carrier, is proper, and has only degree-four base atoms.
Hence completion additionally requires excluding nonempty full residual
components. Definition 13.12 explicitly has such an input condition; it is
not silently inserted into the unrestricted Definition 15.9 statement.

The full-input obstruction below concerns a genuine original state and the
actual upper closure. It does not assert that arbitrary preprocessing reaches
that state; the no-cut forest/empty-seed case must be checked separately.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- All-degree-four base atoms make a proper state, without any assumption
about connectivity, forest shape, or goodness. -/
theorem section15MaintrCore_proper_of_all_four
    {A S : Finset M.Atom} (degrees : ∀ n ∈ S ∩ A, M.degreeIn S n = 4) :
    M.ToyProper S (S ∩ A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn; rw [degrees n hn]; omega
  · intro n hn m _ _ both
    have four := degrees n hn
    omega
  · intro n hn m _ r _ _ _ _ triple
    have four := degrees n hn
    omega

/-- The exact obstruction: once the upper carrier is gone, a proper base
containing only degree-four atoms admits no step of the printed final sweep. -/
theorem section15MaintrCore_terminal_of_all_four
    {A U S : Finset M.Atom} (upperEmpty : S ∩ U = ∅)
    (degrees : ∀ n ∈ S ∩ A, M.degreeIn S n = 4) :
    M.Section15MaintrCoreTerminal A U S := by
  have proper := M.section15MaintrCore_proper_of_all_four degrees
  intro op T step
  cases step with
  | upperSingle _ lowest _ =>
      exact Finset.notMem_empty _ (upperEmpty ▸ lowest.1)
  | upperPair _ lowest _ _ _ =>
      exact Finset.notMem_empty _ (upperEmpty ▸ lowest.1)
  | repair notProper _ => exact notProper proper
  | finalSingle _ _ member degree =>
      have four := degrees _ member
      omega

/-- Exact terminal characterization under the actual local degree range.
The degree range is an explicit interface here, not a postulated global
termination result or an assumption that the final base is empty. -/
theorem section15MaintrCore_terminal_iff
    (acyclic : M.ParentAcyclic) {A U S : Finset M.Atom}
    (degrees : ∀ n ∈ S ∩ A, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4) :
    M.Section15MaintrCoreTerminal A U S ↔
      S ∩ U = ∅ ∧ M.ToyProper S (S ∩ A) ∧
        ∀ n ∈ S ∩ A, M.degreeIn S n = 4 := by
  constructor
  · intro terminal
    have proper : M.ToyProper S (S ∩ A) := by
      by_contra notProper
      obtain ⟨op, legal⟩ := M.toy_greedy_exists_of_not_proper acyclic
        Finset.inter_subset_left degrees notProper
      have legal' : op.Legal S A := by
        cases op <;> simpa [ToyGreedyAction.Legal, ToyGreedyPair, ToyGreedyTriple,
          Finset.inter_assoc] using legal
      exact terminal _ _ (.repair notProper legal')
    have upperEmpty : S ∩ U = ∅ := by
      by_contra nonempty
      obtain ⟨n, lowest⟩ := M.exists_isLowestIn acyclic
        (Finset.nonempty_iff_ne_empty.mpr nonempty)
      by_cases partner : M.ToyLowerThreeNeighbor S A n
      · obtain ⟨p, member, adjacent, three⟩ := partner
        exact terminal _ _ (.upperPair proper lowest member adjacent three)
      · exact terminal _ _ (.upperSingle proper lowest partner)
    refine ⟨upperEmpty, proper, ?_⟩
    intro n member
    exact (degrees n member).resolve_left (fun three =>
      terminal _ _ (.finalSingle proper upperEmpty member three))
  · rintro ⟨upperEmpty, _, degrees⟩
    exact M.section15MaintrCore_terminal_of_all_four upperEmpty degrees

/-- For the actual full original base, its actual upper closure is empty. -/
theorem section15MaintrCore_XPlus_univ_empty
    (orientation : M.BondOrientationWellFormed) :
    M.section15XPlus orientation Finset.univ = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n member
  obtain ⟨q, stage⟩ := (Finset.mem_filter.mp member).2
  exact M.section15XPlusStage_not_mem orientation Finset.univ q stage (Finset.mem_univ _)

/-- The literal core genuinely cannot start on a nonempty full original
base with its actual empty upper closure. This makes the missing source
no-full-component condition observable, rather than adding a degree-four cut. -/
theorem section15MaintrCore_full_input_obstruction
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (full : M.IsFull) (orientation : M.BondOrientationWellFormed)
    (nonempty : (Finset.univ : Finset M.Atom).Nonempty) :
    M.Section15MaintrCoreTerminal Finset.univ
      (M.section15XPlus orientation Finset.univ) Finset.univ ∧
      (Finset.univ ∩ (Finset.univ : Finset M.Atom)).Nonempty := by
  refine ⟨?_, by simpa only [Finset.univ_inter] using nonempty⟩
  apply M.section15MaintrCore_terminal_of_all_four
  · rw [M.section15MaintrCore_XPlus_univ_empty, Finset.inter_empty]
  · intro n _
    rw [M.degreeIn_univ_eq_degree path acyclic]
    exact (M.forall_degree_eq_four_iff_isFull path acyclic top bottom).mpr full n

end

end Boltzmann.Molecule.RawIncidence
