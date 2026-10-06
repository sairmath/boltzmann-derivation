module

public import Boltzmann.Molecule.Section15GrowthChain
public import Boltzmann.Molecule.Cutting.Section15FinalScaleCases

/-!
# Indexed original bases of the Section 15 closure-growth chain

Source: arXiv:2408.07818v3, pages185–186, Figure68 and proof of
Proposition15.1. Index i is the original A_(i+1). A chain with L entries
ends at A_(L+1). Every intermediate carrier below is the recorded original
set, not a replacement with equal cardinality or an arbitrary rank sequence.
These are graph-construction results, not cutting or physical-goodness claims.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- The initial A followed by the literal next B of each recorded entry.
Outside the finite range the function stays at the actual final carrier. -/
def section15FinalGrowthBase (A : Finset M.Atom)
    (steps : List (Finset M.Atom × Finset M.Atom × List M.Atom)) (i : ℕ) :
    Finset M.Atom :=
  match steps, i with
  | [], _ => A
  | _ :: _, 0 => A
  | entry :: tail, i + 1 => section15FinalGrowthBase entry.2.1 tail i

theorem section15FinalGrowthBase_zero (A : Finset M.Atom)
    (steps : List (Finset M.Atom × Finset M.Atom × List M.Atom)) :
    section15FinalGrowthBase A steps 0 = A := by
  cases steps <;> rfl

theorem Section15ClosureGrowth.index_terminal
    {h : M.BondOrientationWellFormed} {A B : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom × List M.Atom)}
    (chain : M.Section15ClosureGrowth h A steps B) :
    section15FinalGrowthBase A steps steps.length = B := by
  induction chain with
  | nil => rfl
  | cons _ _ _ ih => exact ih

/-- Both adjacent indexed carriers equal the old and new sets of the same
actual recorded entry. This proves the chronology, not only membership. -/
theorem Section15ClosureGrowth.index_entry
    {h : M.BondOrientationWellFormed} {A B : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom × List M.Atom)}
    (chain : M.Section15ClosureGrowth h A steps B) :
    ∀ (i : ℕ) (hi : i < steps.length),
      section15FinalGrowthBase A steps i = steps[i].1 ∧
      section15FinalGrowthBase A steps (i + 1) = steps[i].2.1 := by
  induction chain with
  | nil => simp
  | @cons A B C added steps _ _ _ ih =>
      intro i hi
      cases i with
      | zero => exact ⟨rfl, section15FinalGrowthBase_zero B steps⟩
      | succ i =>
          exact ih i (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi)

/-- Nonemptiness, transversality and connectedness propagate through the
actual closure and recorded one-bond extensions, including the final base. -/
theorem Section15ClosureGrowth.index_geometry
    {h : M.BondOrientationWellFormed} (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A B : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom × List M.Atom)}
    (chain : M.Section15ClosureGrowth h A steps B)
    (nonempty : A.Nonempty) (connected : (M.bondSimpleGraph A).Preconnected)
    (transversal : M.Section15IsTransversal A) :
    ∀ i, (section15FinalGrowthBase A steps i).Nonempty ∧
      M.Section15IsTransversal (section15FinalGrowthBase A steps i) ∧
      (M.bondSimpleGraph (section15FinalGrowthBase A steps i)).Preconnected := by
  induction chain with
  | nil => exact fun _ => ⟨nonempty, transversal, connected⟩
  | @cons A B C added steps _ growth _ ih =>
      have closureConnected := M.section15X_union_preconnected h nonempty connected
      have closureTransversal := M.section15X_union_transversal h top bottom transversal
      have nextConnected := (growth.connected_rank acyclic closureConnected).1
      have nextTransversal := growth.transversal closureTransversal
      have nextNonempty := (nonempty.mono
        (Finset.subset_union_right (s₁ := M.section15X h A))).mono growth.subset
      intro i
      cases i with
      | zero => exact ⟨nonempty, transversal, connected⟩
      | succ i => exact ih nextNonempty nextConnected nextTransversal i

/-- The exact original rank equation and printed rank-increment estimate
hold between adjacent indexed bases. -/
theorem Section15ClosureGrowth.index_rank
    {h : M.BondOrientationWellFormed} (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A B : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom × List M.Atom)}
    (chain : M.Section15ClosureGrowth h A steps B)
    (nonempty : A.Nonempty) (connected : (M.bondSimpleGraph A).Preconnected)
    (transversal : M.Section15IsTransversal A) (i : ℕ) (hi : i < steps.length) :
    M.recollisionNumber h (section15FinalGrowthBase A steps (i + 1)) =
      M.recollisionNumber h (section15FinalGrowthBase A steps i ∪
        M.section15X h (section15FinalGrowthBase A steps i)) ∧
    M.recollisionNumber h (section15FinalGrowthBase A steps (i + 1)) ≤
      M.recollisionNumber h (section15FinalGrowthBase A steps i) +
        10 * ((M.section15X h (section15FinalGrowthBase A steps i)).card : ℤ) := by
  obtain ⟨before, after⟩ := chain.index_entry i hi
  rw [before, after]
  have actual := chain.entry_geometry acyclic top bottom nonempty connected transversal
    steps[i] (List.getElem_mem hi)
  exact ⟨actual.2.2.2.2.2.1, actual.2.2.2.2.2.2⟩

end
end Boltzmann.Molecule.RawIncidence
