module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnPreprocess
public import Boltzmann.Molecule.Cutting.Section15MaintrComponentCore

/-!
# Exact original lower closure for MAINTRDN control

Source: arXiv:2408.07818v3, Propositions 15.4 and 15.10 and the dual
Definition 15.9, pages 180--185. Every reversed-control closure stage uses
the same original distinct bonds and atoms. Only parent/child orientation
changes. The proper-state transport below is purely combinatorial and
does not construct or substitute a reversed complete molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
variable (M : RawIncidence)

/-- Every reversed upper stage is the exact original lower stage. -/
theorem section15MaintrDn_reverse_XPlusStage (orientation : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (q : ℕ) :
    M.toyReverse.section15XPlusStage (M.toyReverse_bondOrientation orientation) A q =
      M.section15XMinusStage orientation A q := by
  induction q with
  | zero => exact M.section15Reverse_XPlusZero orientation A
  | succ q ih =>
    simp only [section15XPlusStage, section15XMinusStage, ih,
      Section15TwoChildrenIn, Section15TwoParentsIn,
      M.section15Reverse_parentAtom orientation, M.section15Reverse_childAtom orientation]

/-- The central lower closure is the original `XMinus`, not a replacement
set with the same cardinality or a separately chosen orientation. -/
theorem section15MaintrDn_reverse_XPlus (orientation : M.BondOrientationWellFormed)
    (A : Finset M.Atom) :
    M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A =
      M.section15XMinus orientation A := by
  ext n
  simp only [section15XPlus, section15XMinus, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, member⟩
    exact ⟨q, (M.section15MaintrDn_reverse_XPlusStage orientation A q) ▸ member⟩
  · rintro ⟨q, member⟩
    exact ⟨q, (M.section15MaintrDn_reverse_XPlusStage orientation A q).symm ▸ member⟩

/-- Definition 11.3 uses undirected original bonds and actual current
degrees, so direction reversal preserves this same proper state. -/
theorem section15MaintrDn_reverse_proper (allC : M.IsCMolecule) (S D : Finset M.Atom) :
    M.toyReverse.ToyProper S D ↔ M.ToyProper S D := by
  simp only [ToyProper, BondAdjacent, M.toyReverse_parent, M.toyReverse_degreeIn allC, or_comm]

end
end Boltzmann.Molecule.RawIncidence
