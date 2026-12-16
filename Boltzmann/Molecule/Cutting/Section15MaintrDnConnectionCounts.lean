module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnConnectionCountsSelect
public import Boltzmann.Molecule.Cutting.Section15MaintrConnectionCountsComponents

/-!
# Original lower-connection identities and MAINTRDN deletion budgets

Source: arXiv:2408.07818v3, dual proof of (15.8)--(15.9), page 185.
Lower connections are original edge identities joining the base to its
lower closure. Control reversal is proved to preserve exactly these
edges, including multiplicity of parallel bonds. The actual selected
union supplies the original `10^4` loss and `1000` component estimates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- Original downward bonds from the base to the original lower closure. -/
def section15LowerConnections (M : RawIncidence) (orientation : M.BondOrientationWellFormed)
    (A : Finset M.Atom) : Finset M.Edge :=
  Finset.univ.filter fun edge =>
    ∃ n ∈ M.section15XMinus orientation A, ∃ a ∈ A, M.ParentVia edge a n

/-- Actual surviving lower connections, retaining original edge identities. -/
def section15MaintrLiveLowerConnections (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A S : Finset M.Atom) : Finset M.Edge :=
  (M.toyLiveCrossBonds orientation A (M.section15XMinus orientation A) S).image Subtype.val

/-- The reversed control sees exactly the original lower connection set. -/
theorem section15MaintrDn_reverse_connections (orientation : M.BondOrientationWellFormed)
    (A : Finset M.Atom) :
    M.toyReverse.section15UpperConnections (M.toyReverse_bondOrientation orientation) A =
      M.section15LowerConnections orientation A := by
  ext e
  simp only [section15UpperConnections, section15LowerConnections,
    M.section15MaintrDn_reverse_XPlus orientation A, M.toyReverse_parentVia]

/-- Reversal preserves the same literal surviving bond identities. -/
theorem section15MaintrDn_reverse_live_bonds (orientation : M.BondOrientationWellFormed)
    (A S : Finset M.Atom) :
    M.toyReverse.toyLiveCrossBonds (M.toyReverse_bondOrientation orientation)
      (M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A) A S =
      M.toyLiveCrossBonds orientation A (M.section15XMinus orientation A) S := by
  ext e
  simp only [mem_toyLiveCrossBonds, mem_toyCrossBonds,
    M.section15MaintrDn_reverse_XPlus orientation A, M.section15Reverse_parentAtom orientation,
    M.section15Reverse_childAtom orientation]
  tauto

theorem section15MaintrDn_reverse_live_connections (orientation : M.BondOrientationWellFormed)
    (A S : Finset M.Atom) :
    M.toyReverse.section15MaintrLiveUpperConnections (M.toyReverse_bondOrientation orientation) A S =
      M.section15MaintrLiveLowerConnections orientation A S := by
  unfold section15MaintrLiveUpperConnections section15MaintrLiveLowerConnections
  rw [M.section15MaintrDn_reverse_live_bonds orientation A S]

/-- Original port capacities give at most two lost lower bonds per removed atom. -/
theorem section15Maintr_lower_connection_loss (orientation : M.BondOrientationWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (A C : Finset M.Atom) :
    (M.section15LowerConnections orientation A).card ≤
      (M.section15MaintrLiveLowerConnections orientation A (Finset.univ \ C)).card + 2 * C.card := by
  have bound := M.toyReverse.section15Maintr_upper_connection_loss
    (M.toyReverse_bondOrientation orientation) (M.toyReverse_twoTopPorts bottom)
    (M.toyReverse_twoBottomPorts top) A C
  rw [M.section15MaintrDn_reverse_connections orientation A,
    M.section15MaintrDn_reverse_live_connections orientation A] at bound
  exact bound

end
end Boltzmann.Molecule.RawIncidence
namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)
  (A : Finset data.incidence.Atom) (noTwo : data.incidence.NoTwoOvSegments)
  (extraMarks : Finset data.incidence.Atom)

/-- The actual componentwise saved state has lost at most the displayed
twice-cardinality budget of original seed, cleanup and selected atoms. -/
theorem section15MaintrDnConnectionCounts_remaining :
    let chosen := section15MaintrComponentSelectedUnion wf.linePathWellFormed allC
      (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).entries
    ((data.incidence.section15LowerConnections orientation A).card : ℤ) -
      2 * (((data.incidence.section15XMinusZero orientation A).card : ℤ) +
        (data.incidence.section15MaintrDnPreprocessZ0 orientation A).card + chosen.card) ≤
      (data.incidence.section15MaintrLiveLowerConnections orientation A
        (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining).card := by
  dsimp only
  let M := data.incidence
  let chosen := section15MaintrComponentSelectedUnion wf.linePathWellFormed allC
    (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).entries
  let removed := (M.section15XMinusZero orientation A ∪ M.section15MaintrDnPreprocessZ0 orientation A) ∪ chosen
  have state : (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining =
      Finset.univ \ removed := by
    rw [data.section15MaintrDnComponentStage_remaining, M.section15MaintrDnPreprocess_remaining]
    ext n
    simp only [removed, Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [state]
  have count := M.section15Maintr_lower_connection_loss orientation wf.atomsHaveTwoTopPorts
    wf.atomsHaveTwoBottomPorts A removed
  have first := Finset.card_union_le
    (M.section15XMinusZero orientation A ∪ M.section15MaintrDnPreprocessZ0 orientation A) chosen
  have second := Finset.card_union_le (M.section15XMinusZero orientation A) (M.section15MaintrDnPreprocessZ0 orientation A)
  dsimp only [removed, chosen, M] at count first second ⊢
  omega

/-- The original relaxed `10^4` remaining-connection estimate. Every
input bound concerns the same executed preprocessing/componentwise prefix. -/
theorem section15MaintrDnConnectionCounts_remaining_ten_thousand
    (full : data.incidence.IsFull) (w : data.incidence.Section15TransversalWitness A) :
    ((data.incidence.section15LowerConnections orientation A).card : ℤ) -
      10 ^ 4 * (data.incidence.recollisionNumber orientation A + (extraMarks.card : ℤ) +
        (data.incidence.section15XMinusZero orientation A).card) ≤
      (data.incidence.section15MaintrLiveLowerConnections orientation A
        (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining).card := by
  have exactBound := data.section15MaintrDnConnectionCounts_remaining wf allC orientation A noTwo extraMarks
  have selected := data.section15MaintrDnComponentCounts_selected_le_two_hundred wf allC orientation A noTwo extraMarks full w
  have cleanup := data.incidence.section15MaintrDnPreprocessZ0_card_le orientation A wf.linePathWellFormed
    wf.parentAcyclic allC full wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts w
  have rank := data.incidence.recollisionNumber_nonneg orientation A
  norm_num at selected ⊢
  omega

end
end Boltzmann.Molecule.MoleculeData
