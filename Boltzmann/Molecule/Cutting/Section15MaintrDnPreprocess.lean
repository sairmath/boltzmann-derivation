module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnCoreActual
public import Boltzmann.Molecule.Cutting.Section15MaintrPreprocessBoundary
public import Boltzmann.Molecule.Cutting.Section15MaintrPreprocessRank
public import Boltzmann.Molecule.Cutting.Section15TransUpCounts

/-!
# Actual MAINTRDN preprocessing with the original lower two-connection set

Source: arXiv:2408.07818v3, Definition 15.9 Option 2(1) and its stated
dual, page 184. Reversed incidence is used only to choose the literal
degree-two cleanup after the ORIGINAL `XMinusZero`. The complete-molecule
cut sequence, fixed state maps, source readers and atom layers are all
constructed on the original data. No reversed output molecule is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable (M : RawIncidence) (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)

/-- The literal reversed-control degree-two cleanup, on unchanged original atoms. -/
def section15MaintrDnPreprocess : List M.Atom × Finset M.Atom :=
  M.toyReverse.section15MaintrPreprocess (M.toyReverse_bondOrientation orientation) A

/-- Original base atoms actually removed in the dual degree-two cleanup. -/
def section15MaintrDnPreprocessZ0 : Finset M.Atom :=
  (M.section15MaintrDnPreprocess orientation A).1.toFinset

/-- The actual chronological singleton cut list starts with the original
lower two-connection set; the cleanup list is not reversed in time. -/
def section15MaintrDnPreprocessCuts : List M.Atom :=
  (M.section15XMinusZero orientation A).toList ++ (M.section15MaintrDnPreprocess orientation A).1

theorem section15MaintrDnPreprocessCuts_reverse :
    M.section15MaintrDnPreprocessCuts orientation A =
      M.toyReverse.section15MaintrPreprocessCuts (M.toyReverse_bondOrientation orientation) A := by
  rw [section15MaintrDnPreprocessCuts, section15MaintrPreprocessCuts,
    M.section15Reverse_XPlusZero orientation A]
  rfl

/-- Exact remaining original carrier after the actual lower seed and cleanup cuts. -/
theorem section15MaintrDnPreprocess_remaining :
    (M.section15MaintrDnPreprocess orientation A).2 =
      Finset.univ \ (M.section15XMinusZero orientation A ∪ M.section15MaintrDnPreprocessZ0 orientation A) := by
  have result := M.toyReverse.section15MaintrPreprocess_remaining (M.toyReverse_bondOrientation orientation) A
  rw [M.section15Reverse_XPlusZero orientation A] at result
  exact result

/-- The original unreversed actual singleton actions have the exact
surviving carrier of the chosen dual control cleanup. -/
theorem section15MaintrDnPreprocessCuts_remaining :
    ((M.section15MaintrDnPreprocessCuts orientation A).map (ToyMainAction.upperSingle (M := M))).foldl
      (fun S op => S \ op.atoms) Finset.univ = (M.section15MaintrDnPreprocess orientation A).2 := by
  have result := M.toyReverse.section15MaintrPreprocessCuts_remaining
    (M.toyReverse_bondOrientation orientation) A
  rw [List.foldl_map] at result
  rw [List.foldl_map, M.section15MaintrDnPreprocessCuts_reverse orientation A]
  exact result

/-- The dual source boundary invariant is proved in the original current
port form, not assumed from a reversed complete molecule. -/
theorem section15MaintrDnPreprocess_noTop
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (full : M.IsFull) (top : M.AtomsHaveTwoTopPorts)
    (w : M.Section15TransversalWitness A) :
    M.NoCTopFixedEndIn (M.section15MaintrDnPreprocess orientation A).2
      (A ∩ (M.section15MaintrDnPreprocess orientation A).2) := by
  have result := M.toyReverse.section15MaintrPreprocess_noBottom
    (M.toyReverse_linePath path) (M.toyReverse_parentAcyclic acyclic) allC full
    (M.toyReverse_twoBottomPorts top) (M.toyReverse_bondOrientation orientation) w.toyReverse
  exact (M.toyReverse_noCBottomFixedEndIn allC _ _).mp result

/-- Literal pre-SELECT2 original-current degrees in the dual source. -/
theorem section15MaintrDnPreprocess_degrees
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (full : M.IsFull) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (w : M.Section15TransversalWitness A) {n : M.Atom}
    (member : n ∈ A ∩ (M.section15MaintrDnPreprocess orientation A).2) :
    M.degreeIn (M.section15MaintrDnPreprocess orientation A).2 n = 3 ∨
      M.degreeIn (M.section15MaintrDnPreprocess orientation A).2 n = 4 := by
  have result := M.toyReverse.section15MaintrPreprocess_degrees
    (M.toyReverse_linePath path) (M.toyReverse_parentAcyclic acyclic) allC full
    (M.toyReverse_twoTopPorts bottom) (M.toyReverse_twoBottomPorts top)
    (M.toyReverse_bondOrientation orientation) w.toyReverse member
  simpa only [section15MaintrDnPreprocess, M.toyReverse_degreeIn allC] using result

/-- The dual printed cleanup bound keeps the exact original `XMinusZero`
and original integer multigraph rank. -/
theorem section15MaintrDnPreprocessZ0_card_le
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (full : M.IsFull) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (w : M.Section15TransversalWitness A) :
    ((M.section15MaintrDnPreprocessZ0 orientation A).card : ℤ) ≤
      M.recollisionNumber orientation A + 2 * ((M.section15XMinusZero orientation A).card : ℤ) := by
  have result := M.toyReverse.section15MaintrPreprocessZ0_card_le
    (M.toyReverse_linePath path) (M.toyReverse_parentAcyclic acyclic) allC full
    (M.toyReverse_twoTopPorts bottom) (M.toyReverse_twoBottomPorts top)
    (M.toyReverse_bondOrientation orientation) w.toyReverse
  rw [M.section15Reverse_XPlusZero orientation A, section15Reverse_recollisionNumber orientation A] at result
  exact result

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed) (A : Finset data.incidence.Atom)

/-- Execute the dual source preprocessing on the ORIGINAL molecule.
Every selected atom is cut free; the next input is its saved fixed output. -/
def section15MaintrDnPreprocessExecution : data.incidence.ToyCutMainResult
    (data.incidence.section15MaintrDnPreprocess orientation A).2 :=
  data.incidence.section15MaintrDnPreprocessCuts_remaining orientation A ▸
    data.incidence.toyCutMainActions allC Finset.univ data wf data.incidence.toyCutInitialStateMap
      ((data.incidence.section15MaintrDnPreprocessCuts orientation A).map ToyMainAction.upperSingle)

/-- The original-coordinate reader follows those exact actual fixed
outputs from the identity, with original layer and port identities proved. -/
def section15MaintrDnPreprocessReader (d : ℕ) :
    let result := data.section15MaintrDnPreprocessExecution wf allC orientation A
    data.incidence.Section15MaintrWeakReader data.layers d
      (data.incidence.section15MaintrDnPreprocess orientation A).2 result.remainder result.stateMap :=
  Section15MaintrWeakReader.transport
    (data.incidence.section15MaintrDnPreprocessCuts_remaining orientation A) _
    ((data.section15MaintrWeakInitialReader d).mainActions allC wf
      ((data.incidence.section15MaintrDnPreprocessCuts orientation A).map ToyMainAction.upperSingle))

private theorem final_cast {M : RawIncidence} {S T : Finset M.Atom}
    (equal : S = T) (result : M.ToyCutMainResult S) :
    (equal ▸ result).remainder = result.remainder := by
  subst T
  rfl

/-- Structural NoTwo holds on the genuine saved dual preprocessing state. -/
theorem section15MaintrDnPreprocessExecution_noTwo (noTwo : data.incidence.NoTwoOvSegments) :
    (data.section15MaintrDnPreprocessExecution wf allC orientation A).remainder.incidence.NoTwoOvSegments := by
  unfold section15MaintrDnPreprocessExecution
  rw [final_cast]
  exact (data.incidence.section15CutMainActions_noTwo allC Finset.univ data wf
    data.incidence.toyCutInitialStateMap _ noTwo).2

/-- Original actual starting state for the dual componentwise SELECT2/UP stage. -/
def section15MaintrDnComponentInitialState (noTwo : data.incidence.NoTwoOvSegments) :
    data.incidence.Section15MaintrComponentState :=
  let result := data.section15MaintrDnPreprocessExecution wf allC orientation A
  { remaining := (data.incidence.section15MaintrDnPreprocess orientation A).2
    data := result.remainder
    wellFormed := result.remainderWellFormed
    stateMap := result.stateMap
    noTwo := data.section15MaintrDnPreprocessExecution_noTwo wf allC orientation A noTwo }

end
end Boltzmann.Molecule.MoleculeData
