module

public import Boltzmann.Molecule.Cutting.ToyGoodness
public import Boltzmann.Molecule.Cutting.ToyRefinementEntries
public import Boltzmann.Molecule.Cutting.ToyMainGain
public import Boltzmann.Molecule.Cutting.ToyPlusGain
public import Boltzmann.Molecule.Cutting.ToyTwoConnResult

/-!
# Good output counts for the actual toy executions

The Section 11.1 goodness simplification is the support-level predicate of
`ToyGoodness`. Theorems here derive legality at each chronological output,
then apply its pointwise goodness equivalence. The constants in (11.2),
(11.6), and (11.17) are consequently bounds for actual good `{33}` outputs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Every internal cut of every main action lies in its own chronological
surviving state, including refinements of a previously freed macro. -/
theorem ToyMainRun.refinement_subset_current
    {kind : ToyMainKind} {U D X : Finset M.Atom} {st fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun kind U D X st steps fin) (hdis : Disjoint U D)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U) :
    ∀ entry ∈ toyMainEntries steps, entry.2 ⊆ entry.1.remaining := by
  induction run with
  | nil => simp [toyMainEntries]
  | @cons st st' fin op steps step tail ih =>
      intro entry he
      change entry ∈ op.entries st.up ++ toyMainEntries steps at he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨B, _, hrem, hcut⟩ := M.toyRefinementEntries_position st.up op.refinement
          op.refinement_subset (step.refinement_pairwise hdis hf) entry he
        rw [hrem]
        exact hcut.trans (Finset.sdiff_subset_sdiff (step.atoms_subset hf) (Finset.Subset.refl B))
      · exact ih (step.focus_subset hdis hf) entry he

/-- The source goodness condition gives equality of the actual ordered main
output counters, for both model I and model I plus. -/
theorem ToyMainRun.good_count_eq
    {kind : ToyMainKind} {U D X : Finset M.Atom} {st fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun kind U D X st steps fin) (hdis : Disjoint U D)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
    {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    (hgood : M.ToyAllThirtyThreeGood layers d epsilon support) :
    M.toyUpCount (M.ToyGoodThirtyThree layers d epsilon support) (toyMainEntries steps) =
      M.toyUpCount M.PieceIsThirtyThree (toyMainEntries steps) :=
  hgood.count_eq _ (run.refinement_subset_current hdis hf)

/-- Every two-connection output lies in the surviving state recorded at its
own position; the claim includes the phase transition's empty record. -/
theorem ToyTwoConnRun.entry_subset_current
    {U D : Finset M.Atom} {st fin : ToyTwoConnState M}
    {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D st steps fin)
    (hinv : M.ToyTwoConnCarrierInvariant U D st) :
    ∀ entry ∈ steps, entry.2 ⊆ entry.1.up.remaining := by
  induction run with
  | nil => simp
  | cons step tail ih =>
      intro entry he
      rcases List.mem_cons.mp he with rfl | he
      · exact step.atoms_subset hinv
      · exact ih (step.carrierInvariant hinv) entry he

theorem ToyTwoConnRun.good_count_eq
    {U D : Finset M.Atom} {st fin : ToyTwoConnState M}
    {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D st steps fin)
    (hinv : M.ToyTwoConnCarrierInvariant U D st)
    {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    (hgood : M.ToyAllThirtyThreeGood layers d epsilon support) :
    M.toyUpCount (M.ToyGoodThirtyThree layers d epsilon support)
        (steps.map fun e => (e.1.up, e.2)) =
      M.toyUpCount M.PieceIsThirtyThree (steps.map fun e => (e.1.up, e.2)) := by
  apply hgood.count_eq
  intro entry he
  obtain ⟨e, hemem, heq⟩ := List.mem_map.mp he
  subst entry
  exact run.entry_subset_current hinv e hemem

variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
  (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
  {layers : LayerData M} {d : ℕ} {epsilon : ℝ}
  {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
  (hgood : M.ToyAllThirtyThreeGood layers d epsilon support)

include hpath hacyclic htop hbottom hgood

/-- Equation (11.2) counts good `{33}` outputs, with the source goodness
assumption stated literally rather than absorbed into the output bound. -/
theorem toy_equation1102_good
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyModelI orientation U D rho) {fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelI U D (M.toyX orientation U D) M.toyMainInitial steps fin)
    (hfin : fin.up.remaining = ∅) :
    M.toyUpCount M.PieceIsFour (toyMainEntries steps) = 1 ∧
      ((U.card : ℚ) - 1) / 5 ≤
        (M.toyUpCount (M.ToyGoodThirtyThree layers d epsilon support) (toyMainEntries steps) : ℚ) := by
  rw [run.good_count_eq hmodel.1.disjoint (by simp [toyMainInitial, initialUpState]) hgood]
  exact (M.toy_proposition1107 hpath hacyclic htop hbottom hmodel run hfin).2

/-- Equation (11.6), with the printed component penalty and good counter. -/
theorem toy_equation1106_good
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {delta : ℚ}
    (hmodel : M.ToyModelIPlus orientation U D rho delta) (hrho : 0 < rho)
    {fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelIPlus U D (M.toyX orientation U D) M.toyMainInitial steps fin)
    (hfin : fin.up.remaining = ∅) :
    M.toyUpCount M.PieceIsFour (toyMainEntries steps) ≤
        M.bondComponentNumber (M.toyX orientation U D) ∧
      (((M.toyX orientation U D).card : ℚ) - 1) / 5 -
          M.bondComponentNumber (M.toyX orientation U D) ≤
        (M.toyUpCount (M.ToyGoodThirtyThree layers d epsilon support) (toyMainEntries steps) : ℚ) := by
  rw [run.good_count_eq hmodel.1.disjoint (by simp [toyMainInitial, initialUpState]) hgood]
  exact (M.toy_proposition1114 hpath hacyclic htop hbottom hmodel hrho run hfin).2

/-- Equation (11.17), preserving the actual two-to-one charge and the
original model-III parameter `c`. -/
theorem toy_equation1117_good
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {c : ℚ}
    (hmodel : M.ToyModelIII orientation U D rho c) (hrho : 0 < rho)
    {fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D M.toyTwoConnInitial steps fin)
    (hfin : fin.up.remaining = ∅) :
    M.toyUpCount M.PieceIsFour (steps.map fun e => (e.1.up, e.2)) = 1 ∧
      ((M.toyTwoConnections orientation U D).card : ℚ) / 2 ≤
        (M.toyUpCount (M.ToyGoodThirtyThree layers d epsilon support)
          (steps.map fun e => (e.1.up, e.2)) : ℚ) ∧
      (c / 2) * (M.toyX orientation U D).card ≤
        (M.toyUpCount (M.ToyGoodThirtyThree layers d epsilon support)
          (steps.map fun e => (e.1.up, e.2)) : ℚ) := by
  rw [run.good_count_eq (M.toyTwoConn_initial_carrierInvariant U D hmodel.1.cover) hgood]
  exact (toy_proposition1122 hpath hacyclic htop hbottom hmodel hrho run hfin).2

end Boltzmann.Molecule.RawIncidence
