module

public import Boltzmann.Molecule.Cutting.ToyThreeCompAggregate

/-!
# Section 11, equation (11.12): exact source lower bound

Locked source: arXiv:2408.07818v3, printed page 117.
The displayed maximum and constants are retained exactly. An aggregate
original-atom census proves a slightly stronger internal component bound;
no per-piece uniqueness assertion is extracted from a sum identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- The actual trace through `B` produces at least one `{33}`, and the
aggregate atom census gives the stronger internal bound `λ ≤ 2N + 4`. -/
theorem ToyUpRun.threeComp_charge_bounds (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    {S A : Finset M.Atom} (hAbottom : M.ToyNoBottomIn S A)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdegree : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (htwo : (A ∩ M.toyDegreeThreeAtoms S).card = 2)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) (hinv : M.UpInvariant st) (hmono : M.MonoProperty st)
    (hstart : st.remaining = S) (hfin : fin.remaining = S \ M.toyThreeClosure S A)
    (hfocus : ∀ entry ∈ steps, entry.1.focus ⊆ A) :
    1 ≤ M.toyUpCount M.PieceIsThirtyThree steps ∧
      (M.toyThreeAdjacentComponents S A).card ≤
        2 * M.toyUpCount M.PieceIsThirtyThree steps + 4 := by
  have hfinalSubset : fin.remaining ⊆ S := by rw [hfin]; exact Finset.sdiff_subset
  have hfinalEmpty : fin.remaining ∩ A = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hnR, hnA⟩ := Finset.mem_inter.mp hn
    rw [hfin] at hnR
    exact (Finset.mem_sdiff.mp hnR).2 (M.toyThreeClosure_contains S A hnA)
  have hpos := hrun.two_mark_sweep_has_thirtyThree M hpath hacyclic hC htop hbottom h104
    hconn hAbottom.1 hAconn hdegree htwo hinv hmono hstart hfinalSubset hfinalEmpty hfocus
  have hremote := hrun.threeComp_remote_attachment_bound M hpath hacyclic hC htop hbottom h104
    hconn hAbottom.1 hforest hAconn hdegree htwo hinv hmono hstart hfin hfocus
  have hcharge := M.toyThreeAdjacentComponents_card_le_marks_add_twice_remote hpath htop hAbottom
  rw [htwo] at hcharge
  exact ⟨hpos, by omega⟩

/-- **Equation (11.12).** The exact printed maximum and constants, proved
for the actual recorded region sweep and degree-two cleanup. -/
theorem ToyUpRun.toy_equation1112 (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    {S A : Finset M.Atom} (hAbottom : M.ToyNoBottomIn S A)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdegree : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (htwo : (A ∩ M.toyDegreeThreeAtoms S).card = 2)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) (hinv : M.UpInvariant st) (hmono : M.MonoProperty st)
    (hstart : st.remaining = S) (hfin : fin.remaining = S \ M.toyThreeClosure S A)
    (hfocus : ∀ entry ∈ steps, entry.1.focus ⊆ A) :
    max (1 : ℚ) ((((M.toyThreeAdjacentComponents S A).card : ℚ) - 6) / 2) ≤
      (M.toyUpCount M.PieceIsThirtyThree steps : ℚ) := by
  obtain ⟨hpositive, hcomponents⟩ := hrun.threeComp_charge_bounds M hpath hacyclic hC
    htop hbottom h104 hconn hAbottom hforest hAconn hdegree htwo hinv hmono hstart hfin hfocus
  apply max_le
  · exact_mod_cast hpositive
  · have h : ((M.toyThreeAdjacentComponents S A).card : ℚ) ≤
        2 * (M.toyUpCount M.PieceIsThirtyThree steps : ℚ) + 4 := by exact_mod_cast hcomponents
    linarith

end Boltzmann.Molecule.RawIncidence
