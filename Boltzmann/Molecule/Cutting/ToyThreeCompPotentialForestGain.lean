module

public import Boltzmann.Molecule.Cutting.ToyThreeCompPotentialForestMarks

/-!
# Model II: the potential gain for a loop on an arbitrary forest

Untouched source components cancel. The actual retained boundary atoms
determine the remaining component difference, and the same original-atom
census pays for the potential decrease in the recorded closure sweep.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Equation (11.13) after cancelling untouched components of a forest. -/
theorem toy_equation1113_forest (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hA : A.Nonempty) (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hsource : ∀ c : M.BondComponent S,
      2 ≤ (M.toyBondComponentAtoms S c ∩ M.toyDegreeThreeAtoms S).card) :
    (M.bondComponentNumber S : ℤ) -
      M.bondComponentNumber (M.toyThreeRetainedAtoms (S \ M.toyThreeClosure S A)) =
      1 - (M.toyThreeRetainedAtoms (S \ M.toyThreeClosure S A) ∩
        M.toyBoundaryAtoms S (M.toyThreeClosure S A)).card :=
  M.toy_forest_component_difference_retained (M.toyThreeClosure_subset hAS)
    (hA.mono (M.toyThreeClosure_contains S A)) hforest
    (M.toyThreeClosure_preconnected hA hAconn) _
    (M.toy_untouched_components_retained hpath hC S _ hsource)

/-- The structural potential bound (11.15) on the entire current forest. -/
theorem toy_equation1115_potential_forest (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hA : A.Nonempty) (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (hsource : ∀ c : M.BondComponent S,
      2 ≤ (M.toyBondComponentAtoms S c ∩ M.toyDegreeThreeAtoms S).card) :
    M.toyComponentPotential S -
      M.toyComponentPotential (M.toyThreeRetainedAtoms (S \ M.toyThreeClosure S A)) ≤
      (1 : ℚ) / 5 + ((M.toyThreeAdjacentComponents S A).card : ℚ) / 10 := by
  have hcomp := M.toy_equation1113_forest hpath hC hAS hforest hA hAconn hsource
  have hthree := M.toy_equation1114_forest hpath hacyclic hC h104 hAS hforest hA hAconn hdeg hsource
  have hc : (M.bondComponentNumber S : ℚ) -
      M.bondComponentNumber (M.toyThreeRetainedAtoms (S \ M.toyThreeClosure S A)) =
      1 - (M.toyThreeRetainedAtoms (S \ M.toyThreeClosure S A) ∩
        M.toyBoundaryAtoms S (M.toyThreeClosure S A)).card := by exact_mod_cast hcomp
  have ht : (M.bondComponentNumber (M.toyDegreeThreeAtoms S) : ℚ) -
      M.bondComponentNumber (M.toyDegreeThreeAtoms
        (M.toyThreeRetainedAtoms (S \ M.toyThreeClosure S A))) ≤
      (M.toyThreeAdjacentComponents S A).card +
        2 * (M.toyThreeRetainedAtoms (S \ M.toyThreeClosure S A) ∩
          M.toyBoundaryAtoms S (M.toyThreeClosure S A)).card := by exact_mod_cast hthree
  unfold toyComponentPotential
  linarith

/-- **Equations (11.11) and (11.15), for every forest loop.** All counts
refer to the actual UP trace through the exact closure `B`. -/
theorem ToyUpRun.toy_equation1111_forest (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hovconn : M.IsOvConnected Finset.univ)
    {S A : Finset M.Atom} (hAbottom : M.ToyNoBottomIn S A)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdegree : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (hsource : ∀ c : M.BondComponent S,
      2 ≤ (M.toyBondComponentAtoms S c ∩ M.toyDegreeThreeAtoms S).card)
    (htwo : (A ∩ M.toyDegreeThreeAtoms S).card = 2)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) (hinv : M.UpInvariant st) (hmono : M.MonoProperty st)
    (hstart : st.remaining = S) (hfin : fin.remaining = S \ M.toyThreeClosure S A)
    (hfocus : ∀ entry ∈ steps, entry.1.focus ⊆ A) :
    M.toyComponentPotential S -
      M.toyComponentPotential (M.toyThreeRetainedAtoms (S \ M.toyThreeClosure S A)) ≤
      (M.toyUpCount M.PieceIsThirtyThree steps : ℚ) := by
  have hA : A.Nonempty := by
    obtain ⟨n, hn⟩ := Finset.card_pos.mp (show 0 < (A ∩ M.toyDegreeThreeAtoms S).card by omega)
    exact ⟨n, (Finset.mem_inter.mp hn).1⟩
  exact (M.toy_equation1115_potential_forest hpath hacyclic hC h104 hAbottom.1 hforest hA hAconn hdegree hsource).trans
    ((toy_equation1115_numeric _).trans
      (hrun.toy_equation1112 M hpath hacyclic hC htop hbottom h104 hovconn hAbottom hforest
        hAconn hdegree htwo hinv hmono hstart hfin hfocus))

end Boltzmann.Molecule.RawIncidence
