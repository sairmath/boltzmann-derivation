module

public import Boltzmann.Molecule.Cutting.ToyThreeCompPotentialCarriers
public import Boltzmann.Molecule.Cutting.ToyThreeCompEquation
public import Mathlib.Tactic.Linarith

/-!
# Model II: equations (11.13)--(11.15)

The original marked components removed by the closure and the actual
boundary atoms retained after cleanup determine both component differences.
The finite insertion estimate is applied to the literal final marked carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The boundary/component bijection restricts to any specified family of
complement components. This counts actual retained boundary atoms. -/
theorem toy_retained_boundary_card (M : RawIncidence)
    {S B : Finset M.Atom} (hBS : B ⊆ S) (hB : B.Nonempty)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hBconn : (M.bondSimpleGraph B).Preconnected)
    (hconn : (M.bondSimpleGraph S).Preconnected)
    (C : Finset (M.BondComponent (S \ B))) :
    (M.toySelectedComponentAtoms (S \ B) C ∩ M.toyBoundaryAtoms S B).card = C.card := by
  apply Finset.card_bij (fun q hq => M.toyBoundaryComponent S B
    ⟨q, (Finset.mem_inter.mp hq).2⟩)
  · intro q hq
    exact (M.mem_toySelectedComponentAtoms (S \ B) C
      ⟨q, (Finset.mem_filter.mp (Finset.mem_inter.mp hq).2).1⟩).mp (Finset.mem_inter.mp hq).1
  · intro q hq r hr heq
    have h := M.toyBoundaryComponent_injective hBS hforest hBconn heq
    exact congrArg Subtype.val h
  · intro c hc
    obtain ⟨q, hqc⟩ := M.toyBoundaryComponent_surjective hBS hB hconn c
    have hqc' : M.atomBondComponent (S \ B) ⟨q.1, (Finset.mem_filter.mp q.2).1⟩ = c := hqc
    have hqC : q.1 ∈ M.toySelectedComponentAtoms (S \ B) C :=
      (M.mem_toySelectedComponentAtoms (S \ B) C
        ⟨q.1, (Finset.mem_filter.mp q.2).1⟩).mpr (hqc'.symm ▸ hc)
    exact ⟨q.1, Finset.mem_inter.mpr ⟨hqC, q.2⟩, hqc⟩

/-- **Equation (11.13).** Here `μ` is exactly the family retained after
one-mark cleanup, rather than the number before that cleanup. -/
theorem toy_equation1113 (M : RawIncidence)
    {S A : Finset M.Atom} (hS : S.Nonempty)
    (hconn : (M.bondSimpleGraph S).Preconnected) :
    (M.bondComponentNumber S : ℤ) -
      M.bondComponentNumber (M.toyThreeRetainedAtoms (S \ M.toyThreeClosure S A)) =
      1 - (M.toyThreeRetainedComponents (S \ M.toyThreeClosure S A)).card :=
  M.toy_component_difference_retaining_components hS hconn _

/-- **Equation (11.14).** The decrease in marked-component count is at
most the removed old components plus twice the actual retained components. -/
theorem toy_equation1114 (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hconn : (M.bondSimpleGraph S).Preconnected)
    (hA : A.Nonempty) (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4) :
    (M.bondComponentNumber (M.toyDegreeThreeAtoms S) : ℤ) -
      M.bondComponentNumber (M.toyDegreeThreeAtoms
        (M.toyThreeRetainedAtoms (S \ M.toyThreeClosure S A))) ≤
      (M.toyThreeAdjacentComponents S A).card +
        2 * (M.toyThreeRetainedComponents (S \ M.toyThreeClosure S A)).card := by
  let B := M.toyThreeClosure S A
  let R := S \ B
  let T := M.toyThreeRetainedAtoms R
  let Q := T ∩ M.toyBoundaryAtoms S B
  let O := M.toyDegreeThreeAtoms S \ B
  have hnew : M.toyDegreeThreeAtoms T = O ∪ Q :=
    M.toyThreeClosure_retained_three_carrier hpath hacyclic hC h104 hAS hforest hconn hA hAconn hdeg
  have hOT : O ⊆ T :=
    M.toyThreeClosure_old_marks_retained hpath hacyclic hC h104 hAS hforest hconn hA hAconn hdeg
  have hQT : Q ⊆ T := Finset.inter_subset_left
  have hdegree : ∀ q ∈ Q, M.degreeIn T q = 3 := by
    intro q hq
    have hmark : q ∈ M.toyDegreeThreeAtoms T := hnew.symm ▸ Finset.mem_union_right O hq
    exact ((M.mem_toyDegreeThreeAtoms T q).mp hmark).2
  have hdrop := M.toy_degreeThree_union_component_drop hpath hacyclic hC hOT hQT hdegree
  rw [← hnew] at hdrop
  have hQcard : Q.card = (M.toyThreeRetainedComponents R).card :=
    M.toy_retained_boundary_card (M.toyThreeClosure_subset hAS)
      (hA.mono (M.toyThreeClosure_contains S A)) hforest
      (M.toyThreeClosure_preconnected hA hAconn) hconn _
  rw [hQcard] at hdrop
  have hpartition := M.toyThreeClosure_old_component_partition S A
  change M.bondComponentNumber (M.toyDegreeThreeAtoms S) =
    (M.toyThreeAdjacentComponents S A).card + M.bondComponentNumber O at hpartition
  change (M.bondComponentNumber (M.toyDegreeThreeAtoms S) : ℤ) -
    M.bondComponentNumber (M.toyDegreeThreeAtoms T) ≤
    (M.toyThreeAdjacentComponents S A).card + 2 * (M.toyThreeRetainedComponents R).card
  omega

/-- The middle numerical comparison in (11.15), with its exact constants. -/
theorem toy_equation1115_numeric (lambda : ℕ) :
    (1 : ℚ) / 5 + (lambda : ℚ) / 10 ≤ max (1 : ℚ) (((lambda : ℚ) - 6) / 2) := by
  by_cases h : lambda ≤ 8
  · have hq : (lambda : ℚ) ≤ 8 := by exact_mod_cast h
    exact le_trans (by linarith) (le_max_left _ _)
  · have hq : (8 : ℚ) ≤ lambda := by exact_mod_cast (show 8 ≤ lambda by omega)
    exact le_trans (by linarith) (le_max_right _ _)

/-- **Equation (11.15), structural part.** Both component contributions
refer to the literal retained carrier produced by one-mark cleanup. -/
theorem toy_equation1115_potential (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hconn : (M.bondSimpleGraph S).Preconnected)
    (hA : A.Nonempty) (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdeg : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4) :
    M.toyComponentPotential S -
      M.toyComponentPotential (M.toyThreeRetainedAtoms (S \ M.toyThreeClosure S A)) ≤
      (1 : ℚ) / 5 + ((M.toyThreeAdjacentComponents S A).card : ℚ) / 10 := by
  have hcomp := M.toy_equation1113 (A := A) (hA.mono hAS) hconn
  have hthree := M.toy_equation1114 hpath hacyclic hC h104 hAS hforest hconn hA hAconn hdeg
  have hc : (M.bondComponentNumber S : ℚ) -
      M.bondComponentNumber (M.toyThreeRetainedAtoms (S \ M.toyThreeClosure S A)) =
      1 - (M.toyThreeRetainedComponents (S \ M.toyThreeClosure S A)).card := by exact_mod_cast hcomp
  have ht : (M.bondComponentNumber (M.toyDegreeThreeAtoms S) : ℚ) -
      M.bondComponentNumber (M.toyDegreeThreeAtoms
        (M.toyThreeRetainedAtoms (S \ M.toyThreeClosure S A))) ≤
      (M.toyThreeAdjacentComponents S A).card +
        2 * (M.toyThreeRetainedComponents (S \ M.toyThreeClosure S A)).card := by exact_mod_cast hthree
  unfold toyComponentPotential
  linarith

/-- **Equations (11.11) and (11.15).** The potential drop through the
actual retained carrier is paid for by the actual UP cuts through the closure.
Any subsequent one-mark cleanup cuts only add to the output count. -/
theorem ToyUpRun.toy_equation1111 (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hovconn : M.IsOvConnected Finset.univ)
    {S A : Finset M.Atom} (hAbottom : M.ToyNoBottomIn S A)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hconn : (M.bondSimpleGraph S).Preconnected)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdegree : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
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
  exact (M.toy_equation1115_potential hpath hacyclic hC h104 hAbottom.1 hforest hconn hA hAconn hdegree).trans
    ((toy_equation1115_numeric _).trans
      (hrun.toy_equation1112 M hpath hacyclic hC htop hbottom h104 hovconn hAbottom hforest
        hAconn hdegree htwo hinv hmono hstart hfin hfocus))

end Boltzmann.Molecule.RawIncidence
