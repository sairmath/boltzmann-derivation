module

public import Boltzmann.HardSphere.Equation587OriginalCoherentRigidity
public import Boltzmann.HardSphere.Equation571InitialForestUniqueness

/-!
# Faithfulness of the original dependent class/subset/forest choices

For one fixed family of sections of the original Definition-5.11 classes,
the actual pieces and boundary readers determine the ENTIRE original source
choice. Coherent piece maps therefore imply literal source equality. This
uses rooted rigidity and uniqueness of the original realizing leaf forest;
no quotient by the forward glued map is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalSourceFaithfulness
open Classical Boltzmann.Molecule
open Equation587OriginalClassSections Equation587OriginalRecursiveChoices
open Equation587OriginalRecursiveRealization Equation587OriginalCoherentRigidity
noncomputable section

variable {parameters : Proposition325Parameters} (selectors : Sections parameters)

private theorem tree_eq_of_readers (layer : ℕ) (positive : 1 ≤ layer)
    {roots : Finset ℕ} (first second : Tree selectors layer roots)
    (firstGood : RealizesFirst selectors first) (secondGood : RealizesFirst selectors second)
    (rootEq : ∀ index, rootsAt selectors first index = rootsAt selectors second index)
    (pieceEq : ∀ piece, pieceAt selectors first piece = pieceAt selectors second piece) :
    first = second := by
  induction layer generalizing roots with
  | zero => omega
  | succ layer ih =>
    rcases first with ⟨firstChoice, firstTail⟩
    rcases second with ⟨secondChoice, secondTail⟩
    let selector := selectors (layer + 1) roots
    let top : PositiveCumulantLayerIndex (layer + 1) :=
      ⟨layer + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
    have selectedEq : (selector.choose firstChoice.1).1 = (selector.choose secondChoice.1).1 := by
      simpa only [pieceAt, top, dite_eq_right (Nat.not_succ_le_self layer)] using pieceEq top
    have classEq : firstChoice.1 = secondChoice.1 :=
      (selector.class_choose firstChoice.1).symm.trans
        ((congrArg (definition511FAtRootClass (layerCaps parameters (layer + 1))
          (layer + 1) roots) (Subtype.ext selectedEq)).trans
            (selector.class_choose secondChoice.1))
    have lowerEq : (choiceLiteralEquiv selector firstChoice).2.1 =
        (choiceLiteralEquiv selector secondChoice).2.1 := by
      have read := rootEq ⟨layer, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩⟩
      simp only [rootsAt, dite_eq_left (le_refl layer)] at read
      exact (rootsAt_terminal selectors firstTail).symm.trans
        (read.trans (rootsAt_terminal selectors secondTail))
    have upperEq : firstChoice = secondChoice := by
      apply (choiceLiteralEquiv selector).injective
      refine Sigma.ext classEq ?_
      cases firstChoice with
      | mk firstClass firstSelected =>
        cases secondChoice with
        | mk secondClass secondSelected =>
          dsimp at classEq
          subst secondClass
          exact heq_of_eq (Subtype.ext lowerEq)
    subst secondChoice
    have tails : firstTail = secondTail := by
      cases layer with
      | zero =>
        exact Equation571InitialForestSummand.eq_of_realizes
          (selector.choose firstChoice.1).1 firstTail secondTail firstGood secondGood
      | succ layer =>
        apply ih (by omega) firstTail secondTail firstGood secondGood
        · intro index
          have bound := (Finset.mem_Icc.mp index.2).2
          have read := rootEq ⟨index.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩⟩
          simpa only [rootsAt, dite_eq_left bound] using read
        · intro piece
          have bounds := Finset.mem_Icc.mp piece.2
          have read := pieceEq ⟨piece.1, Finset.mem_Icc.mpr ⟨bounds.1, by omega⟩⟩
          simpa only [pieceAt, dite_eq_left bounds.2] using read
    cases tails
    rfl

variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Actual piece and boundary equality determines every original class,
every selected previous-line subset, and the unique realizing leaf forest. -/
theorem sourceChoice_eq_of_readers (first second : SourceChoice selectors ell.1 H)
    (rootEq : ∀ index, (sequence selectors first).roots index = (sequence selectors second).roots index)
    (pieceEq : ∀ piece, ((sequence selectors first).pieces piece).1 =
      ((sequence selectors second).pieces piece).1) : first = second :=
  Subtype.ext (tree_eq_of_readers selectors ell.1 (Finset.mem_Icc.mp ell.2).1
    first.1 second.1 first.2 second.2 rootEq pieceEq)

/-- Coherent original source choices from the SAME actual representative
sections are literally equal. All intermediate names and subset choices
are recovered, rather than discarded by a new source quotient. -/
theorem sourceChoice_eq_of_coherent (first second : SourceChoice selectors ell.1 H)
    (iso : Section5Equation588.CoherentIso (sequence selectors first) (sequence selectors second)) :
    first = second :=
  sourceChoice_eq_of_readers selectors first second
    (coherent_roots_eq selectors first second iso) (coherent_piece_eq selectors first second iso)

end
end Boltzmann.HardSphere.Equation587OriginalSourceFaithfulness
