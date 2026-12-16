module

public import Boltzmann.HardSphere.Equation587OriginalRecursiveChoices

/-!
# Original representative sections through an actual regular sequence

Choose the supplied actual representative at its existing quotient class,
and the ordinary quotient section elsewhere. A sequence has only one
piece at each positive layer, so these choices extend to a section family
on ALL original classes and root sets, with no domain restriction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalSequenceSections
open Classical Boltzmann.Molecule
open Equation587OriginalClassSections Equation587OriginalRecursiveChoices
noncomputable section

/-- A section of the original class map passing through one specified
actual representative. All other original classes remain present. -/
def throughRepresentative {caps : Definition57Parameters} {layer : ℕ} {roots : Finset ℕ}
    (representative : Definition57ExactFAtRoot caps layer roots) :
    RepresentativeSection caps layer roots where
  choose := Function.update (outSection caps layer roots).choose
    (definition511FAtRootClass caps layer roots representative) representative
  class_choose c := by
    by_cases same : c = definition511FAtRootClass caps layer roots representative
    · subst c
      rw [Function.update_self]
    · rw [Function.update_of_ne same]
      exact (outSection caps layer roots).class_choose c

/-- The selected original class returns the actual supplied representative. -/
theorem throughRepresentative_choose {caps : Definition57Parameters} {layer : ℕ} {roots : Finset ℕ}
    (representative : Definition57ExactFAtRoot caps layer roots) :
    (throughRepresentative representative).choose
      (definition511FAtRootClass caps layer roots representative) = representative :=
  Function.update_self _ _ _

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (source : Equation587ExactRegularRepresentativeSequence parameters ell H)

/-- A complete original section family selecting every actual sequence
piece at its own layer and current root set. This introduces no new class. -/
def sequenceSections : Sections parameters := fun layer roots =>
  if bounded : layer ∈ Finset.Icc 1 ell.1 then
    let piece : PositiveCumulantLayerIndex ell.1 := ⟨layer, bounded⟩
    if same : source.roots (equation587CurrentRootIndex piece) = roots then
      throughRepresentative (same ▸ source.pieces piece)
    else outSection (layerCaps parameters layer) layer roots
  else outSection (layerCaps parameters layer) layer roots

/-- The family reads exactly the supplied representative at each genuine
positive layer, not just an isomorphic or same-cardinality molecule. -/
theorem sequenceSections_choose (piece : PositiveCumulantLayerIndex ell.1) :
    (sequenceSections source piece.1 (source.roots (equation587CurrentRootIndex piece))).choose
      (definition511FAtRootClass (layerCaps parameters piece.1) piece.1
        (source.roots (equation587CurrentRootIndex piece)) (source.pieces piece)) =
      source.pieces piece := by
  simp only [sequenceSections, dite_eq_left piece.2]
  exact throughRepresentative_choose (source.pieces piece)

end
end Boltzmann.HardSphere.Equation587OriginalSequenceSections
