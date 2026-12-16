module

public import Boltzmann.HardSphere.Equation588ExactRegularPregluingData
public import Boltzmann.HardSphere.Definition514CoveredOuterClassEquiv
public import Boltzmann.HardSphere.Definition514MarkedInitialLinkCoverage

/-!
# The layer-one piece of the equation-(5.88) source is link-covered

Locked source: arXiv:2408.07818v3, the gluing correspondence after equation
(5.88), printed pages 57-58; Definition 3.1(3), printed page 26; Proposition
5.18 and (5.70)-(5.72), printed page 54.

The (5.61) outer bijection and the weighted (5.61) hold at every layer on the
classes whose original initial links are each internal to one canonical
component slot (`Definition514CoveredOuterClassEquiv.lean`).  At layer one
this coverage condition is what replaces the refuted full-carrier
injectivity, and it was stated as a carrier condition, not derived.

This file derives it for the layer-one sources the expansion actually
produces.  An equation-(5.88) pregluing datum stores, as its own field, that
the initial-link label support of its first positive piece is literally the
zero root set `H_0`; the first piece is a Definition-5.7 exact-`F` molecule at
root `H_1`, and its previous root set `H_0` descends into its labels.  Marking
that piece with `H_0` gives a marked exact-`F` object whose every initial link
has both incident lines labeled in `H_0`, so every link is internal to the
canonical residual slot, and the marked class is covered.

Consequently the weighted (5.61) of `Definition514CoveredClassSumFactorization`
applies to the classes these layer-one pieces generate, without any layer
hypothesis.  Nothing here constructs the pregluing datum itself, proves
Proposition 5.18, or claims the multi-layer equation (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The Definition-5.7 parameters of the first positive layer. -/
abbrev equation588FirstLayerParameters (ell : PositiveCumulantLayerIndex parameters.L) :
    Definition57Parameters :=
  parameters.definition57ParametersAt
    (equation587AmbientPositiveLayer ell (equation588FirstPositiveLayer ell))

/-- The first positive piece of an equation-(5.88) pregluing datum, marked with
the zero root set `H_0`. -/
def equation588FirstLayerMarkedPiece
    (data : Equation588ExactRegularPregluingData parameters ell H) :
    Definition514MarkedExactFAtRoot (equation588FirstLayerParameters ell)
      (equation588FirstPositiveLayer ell).1
      (data.roots (equation587CurrentRootIndex (equation588FirstPositiveLayer ell))) where
  molecule := data.pieces (equation588FirstPositiveLayer ell)
  previousLabels := data.roots (equation587PreviousRootIndex (equation588FirstPositiveLayer ell))
  previousLabels_subset := (data.rootDescends (equation588FirstPositiveLayer ell)).1

@[simp]
theorem equation588FirstLayerMarkedPiece_molecule
    (data : Equation588ExactRegularPregluingData parameters ell H) :
    (equation588FirstLayerMarkedPiece data).molecule =
      data.pieces (equation588FirstPositiveLayer ell) := rfl

/-- The marking is literally the initial-link label support of the piece. -/
theorem equation588FirstLayerMarkedPiece_previousLabels
    (data : Equation588ExactRegularPregluingData parameters ell H) :
    (equation588FirstLayerMarkedPiece data).previousLabels =
      initialLinkLabelSet (data.pieces (equation588FirstPositiveLayer ell)).1 := by
  change data.roots (equation587PreviousRootIndex (equation588FirstPositiveLayer ell)) = _
  rw [equation588PreviousRootIndex_first_eq_zeroRootIndex,
    ← data.firstInitialLinkLabelSet_eq]

/-- Every line incident to an initial link of the first piece carries a label
in `H_0`. -/
theorem equation588FirstLayerMarkedPiece_incidentLabels_marked
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (link : (equation588FirstLayerMarkedPiece data).molecule.1.data.incidence.Link)
    (line : (equation588FirstLayerMarkedPiece data).molecule.1.data.incidence.Line)
    (hincident : (equation588FirstLayerMarkedPiece data).molecule.1.data.links.LineIncident
      (equation588FirstLayerMarkedPiece data).molecule.1.wellFormed.lineEndWellFormed link line) :
    (equation588FirstLayerMarkedPiece data).molecule.1.labels line ∈
      (equation588FirstLayerMarkedPiece data).previousLabels := by
  rw [equation588FirstLayerMarkedPiece_previousLabels]
  exact (mem_initialLinkLabelSet _ _).2 ⟨line, ⟨link, hincident⟩, rfl⟩

/-- **The layer-one source is covered.**  Every original initial link of the
marked first piece is internal to the canonical residual slot. -/
theorem equation588FirstLayerMarkedPiece_covered
    (data : Equation588ExactRegularPregluingData parameters ell H) :
    Definition514MarkedInitialLinksCovered (equation588FirstLayerMarkedPiece data) := by
  intro link
  exact ⟨none,
    definition514InitialLink_internal_canonicalResidual_of_incidentLabels_marked
      (equation588FirstLayerMarkedPiece data).molecule
      (equation588FirstLayerMarkedPiece data).previousLabels
      (equation588FirstLayerMarkedPiece_incidentLabels_marked data) link⟩

/-- The covered marked class generated by the layer-one piece, in the carrier
on which the weighted equation (5.61) holds with no layer hypothesis. -/
def equation588FirstLayerCoveredClass
    (data : Equation588ExactRegularPregluingData parameters ell H) :
    Definition514CoveredMarkedExactFAtRootClass (equation588FirstLayerParameters ell)
      (equation588FirstPositiveLayer ell).1
      (data.roots (equation587CurrentRootIndex (equation588FirstPositiveLayer ell))) :=
  ⟨definition514MarkedExactFAtRootClass _ _ _ (equation588FirstLayerMarkedPiece data),
    equation588FirstLayerMarkedPiece_covered data⟩

end

end Boltzmann.HardSphere
