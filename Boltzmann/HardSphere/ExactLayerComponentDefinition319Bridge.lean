module

public import Boltzmann.HardSphere.LayerCutRootConditions
public import Boltzmann.Molecule.LayerCutConnections

/-!
# Track B: the Definition 3.19 converse bridge for exact layer components

Locked source: Definition 3.19 (printed page 31): two particle lines are
"connected via `A` if they intersect the same component of `A`"; Definition
3.20(1a)-(1b) (page 31) count and root the "components of `M_ell'`"; Remark
10.5 (page 98): "any particle line `p` can intersect at most one component
of `A`".

`ExactLayerComponent` (Boltzmann/Molecule/ExactDefinition320.lean) is the
implementation carrier: the closure on occurring lines of "share an atom of
the layer".  The committed forward bridge
`Boltzmann.HardSphere.exactLayerComponentOfLine_eq_of_linesConnectedVia`
says bond connectivity through the layer atom set gives equal exact owners.
This module states the CONVERSE for the original multi-layer molecule:
equal exact owners give equal lines or literal Definition-3.19 connection
through the layer atom set.  Together they identify the exact line-based
component partition with the paper's relation, up to the reflexive case that
Definition 3.19 does not cover for an atom-free line.  Every step is a
committed theorem: the actual one-layer cut reflects the exact component
relation, the single-layer Definition-5.7 bridge characterizes equal
component owners there, and the cut reflects `LinesConnectedVia` through the
selected layer atom set.  No new connectivity mathematics is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere

namespace LabeledMolecule

/-- Equal exact component owners of two occurring lines of a layer give either
the same line or a literal Definition-3.19 connection through the atoms of
that layer.  Proved by reflecting through the committed actual one-layer cut
and its single-layer characterization. -/
theorem eq_or_linesConnectedVia_of_exactSameLayerComponent
    (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds)
    (first second : M.data.ExactLayerLine layer)
    (hsame : M.data.ExactSameLayerComponent layer first second) :
    first = second ∨
      M.data.incidence.LinesConnectedVia (M.data.layers.atomsAt layer)
        first.1 second.1 := by
  have hcut : (M.layerCut layer).data.ExactSameLayerComponent
      (M.layerCut layer).data.layers.bounds.top
      (M.data.layerCutExactLineEquiv M.wellFormed layer first)
      (M.data.layerCutExactLineEquiv M.wellFormed layer second) :=
    (M.data.layerCutExactSameLayerComponent_iff M.wellFormed layer first second).mpr
      hsame
  have hcomponent := definition57320_exactLayerSame_componentOfLine_eq
    (layerCut_isSingleLayerAt M layer) hcut
  rcases (definition57320_componentOfLine_eq_iff_eq_or_linesConnectedVia
      (layerCut_isSingleLayerAt M layer) _ _).mp hcomponent with hEq | hconnected
  · exact Or.inl ((M.data.layerCutLineEquivIdentity layer).injective hEq)
  · exact Or.inr ((M.data.layerCutLinesConnectedVia_iff M.wellFormed layer
      first second).mp hconnected)

/-- **Definition 3.19 bridge for the exact component carrier.**  Two occurring
lines of a layer have the same exact complete-component owner exactly when
they are the same line or are connected via the layer atom set in the sense
of Definition 3.19. -/
theorem exactLayerComponentOfLine_eq_iff_eq_or_linesConnectedVia
    (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds)
    (first second : M.data.ExactLayerLine layer) :
    M.data.exactLayerComponentOfLine layer first =
        M.data.exactLayerComponentOfLine layer second ↔
      first = second ∨
        M.data.incidence.LinesConnectedVia (M.data.layers.atomsAt layer)
          first.1 second.1 := by
  constructor
  · intro howner
    exact M.eq_or_linesConnectedVia_of_exactSameLayerComponent layer first second
      ((M.data.exactLayerComponentOfLine_eq_iff layer first second).mp howner)
  · rintro (rfl | hconnected)
    · rfl
    · exact exactLayerComponentOfLine_eq_of_linesConnectedVia M.data M.wellFormed
        layer first second hconnected

/-- An occurring line meeting no atom of the layer is the only member of its
exact component: it is connected via the layer to nothing, including itself. -/
theorem eq_of_exactLayerComponentOfLine_eq_of_not_lineIntersectsAtomSet
    (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds)
    (line other : M.data.ExactLayerLine layer)
    (hfree : ¬ M.data.incidence.LineIntersectsAtomSet
      (M.data.layers.atomsAt layer) line.1)
    (howner : M.data.exactLayerComponentOfLine layer line =
      M.data.exactLayerComponentOfLine layer other) :
    line = other := by
  rcases (M.exactLayerComponentOfLine_eq_iff_eq_or_linesConnectedVia layer line
    other).mp howner with hEq | hconnected
  · exact hEq
  · exact absurd (RawIncidence.LinesConnectedVia.first_intersects _ _ hconnected) hfree

/-- The exact component of an occurring line meeting no atom of the layer
consists of that line alone. -/
theorem exactLayerComponentLines_eq_singleton_of_not_lineIntersectsAtomSet
    (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds)
    (line : M.data.ExactLayerLine layer)
    (hfree : ¬ M.data.incidence.LineIntersectsAtomSet
      (M.data.layers.atomsAt layer) line.1) :
    M.data.exactLayerComponentLines layer
        (M.data.exactLayerComponentOfLine layer line) = {line} := by
  ext other
  rw [M.data.mem_exactLayerComponentLines, Finset.mem_singleton]
  constructor
  · intro howner
    exact (M.eq_of_exactLayerComponentOfLine_eq_of_not_lineIntersectsAtomSet layer
      line other hfree howner.symm).symm
  · rintro rfl
    rfl

end LabeledMolecule

end Boltzmann.Molecule
