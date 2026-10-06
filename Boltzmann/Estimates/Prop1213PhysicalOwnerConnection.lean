module

public import Boltzmann.Estimates.Prop1213ActualRootDefect

/-!
# Decode exact physical owners into actual bond paths

The complete line quotient is used literally, including reflexive empty
lines. Physical line convexity derives the converse to the existing
bond-path-to-owner map. Starting with a real atom eliminates the empty
case and supplies an atom of every line in that same complete component.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- Equal complete physical owners mean the lines are literally equal or
are connected through actual physical-layer atoms. No root assumption. -/
theorem q1213_physical_exact_owner_connection
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (first second : data.ExactLayerLine layer)
    (owner : data.exactLayerComponentOfLine layer first = data.exactLayerComponentOfLine layer second) :
    first = second ∨ data.incidence.LinesConnectedVia (data.layers.atomsAt layer) first.val second.val := by
  have same := (data.exactLayerComponentOfLine_eq_iff layer first second).mp owner
  clear owner
  have convex := data.incidence.r105Remark105i wf.linePathWellFormed
    (data.incidence.r105LineConvex_atomsAt wf.linePathWellFormed wf.parentLayersMonotone layer)
  induction same with
  | rel first second adjacent =>
      obtain ⟨atom, inLayer, onFirst, onSecond⟩ := adjacent
      have member := (data.layers.mem_atomsAt layer atom).mpr inLayer
      exact Or.inr ⟨atom, atom, member, member, onFirst, onSecond, Relation.EqvGen.refl _⟩
  | refl => exact Or.inl rfl
  | symm first second _ ih =>
      exact ih.elim (fun equal => Or.inl equal.symm)
        (fun connected => Or.inr (data.incidence.linesConnectedVia_symm _ connected))
  | trans first middle last _ _ firstIH secondIH =>
      rcases firstIH with equal | connectedFirst
      · subst middle
        exact secondIH
      rcases secondIH with equal | connectedSecond
      · subst last
        exact Or.inr connectedFirst
      obtain ⟨a, b, aLayer, bLayer, aLine, bLine, firstPath⟩ := connectedFirst
      obtain ⟨c, d, cLayer, dLayer, cLine, dLine, secondPath⟩ := connectedSecond
      exact Or.inr ⟨a, d, aLayer, dLayer, aLine, dLine,
        Relation.EqvGen.trans _ _ _ firstPath
          (Relation.EqvGen.trans _ _ _ (convex middle.val ⟨b, bLayer⟩ ⟨c, cLayer⟩ bLine cLine) secondPath)⟩

/-- An actual physical atom reaches an actual atom of every line with the
same complete owner. The path stays inside this physical layer. -/
theorem q1213_physical_atom_reaches_same_owner
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.incidence.AtomIn (data.layers.atomsAt layer))
    (first second : data.ExactLayerLine layer) (onFirst : data.incidence.AtomOnLine atom.val first.val)
    (owner : data.exactLayerComponentOfLine layer first = data.exactLayerComponentOfLine layer second) :
    ∃ reached : data.incidence.AtomIn (data.layers.atomsAt layer),
      data.incidence.SameBondComponentWithin (data.layers.atomsAt layer) atom reached ∧
        data.incidence.AtomOnLine reached.val second.val := by
  rcases q1213_physical_exact_owner_connection data wf layer first second owner with equal | connected
  · subst second
    exact ⟨atom, Relation.EqvGen.refl _, onFirst⟩
  · obtain ⟨a, b, aLayer, bLayer, aLine, bLine, path⟩ := connected
    have convex := data.incidence.r105Remark105i wf.linePathWellFormed
      (data.incidence.r105LineConvex_atomsAt wf.linePathWellFormed wf.parentLayersMonotone layer)
    exact ⟨⟨b, bLayer⟩, Relation.EqvGen.trans _ _ _
      (convex first.val atom ⟨a, aLayer⟩ onFirst aLine) path, bLine⟩

end Boltzmann.HardSphere
