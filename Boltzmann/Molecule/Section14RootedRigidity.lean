module

public import Boltzmann.Molecule.Section14TwistNaturality
public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailResidualFaithfulnessProved

/-!
# Proposition 14.2: uniqueness of original atom transport in a rooted component

Reuse the existing theorem that fixing a particle line fixes every line in
its complete molecule component. A root-label automorphism fixes the root
line. Original finite line positions then fix every edge, and literal
same-side incidence fixes each atom. Consequently two original labeled
isomorphisms induce exactly the same map on atoms in a rooted connected
molecule. Nonroot particle labels need not be preserved by either map.

This supplies uniqueness of transport for the artificial order in the
printed highest-atom choice. It does not itself construct an uncolored
quotient selector, prove tree-family preservation or sum cancellation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

private theorem edgePrecedes_map
    {source target : RawIncidence} (iso : RawIncidenceIso source target)
    {lower upper : source.Edge} (precedes : source.EdgePrecedes lower upper) :
    target.EdgePrecedes (iso.edgeEquiv lower) (iso.edgeEquiv upper) := by
  have step {first last : source.Edge} (next : source.SerialNext first last) :
      target.SerialNext (iso.edgeEquiv first) (iso.edgeEquiv last) := by
    obtain ⟨atom, serial⟩ := next
    exact ⟨iso.atomEquiv atom, iso.serialAt serial⟩
  induction precedes with
  | single next => exact Relation.TransGen.single (step next)
  | tail _ next ih => exact Relation.TransGen.tail ih (step next)

private def edgePredecessorEquiv
    {source target : RawIncidence} (iso : RawIncidenceIso source target)
    (edge : source.Edge) :
    {earlier : source.Edge // source.EdgePrecedes earlier edge} ≃
      {earlier : target.Edge // target.EdgePrecedes earlier (iso.edgeEquiv edge)} where
  toFun earlier := ⟨iso.edgeEquiv earlier.1, edgePrecedes_map iso earlier.2⟩
  invFun earlier := ⟨iso.edgeEquiv.symm earlier.1, by
    have pulled := edgePrecedes_map iso.symm earlier.2
    simpa [RawIncidenceIso.symm] using pulled⟩
  left_inv earlier := by ext; simp
  right_inv earlier := by ext; simp

private theorem edgePosition_map
    {source target : RawIncidence} (iso : RawIncidenceIso source target)
    (sourcePath : source.LinePathWellFormed) (targetPath : target.LinePathWellFormed)
    (edge : source.Edge) :
    targetPath.edgePosition (iso.edgeEquiv edge) = sourcePath.edgePosition edge := by
  have count := Fintype.card_congr (edgePredecessorEquiv iso edge)
  unfold RawIncidence.LinePathWellFormed.edgePosition
    RawIncidence.LinePathWellFormed.edgePredecessors
  simpa [RawIncidence.edgeFinset, Fintype.card_subtype] using count.symm

namespace LabeledMoleculeIso

/-- An original root-label automorphism fixes every atom when every particle
line belongs to that root's complete molecule component. The component
condition is structural; no rigidity or atom-map equality is assumed. -/
theorem section14_rooted_atom_fixed {M : LabeledMolecule}
    (iso : LabeledMoleculeIso M M) (root : M.data.incidence.Line)
    (isRoot : M.data.layers.IsRootLine root)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M root =
        HardSphere.definition57ExactComponentOfLine M line)
    (atom : M.data.incidence.Atom) : iso.dataIso.incidenceIso.atomEquiv atom = atom := by
  have rootFixed : iso.dataIso.incidenceIso.lineEquiv root = root :=
    M.labels.injective (iso.rootLabel_map root isRoot)
  have lineFixed (line : M.data.incidence.Line) : iso.dataIso.incidenceIso.lineEquiv line = line :=
    HardSphere.fixedLineActionPropagatesAcrossExactComponent M iso.dataIso root line
      rootFixed (connected line)
  have edgeFixed (edge : M.data.incidence.Edge) : iso.dataIso.incidenceIso.edgeEquiv edge = edge := by
    apply M.wellFormed.linePathWellFormed.edgePosition_injective_of_same_line
    · rw [iso.dataIso.incidenceIso.lineOfEdge_map, lineFixed]
    · exact edgePosition_map iso.dataIso.incidenceIso
        M.wellFormed.linePathWellFormed M.wellFormed.linePathWellFormed edge
  have nonempty : (M.data.incidence.bottomPortsAt atom).Nonempty := by
    apply Finset.card_pos.mp
    rw [M.wellFormed.atomsHaveTwoBottomPorts atom]
    decide
  obtain ⟨port, member⟩ := nonempty
  have incidence : M.data.incidence.EdgeAtAtomOnSide atom .bottom
      (M.data.incidence.portEdge port) := ⟨port, member, rfl⟩
  have mapped := iso.dataIso.incidenceIso.edgeAtAtomOnSide incidence
  rw [edgeFixed] at mapped
  exact M.wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide mapped incidence

/-- Original atom transport is independent of which root-label isomorphism
is chosen. This applies to the original nominal atom carriers themselves. -/
theorem section14_atomEquiv_independent_of_iso {source target : LabeledMolecule}
    (first second : LabeledMoleculeIso source target) (root : source.data.incidence.Line)
    (isRoot : source.data.layers.IsRootLine root)
    (connected : ∀ line : source.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine source root =
        HardSphere.definition57ExactComponentOfLine source line)
    (atom : source.data.incidence.Atom) :
    first.dataIso.incidenceIso.atomEquiv atom = second.dataIso.incidenceIso.atomEquiv atom := by
  have fixed := (first.trans second.symm).section14_rooted_atom_fixed root isRoot connected atom
  change second.dataIso.incidenceIso.atomEquiv.symm (first.dataIso.incidenceIso.atomEquiv atom) = atom
    at fixed
  apply second.dataIso.incidenceIso.atomEquiv.symm.injective
  exact fixed.trans (second.dataIso.incidenceIso.atomEquiv.symm_apply_apply atom).symm

end LabeledMoleculeIso

end

end Boltzmann.Molecule
