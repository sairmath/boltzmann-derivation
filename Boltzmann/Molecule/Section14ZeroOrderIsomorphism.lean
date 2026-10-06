module

public import Boltzmann.Molecule.Section14ZeroOrderCarriers
public import Boltzmann.HardSphere.ExactDefinition320TFinite

/-!
# The original zero-order source has at most one class

Use all five original carriers, their incidence and layer data, and the
literal root label to identify any two actual zero-order T representatives.
This supplies the multiplicity step for the physical free term in (14.6).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

private theorem all_root {parameters : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
    (exactT : MoleculeData.ExactIsTRepresentative parameters M)
    (rho : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
    (atoms : M.data.incidence.atomCount = 0) (line : M.data.incidence.Line) :
    M.data.layers.IsRootLine line := by
  letI := section14_zeroOrder_nonroot_empty exactT rho atoms
  by_contra notRoot
  exact isEmptyElim (⟨line, notRoot⟩ : NonrootLine M.data.layers)

private theorem empty_edge {parameters : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
    (exactT : MoleculeData.ExactIsTRepresentative parameters M)
    (rho : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
    (atoms : M.data.incidence.atomCount = 0) (edge : M.data.incidence.Edge) :
    M.data.incidence.edgeForm edge = .emptyEnd := by
  letI : IsEmpty M.data.incidence.Atom := ⟨fun atom => Fin.elim0 (Fin.cast atoms atom.val)⟩
  letI : Unique M.data.incidence.Edge := Classical.choice
    (Fintype.card_eq_one_iff_nonempty_unique.mp (section14_zeroOrder_edge_card exactT rho atoms))
  rcases M.wellFormed.linePathWellFormed.formsPath (M.data.incidence.lineOfEdge edge) with
    empty | ⟨_, _, atom, _⟩
  · exact Subsingleton.elim _ edge ▸ empty.1
  · exact isEmptyElim atom

/-- Any two actual zero-order T representatives at the same original
layer are isomorphic under the original Definition 3.3 relation. -/
def section14_zeroOrder_iso
    {parameters : MoleculeData.Definition320TParameters} {M N : LabeledMolecule}
    (sourceT : MoleculeData.ExactIsTRepresentative parameters M)
    (targetT : MoleculeData.ExactIsTRepresentative parameters N)
    (sourceRho : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
    (targetRho : N.data.incidence.recollisionNumber N.wellFormed.bondOrientation Finset.univ = 0)
    (sourceAtoms : M.data.incidence.atomCount = 0) (targetAtoms : N.data.incidence.atomCount = 0) :
    LabeledMoleculeIso M N := by
  letI : IsEmpty M.data.incidence.Atom := ⟨fun atom => Fin.elim0 (Fin.cast sourceAtoms atom.val)⟩
  letI : IsEmpty N.data.incidence.Atom := ⟨fun atom => Fin.elim0 (Fin.cast targetAtoms atom.val)⟩
  letI : IsEmpty M.data.incidence.Port := ⟨fun port => isEmptyElim (M.data.incidence.portAtom port)⟩
  letI : IsEmpty N.data.incidence.Port := ⟨fun port => isEmptyElim (N.data.incidence.portAtom port)⟩
  letI : IsEmpty M.data.incidence.Link := ⟨fun link => Fin.elim0 (Fin.cast sourceT.2.2.1 link.val)⟩
  letI : IsEmpty N.data.incidence.Link := ⟨fun link => Fin.elim0 (Fin.cast targetT.2.2.1 link.val)⟩
  letI : Unique M.data.incidence.Edge := Classical.choice
    (Fintype.card_eq_one_iff_nonempty_unique.mp (section14_zeroOrder_edge_card sourceT sourceRho sourceAtoms))
  letI : Unique N.data.incidence.Edge := Classical.choice
    (Fintype.card_eq_one_iff_nonempty_unique.mp (section14_zeroOrder_edge_card targetT targetRho targetAtoms))
  letI : Unique M.data.incidence.Line := Classical.choice
    (Fintype.card_eq_one_iff_nonempty_unique.mp (by
      simpa only [Identity.card] using section14_zeroOrder_line_count sourceT sourceRho sourceAtoms))
  letI : Unique N.data.incidence.Line := Classical.choice
    (Fintype.card_eq_one_iff_nonempty_unique.mp (by
      simpa only [Identity.card] using section14_zeroOrder_line_count targetT targetRho targetAtoms))
  let raw : RawIncidenceIso M.data.incidence N.data.incidence :=
    { atomEquiv := Equiv.equivOfIsEmpty _ _
      edgeEquiv := Equiv.ofUnique _ _
      portEquiv := Equiv.equivOfIsEmpty _ _
      lineEquiv := Equiv.ofUnique _ _
      linkEquiv := Equiv.equivOfIsEmpty _ _
      atomKind_map := fun atom => isEmptyElim atom
      edgeForm_map := fun edge => (empty_edge targetT targetRho targetAtoms _).trans
        (empty_edge sourceT sourceRho sourceAtoms edge).symm
      portEdge_map := fun port => isEmptyElim port
      portAtom_map := fun port => isEmptyElim port
      portSide_map := fun port => isEmptyElim port
      lineOfEdge_map := fun _ => Subsingleton.elim _ _ }
  refine
    { dataIso :=
        { incidenceIso := raw
          bounds_eq := ?_
          atomLayer_map := fun atom => isEmptyElim atom
          startLayer_map := ?_
          finishLayer_map := ?_
          linkEnds_map := fun link => isEmptyElim link }
      rootLabel_map := ?_ }
  · apply LayerBounds.ext'
    · exact sourceT.1.trans targetT.1.symm
    · exact sourceT.2.1.trans targetT.2.1.symm
  · intro line
    have sourceLow := (M.data.layers.startLayer line).lower_le
    have sourceHigh := (M.data.layers.startLayer line).le_upper
    have targetLow := (N.data.layers.startLayer (raw.lineEquiv line)).lower_le
    have targetHigh := (N.data.layers.startLayer (raw.lineEquiv line)).le_upper
    have := sourceT.1
    have := sourceT.2.1
    have := targetT.1
    have := targetT.2.1
    omega
  · intro line
    rw [all_root sourceT sourceRho sourceAtoms line,
      all_root targetT targetRho targetAtoms (raw.lineEquiv line)]
    rfl
  · intro line root
    exact (targetT.2.2.2.1.2 _ (all_root targetT targetRho targetAtoms _)).trans
      (sourceT.2.2.2.1.2 line root).symm

end
end Boltzmann.Molecule
