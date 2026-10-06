module

public import Boltzmann.Molecule.Section14TreeClassInvolution
public import Boltzmann.Molecule.ComponentRestrictionLineGraph
public import Boltzmann.Molecule.RecollisionMultigraph

/-!
# Definition 14.1: the actual tree has n+1 original particle lines

Derive the displayed particle count from complete original connectivity and
rho = 0. The original all-atom bond graph is the univ-induced graph in the
recollision definition. Its rank bounds the original line-collision graph
rank. Complete molecule connectivity makes that line graph have exactly one
component, including the atom-free one-line case. No particle-count identity
or replacement graph-rank certificate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Boltzmann.Combinatorics

noncomputable section

private def wholeBondIso (M : RawIncidence) (orientation : M.BondOrientationWellFormed) :
    FiniteUndirectedMultigraphIso (M.inducedBondMultigraph orientation Finset.univ)
      (M.atomBondMultigraph orientation) where
  vertexEquiv :=
    { toFun := Subtype.val
      invFun := fun atom => ⟨atom, Finset.mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  edgeEquiv :=
    { toFun := Subtype.val
      invFun := fun bond => ⟨bond, (M.mem_bondsWithin orientation Finset.univ bond).mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  endpoints_map := fun _ => rfl

/-- The univ-induced graph in Definition 3.13 is the original all-atom
bond graph, preserving every bond identity and endpoint. -/
theorem section14_whole_bond_rank_eq_recollisionNumber (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) :
    (M.atomBondMultigraph orientation).circuitRank =
      M.recollisionNumber orientation Finset.univ :=
  (wholeBondIso M orientation).circuitRank_eq.symm.trans
    (M.inducedBondMultigraph_circuitRank_eq_recollisionNumber orientation Finset.univ)

/-- The parenthetical |M|_p = |M|+1 in Definition 14.1 follows from the
original connectedness and zero recollision number, also for an empty tree. -/
theorem section14_tree_particle_count (M : LabeledMolecule)
    (root : M.data.incidence.Line)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M root =
        HardSphere.definition57ExactComponentOfLine M line)
    (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0) :
    M.data.incidence.lineCount = M.data.incidence.atomCount + 1 := by
  let graph := M.data.incidence.lineCollisionGraph M.wellFormed.atomsHaveTwoBottomPorts
  have oneComponent (first second : M.data.incidence.Line) : graph.SameComponent first second :=
    (M.data.incidence.sameComponent_lineCollision_iff_moleculeComponentOfLine_eq
      M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoTopPorts
      M.wellFormed.atomsHaveTwoBottomPorts first second).mpr
      ((connected first).symm.trans (connected second))
  letI : Subsingleton graph.Component := ⟨by
    intro first second
    refine Quotient.inductionOn₂ first second ?_
    intro firstLine secondLine
    exact Quotient.sound (oneComponent firstLine secondLine)⟩
  letI : Unique graph.Component :=
    { default := graph.componentOf root
      uniq := fun _ => Subsingleton.elim _ _ }
  have componentCount : Fintype.card graph.Component = 1 := Fintype.card_unique
  have bondRank : (M.data.incidence.atomBondMultigraph M.wellFormed.bondOrientation).circuitRank = 0 := by
    rw [section14_whole_bond_rank_eq_recollisionNumber]
    exact rhoZero
  have bound := M.data.incidence.circuitRank_lineCollision_le_atomBond
    M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoTopPorts
    M.wellFormed.atomsHaveTwoBottomPorts
  have graphRank : graph.circuitRank = 0 :=
    le_antisymm (bound.trans_eq bondRank) graph.circuitRank_nonneg
  have count : (M.data.incidence.atomCount : ℤ) - (M.data.incidence.lineCount : ℤ) + 1 = 0 := by
    simpa only [graph, FiniteUndirectedMultigraph.circuitRank, componentCount,
      Identity.card, Nat.cast_one] using graphRank
  omega

end

end Boltzmann.Molecule
