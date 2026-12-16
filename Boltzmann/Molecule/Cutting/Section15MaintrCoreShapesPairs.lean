module

public import Boltzmann.Molecule.Cutting.Section15MaintrCoreShapesActual

/-!
# The actual unsplit upper pair in MAINTRUP is thirty-three A

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 2(3) and
Proposition 15.10. Cutting the lower base partner first lowers the upper
degree from three to two, while preserving both nonfixed top ports. This
proves the printed A-subtype and transports it to the actual unsplit free
output. No physical-goodness predicate is asserted by this shape theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- The source A-subtype is proved using the actual second singleton cut
and its same-bottom-side fixed ports, not just the degree-three pair. -/
theorem Section15MaintrCoreStep.upperPair_thirtyThreeA
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A) {n p : M.Atom}
    (step : M.Section15MaintrUpCoreStep orientation A S (.upperPair n p) T)
    (seedGone : Disjoint S (M.section15XPlusZero orientation A))
    (noTop : M.NoCTopFixedEndIn S (S ∩ M.section15XPlus orientation A)) :
    M.PieceIsThirtyThreeA S {n,p} := by
  have upperDegree := step.upperPair_degree path acyclic allC top bottom orientation w seedGone noTop
  cases step with
  | upperPair _ lowest member adjacent lowerDegree =>
      have nS := (Finset.mem_inter.mp lowest.1).1
      have pS := (Finset.mem_inter.mp member).1
      have different : n ≠ p := by
        intro equal
        exact Finset.disjoint_left.mp (M.section15MaintrSelectedState_disjoint orientation A)
          (equal ▸ (Finset.mem_inter.mp member).2) (Finset.mem_inter.mp lowest.1).2
      have pair := M.toy_pieceIsThirtyThree_of_adjacent path acyclic allC nS pS different
        adjacent upperDegree lowerDegree
      have degreeDrop := M.toy_adjacent_degree_erase path acyclic allC noTwo pS nS different adjacent.symm
      have nextNoTop : M.NoCTopFixedEndIn (S.erase p)
          ((S.erase p) ∩ M.section15XPlus orientation A) := by
        rw [← Finset.sdiff_singleton_eq_erase]
        apply M.toy_noTop_cut path acyclic allC noTop
        intro a selected q survivor parent
        have equal := Finset.mem_singleton.mp selected
        exact M.section15MaintrCore_noReverse orientation top bottom w p
          (Finset.mem_inter.mp member).2 q (Finset.mem_inter.mp survivor).2 (equal ▸ parent)
      have survivor := Finset.mem_erase.mpr ⟨different, nS⟩
      refine ⟨pair, p, n, different.symm, Finset.pair_comm _ _,
        M.pieceIsTwoAt_of_degreeIn_two path acyclic (M.isRegular_of_isCMolecule allC)
          survivor (by omega) ?_⟩
      intro _
      refine ⟨.bottom, ?_⟩
      intro port atAtom fixed
      cases side : M.portSide port with
      | bottom => rfl
      | top => exact False.elim (nextNoTop port
          (atAtom ▸ Finset.mem_inter.mpr ⟨survivor, (Finset.mem_inter.mp lowest.1).2⟩)
          (allC _) side fixed)

/-- The upper pair stays unsplit in the constructed executor, and its
actual whole free output is thirty-three A on its own original carrier. -/
theorem Section15MaintrCoreStep.upperPair_actual_thirtyThreeA
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A) {n p : M.Atom}
    (step : M.Section15MaintrUpCoreStep orientation A S (.upperPair n p) T)
    (seedGone : Disjoint S (M.section15XPlusZero orientation A))
    (noTop : M.NoCTopFixedEndIn S (S ∩ M.section15XPlus orientation A))
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    (data.toyCutOutput wf (M.toyCutStateSelection S stateMap {n,p}) true).incidence.PieceIsThirtyThreeA
      Finset.univ Finset.univ :=
  (M.section15Trans_actual_free_shapes S stateMap path allC wf {n,p}
    (step.atoms_subset.trans Finset.inter_subset_left)).2.2.2.1.mpr
      (step.upperPair_thirtyThreeA path acyclic allC noTwo top bottom orientation w seedGone noTop)

end
end Boltzmann.Molecule.RawIncidence
