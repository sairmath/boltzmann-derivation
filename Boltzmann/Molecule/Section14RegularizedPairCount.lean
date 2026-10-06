module

public import Boltzmann.Molecule.Section14RootSegmentSigma
public import Boltzmann.Molecule.Section14RegularizedPairBoundary
public import Boltzmann.Molecule.Section14TreeParticleCount
public import Boltzmann.Molecule.CollisionEventClusterRank

/-!
# Positive original rho forces a pair in the actual regularized DOWN run

The initial counting potential of the concrete regularization is minus
original rho, even if root splitting broke a cycle. The existing DOWN
identity and the existing implication no-pair implies no-two then force
a positive pair count. All initial conditions and NoTwo are produced from
the original paper input and its own physical realization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical RetainedFixedTopDisintegration
open scoped NNReal
noncomputable section

private theorem original_atom_connected (M : LabeledMolecule) (root : M.data.incidence.Line)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M root = HardSphere.definition57ExactComponentOfLine M line) :
    M.data.incidence.IsOvConnected Finset.univ := by
  apply M.data.incidence.section15_native_connected_isOvConnected
    M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoBottomPorts
  constructor
  intro first second
  refine Quotient.inductionOn₂ first second ?_
  intro e f
  apply Quotient.sound
  apply (M.data.incidence.moleculeComponentOfEdge_eq_iff e f).mp
  exact (M.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
      M.wellFormed.linePathWellFormed _ e rfl).trans
    (((connected _).symm.trans (connected _)).trans
      (M.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
        M.wellFormed.linePathWellFormed _ f rfl).symm)

/-- The original connected molecule has the line-collision Euler count.
Also consumed by the one-O error creation in Section 14.3 Point 5. -/
theorem section14_connected_rho_card (M : LabeledMolecule) (root : M.data.incidence.Line)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M root = HardSphere.definition57ExactComponentOfLine M line) :
    M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ =
      (M.data.incidence.atomCount : ℤ) - (M.data.incidence.lineCount : ℤ) + 1 := by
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
  rw [← section14_whole_bond_rank_eq_recollisionNumber M.data.incidence]
  rw [M.data.incidence.circuitRank_atomBond_eq_lineCollision_of_linePath
    M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts]
  change graph.circuitRank = _
  simp only [Boltzmann.Combinatorics.FiniteUndirectedMultigraph.circuitRank, componentCount,
    Identity.card, Nat.cast_one]

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)

local notation "Boundary" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "Root" => M.section14RootSegmentFixedTop uniqueRoot connected hasAtom

/-- The actual output's initial potential keeps the original raw rho.
No post-split cycle or component-degree witness is assumed. -/
theorem section14RegularizedData_sigmaCount
    (noLinks : M.data.incidence.linkCount = 0) :
    (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence.sigmaCount Finset.univ =
      - M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ := by
  have boundaryRho : (Boundary).data.incidence.recollisionNumber (Boundary).wellFormed.bondOrientation Finset.univ =
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ := by
    rw [section14_connected_rho_card (Boundary) (M.section14RootLine uniqueRoot)
      (M.section14RootBoundary_connected uniqueRoot connected hasAtom),
      section14_connected_rho_card M (M.section14RootLine uniqueRoot) connected]
    rfl
  have sigma := Section14RootSegment.incidence_sigmaCount_eq_neg_original_rho
    (Boundary).data.incidence Root (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic
    (Boundary).wellFormed.atomsHaveTwoTopPorts (Boundary).wellFormed.atomsHaveTwoBottomPorts
    (M.section14RootSegment_uniqueFixed uniqueRoot connected hasAtom)
    (original_atom_connected (Boundary) (M.section14RootLine uniqueRoot)
      (M.section14RootBoundary_connected uniqueRoot connected hasAtom))
  exact sigma.trans (congrArg Neg.neg boundaryRho)

/-- A positive original recollision number produces a complete counted
DOWN execution with at least one actual pair. No surviving-cycle, two-degree-
three or positive-pair hypothesis is introduced. -/
theorem section14RegularizedData_physical_positive_pair_count
    (noLinks : M.data.incidence.linkCount = 0)
    {d N : ℕ} {epsilon : ℝ} {gamma : HardSphere.RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contacts : ∀ atom : M.data.incidence.Atom,
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon)
    (positive : 0 < M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ) :
    let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
    ∃ (fin : RawIncidence.DownState output) (two four pair : ℕ),
      output.DownCountedRun output.initialDownState fin two four pair ∧ fin.remaining = ∅ ∧ 1 ≤ pair := by
  let output := (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence
  have path := Section14RootSegment.incidence_linePathWellFormed Root
    (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic
  have acyclic := Section14RootSegment.incidence_parentAcyclic Root (Boundary).wellFormed.parentAcyclic
  have regular := M.section14RegularizedData_isRegular uniqueRoot connected hasAtom noLinks
  have top : output.AtomsHaveTwoTopPorts := (Boundary).wellFormed.atomsHaveTwoTopPorts
  have bottom : output.AtomsHaveTwoBottomPorts := (Boundary).wellFormed.atomsHaveTwoBottomPorts
  have noTwo := M.section14RegularizedData_noTwoOvSegments uniqueRoot connected hasAtom noLinks
    (reduction.noTwoOvSegments_of_regularContact presentations contacts)
  have invariant : output.DownInvariant output.initialDownState :=
    ⟨fun x hx => absurd hx (Finset.notMem_empty x), Or.inl ⟨rfl, rfl⟩,
      fun n hn => absurd hn.symm (Finset.singleton_ne_empty n)⟩
  have mono := output.monoDownProperty_initialDownState
    (M.section14RegularizedData_down_boundary uniqueRoot connected hasAtom noLinks).1
  obtain ⟨fin, two, four, pair, run, done⟩ := output.downExists_countedRun path acyclic regular top bottom
    output.initialDownState invariant mono
  refine ⟨fin, two, four, pair, run, done, ?_⟩
  have balance := output.downIdentity_twelve_one path acyclic regular noTwo run invariant done
  change (four : ℤ) - ((two : ℤ) + (pair : ℤ)) = output.sigmaCount Finset.univ at balance
  rw [M.section14RegularizedData_sigmaCount uniqueRoot connected hasAtom noLinks] at balance
  by_contra notPositive
  have pairZero : pair = 0 := by omega
  have lower : output.AllDegreeAtLeastThree output.initialDownState.remaining := by
    intro atom _
    change 3 ≤ output.degreeIn Finset.univ atom
    have degree := (M.section14RegularizedData_down_boundary uniqueRoot connected hasAtom noLinks).2 atom
    rw [← output.degreeIn_univ_eq_degree path acyclic atom] at degree
    rcases degree with degree | degree <;> omega
  have twoZero := output.downCountTwo_eq_zero_of_countPair_eq_zero path acyclic regular top bottom
    noTwo run invariant lower pairZero
  omega

end
end Boltzmann.Molecule.LabeledMolecule
