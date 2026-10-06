module

public import Boltzmann.Molecule.Cutting.Section15MaintrSelectedStateForest
public import Boltzmann.Molecule.Cutting.Section15MaintrSelectedStateUpper
public import Boltzmann.Molecule.Section15FeedbackVertex

/-!
# Section 15: constructed SELECT2 output supplies the core initial invariant

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 2(1)--(3), page 184.
Start at the actual preprocessing remainder, run SELECT2 on its genuine free
working macro, and decode the selected atoms. The feedback seed is the
constructed original `Y₀`, restricted to the surviving base. Its forest,
properness, degree-three/four condition and upper-neighbor uniqueness are
all derived, rather than assumed as a core-initialization structure.

This is the generalized whole-working-macro SELECT2 implementation. The
literal componentwise SELECT2 execution and source cut-S/DOWN interleaving,
saved complete outer states, terminal sweeps and quantitative good/bad
accounting are separate obligations; this file does not claim Proposition
15.10 closed. Current-state no-two-ov-segments is an explicit structural
input. No final degree or exhaustion condition is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

variable (M : RawIncidence) (orientation : M.BondOrientationWellFormed)
  (A : Finset M.Atom) {data : MoleculeData}
  (stateMap : (M.toyRefinementPiece (M.section15MaintrPreprocess orientation A).2
    (M.section15MaintrPreprocess orientation A).2).ToyCutIncidenceMap data.incidence)
  (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (wf : data.WellFormed)

/-- Literal original feedback atoms still present in the preprocessed base. -/
def section15MaintrSelectedFeedback : Finset M.Atom :=
  M.section15FeedbackVertexSet orientation A ∩ (A ∩ (M.section15MaintrPreprocess orientation A).2)

/-- Original atoms selected by the actual working-macro SELECT2 run. -/
def section15MaintrSelectedSet : Finset M.Atom :=
  M.section15Select2MacroOriginalOutput (M.section15MaintrPreprocess orientation A).2
    stateMap path allC wf (A ∩ (M.section15MaintrPreprocess orientation A).2)
    Finset.inter_subset_right (M.section15MaintrSelectedFeedback orientation A)

/-- Every decoded selected atom is still present in the original base;
the later literal outer cut therefore selects no already removed atom. -/
theorem section15MaintrSelectedSet_subset :
    M.section15MaintrSelectedSet orientation A stateMap path allC wf ⊆
      A ∩ (M.section15MaintrPreprocess orientation A).2 :=
  M.section15Select2MacroOriginalOutput_subset (M.section15MaintrPreprocess orientation A).2
    stateMap path allC wf (A ∩ (M.section15MaintrPreprocess orientation A).2)
    Finset.inter_subset_right (M.section15MaintrSelectedFeedback orientation A)

/-- The constructed original feedback set makes the literal surviving
base a forest before SELECT2, by restriction of its original forest. -/
theorem section15MaintrSelectedFeedback_forest :
    (M.inducedBondMultigraph orientation
      ((A ∩ (M.section15MaintrPreprocess orientation A).2) \
        M.section15MaintrSelectedFeedback orientation A)).IsForest := by
  apply M.section15_induced_forest_subset orientation (T := A \ M.section15FeedbackVertexSet orientation A)
    (fun n member => ?_) (M.section15FeedbackVertexSet_isForest orientation A)
  obtain ⟨inside, outside⟩ := Finset.mem_sdiff.mp member
  exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp inside).1,
    fun marked => outside (Finset.mem_inter.mpr ⟨marked, inside⟩)⟩

/-- SELECT2 really contains the degree-three seed of the actual
preprocessing remainder, as required by the original removed-base argument. -/
theorem section15MaintrSelectedSet_seed :
    M.section15MaintrPreprocessZ orientation A ⊆
      M.section15MaintrSelectedSet orientation A stateMap path allC wf :=
  M.section15Select2MacroOriginalOutput_state_seed (M.section15MaintrPreprocess orientation A).2
    stateMap path allC wf (A ∩ (M.section15MaintrPreprocess orientation A).2)
    Finset.inter_subset_right (M.section15MaintrSelectedFeedback orientation A)

/-- All structural core-initialization fields are proved for actual
preprocessing followed by the decoded SELECT2 set. No field of
`Section15MaintrCorePreprocessed` is supplied as an assumption. -/
theorem section15MaintrSelectedState_preprocessed
    (acyclic : M.ParentAcyclic) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (w : M.Section15TransversalWitness A)
    (currentNoTwo : data.incidence.NoTwoOvSegments) :
    M.Section15MaintrCorePreprocessed A (M.section15XPlus orientation A)
      ((M.section15MaintrPreprocess orientation A).2 \
        M.section15MaintrSelectedSet orientation A stateMap path allC wf) := by
  let S := (M.section15MaintrPreprocess orientation A).2
  let base := A ∩ S
  let selected := M.section15MaintrSelectedSet orientation A stateMap path allC wf
  have noBottom : ∀ p : M.Port, M.portAtom p ∈ base → M.portSide p = .bottom →
      M.piecePortForm S base p ≠ .nonemptyEnd .fixed := by
    intro p member side
    have nonfixed : p ∈ M.nonFixedPiecePortsIn S base (M.portAtom p) := by
      rw [M.nonFixedPiecePortsIn_eq path (M.isRegular_of_isCMolecule allC) member]
      exact (M.mem_nonFixedPortsIn _ _ _).mpr ⟨rfl,
        M.section15MaintrPreprocess_noBottom path acyclic allC full bottom orientation w
          p member (allC _) side⟩
    exact ((M.mem_nonFixedPiecePortsIn _ _ _ _).mp nonfixed).2
  have noDegreeTwo : ∀ n ∈ base, M.pieceDegree S base n ≠ 2 := by
    intro n member
    rw [M.pieceDegree_eq_degreeIn path (M.isRegular_of_isCMolecule allC) member]
    have degrees := M.section15MaintrPreprocess_degrees path acyclic allC full top bottom
      orientation w member
    change M.degreeIn S n = 3 ∨ M.degreeIn S n = 4 at degrees
    omega
  have result := M.section15MaintrSelectedState_output S stateMap path allC wf base
    Finset.inter_subset_right orientation currentNoTwo
    (M.section15MaintrSelectedFeedback orientation A) noBottom noDegreeTwo
    (M.section15MaintrSelectedFeedback_forest orientation A)
  have sameBase : (S \ selected) ∩ A = base \ selected := by
    ext n
    simp only [base, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  refine ⟨M.section15MaintrSelectedState_disjoint orientation A, ?_, ?_, ?_, ?_⟩
  · change M.ToyProper (S \ selected) ((S \ selected) ∩ A)
    rw [sameBase]
    exact result.1
  · change ∀ n ∈ (S \ selected) ∩ A, _
    rw [sameBase]
    exact result.2.1
  · change (M.bondSimpleGraph ((S \ selected) ∩ A)).IsAcyclic
    rw [sameBase]
    exact M.section15MaintrSelectedState_simple_forest orientation _ result.2.2
  · intro u upper a first b second edge₁ edge₂
    exact M.section15MaintrSelectedState_unique_base orientation top bottom w Finset.sdiff_subset
      upper (Finset.mem_inter.mp first).2 (Finset.mem_inter.mp second).2 edge₁ edge₂

/-- The actual maximal central core exhausts `A ∪ X⁺(A)` after the actual
preprocessing and constructed global working-macro SELECT2. Structural
initial properness, forest and degree invariants are not assumptions. -/
theorem section15MaintrSelectedState_core_remaining
    (acyclic : M.ParentAcyclic) (full : M.IsFull) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (w : M.Section15TransversalWitness A)
    (currentNoTwo : data.incidence.NoTwoOvSegments)
    (connected : (M.bondSimpleGraph A).Preconnected)
    (upper : (M.section15XPlus orientation A).Nonempty) :
    (M.section15MaintrCoreExecution A (M.section15XPlus orientation A)
      ((M.section15MaintrPreprocess orientation A).2 \
        M.section15MaintrSelectedSet orientation A stateMap path allC wf)).2 =
      ((M.section15MaintrPreprocess orientation A).2 \
        M.section15MaintrSelectedSet orientation A stateMap path allC wf) \
        (A ∪ M.section15XPlus orientation A) := by
  exact M.section15MaintrUpCoreExecution_after_preprocess_seed_cut path acyclic allC full noTwo
    top bottom orientation w connected upper
    (M.section15MaintrSelectedSet_seed orientation A stateMap path allC wf)
    (M.section15MaintrSelectedState_preprocessed orientation A stateMap path allC wf
      acyclic full top bottom w currentNoTwo)

end
end Boltzmann.Molecule.RawIncidence
