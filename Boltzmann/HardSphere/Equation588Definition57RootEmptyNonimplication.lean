module

public import Boltzmann.HardSphere.Equation588MatchedEndReplacementBoundary
public import Boltzmann.Molecule.EmptyLineMolecule

/-!
# Definition 5.7 does not exclude an atom-free root

This module constructs the smallest exact Definition-5.7 regular
representative with a root particle line whose unique top/bottom end is empty.
It is an API non-implication witness under the explicit sharp component-cap
condition `1 < Lambda`, not a counterexample to a theorem of the paper.  It
then packages the same witness as a fully typed equation-(5.87) sequence with
an adjacent interface whose two source ends are empty.  Thus the current
sequence interface does not imply the nonemptiness premise required by the
naive one-bond-per-interface construction before equation (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Combinatorics

noncomputable section

/-- The one-point physical layer interval used by the rooted empty line. -/
def equation588RootedEmptyLineBounds (ell : ℕ) : LayerBounds where
  ellLo := ell
  ellHi := ell
  nonempty := le_rfl

/-- Layer data making the unique atom-free line a literal root line. -/
def equation588RootedEmptyLineLayers (ell : ℕ) :
    LayerData RawIncidence.emptyLineIncidence where
  bounds := equation588RootedEmptyLineBounds ell
  atomLayer atom := (Identity.equivFin atom).elim0
  startLayer _ := (equation588RootedEmptyLineBounds ell).bottom
  finishLayer _ := .rootSentinel

theorem equation588RootedEmptyLineLayers_wellFormed (ell : ℕ) :
    (equation588RootedEmptyLineLayers ell).WellFormed where
  parentLayersMonotone := by
    intro parent _ _
    exact (Identity.equivFin parent).elim0
  atomsWithinLifespans := by
    intro atom _ _
    exact (Identity.equivFin atom).elim0

/-- The rooted empty-line molecule data, with no initial links. -/
def equation588RootedEmptyLineData (ell : ℕ) : MoleculeData where
  incidence := RawIncidence.emptyLineIncidence
  layers := equation588RootedEmptyLineLayers ell
  links := ⟨fun link ↦ (Identity.equivFin link).elim0⟩

theorem equation588RootedEmptyLineData_wellFormed (ell : ℕ) :
    (equation588RootedEmptyLineData ell).WellFormed where
  linePathWellFormed := RawIncidence.emptyLineIncidence_linePathWellFormed
  atomsHaveTwoTopPorts := by
    intro atom
    exact (Identity.equivFin atom).elim0
  atomsHaveTwoBottomPorts := by
    intro atom
    exact (Identity.equivFin atom).elim0
  parentAcyclic := by
    intro atom _
    exact (Identity.equivFin atom).elim0
  layerWellFormed := equation588RootedEmptyLineLayers_wellFormed ell
  initialLinkWellFormed :=
    { linkEnds_injective := by
        intro link _ _
        exact (Identity.equivFin link).elim0
      ellLo_eq_one := by
        intro link
        exact (Identity.equivFin link).elim0
      endpoints_start_at_one := by
        intro link
        exact (Identity.equivFin link).elim0 }

/-- The unique raw particle-line identity. -/
def equation588RootedEmptyLine : RawIncidence.emptyLineIncidence.Line :=
  Identity.equivFin.symm ⟨0, Nat.zero_lt_one⟩

/-- The unique line is a literal root. -/
theorem equation588RootedEmptyLine_isRootLine (ell : ℕ) :
    (equation588RootedEmptyLineLayers ell).IsRootLine
      equation588RootedEmptyLine :=
  rfl

/-- Give the unique root the selected literal natural-number label. -/
def equation588RootedEmptyLineLabeling (label : ℕ) :
    LineLabeling RawIncidence.emptyLineIncidence ℕ where
  toEmbedding := ⟨fun _ ↦ label,
    fun first second _ ↦
      RawIncidence.emptyLineIncidence_line_subsingleton first second⟩

/-- The fully bundled one-root, one-empty-end labeled molecule. -/
def equation588RootedEmptyLineMolecule (ell label : ℕ) : LabeledMolecule where
  data := equation588RootedEmptyLineData ell
  wellFormed := equation588RootedEmptyLineData_wellFormed ell
  labels := equation588RootedEmptyLineLabeling label

@[simp] theorem equation588RootedEmptyLineMolecule_label
    (ell label : ℕ)
    (line : (equation588RootedEmptyLineMolecule ell label).data.incidence.Line) :
    (equation588RootedEmptyLineMolecule ell label).labels line = label :=
  rfl

theorem equation588RootedEmptyLineMolecule_rootLabelSet
    (ell label : ℕ) :
    (equation588RootedEmptyLineMolecule ell label).labels.rootLabelSet
        (equation588RootedEmptyLineMolecule ell label).data.layers =
      {label} := by
  classical
  ext current
  rw [LineLabeling.mem_rootLabelSet]
  constructor
  · rintro ⟨line, _hroot, hlabel⟩
    simpa using hlabel.symm
  · intro hcurrent
    rw [Finset.mem_singleton] at hcurrent
    subst current
    exact ⟨equation588RootedEmptyLine,
      equation588RootedEmptyLine_isRootLine ell, rfl⟩

/-- The raw incidence is a C-molecule vacuously, since it has no atoms. -/
theorem equation588RootedEmptyLineMolecule_isCMolecule (ell label : ℕ) :
    (equation588RootedEmptyLineMolecule ell label).data.IsCMolecule := by
  intro atom
  exact (Identity.equivFin atom).elim0

/-- Every exact complete component is the component of the unique root. -/
theorem equation588RootedEmptyLineMolecule_componentContainsRoot
    (ell label : ℕ)
    (component : Definition57ExactComponent
      (equation588RootedEmptyLineMolecule ell label)) :
    Definition57ExactComponentContainsRoot
      (equation588RootedEmptyLineMolecule ell label) component := by
  refine ⟨equation588RootedEmptyLine,
    equation588RootedEmptyLine_isRootLine ell, ?_⟩
  refine Quotient.inductionOn component ?_
  intro edge
  unfold definition57ExactComponentOfLine
  apply Quotient.sound
  have hedge :
      ((equation588RootedEmptyLineMolecule ell label).wellFormed
        |>.lineEndWellFormed.bottomEndOf equation588RootedEmptyLine).1 = edge :=
    RawIncidence.emptyLineIncidence_edge_subsingleton _ _
  subst edge
  exact Relation.EqvGen.refl _

/-- Every exact deleted cluster has particle number exactly one. -/
theorem equation588RootedEmptyLineMolecule_clusterParticleNumber_eq_one
    (ell label : ℕ)
    (cluster : Definition57ExactCluster
      (equation588RootedEmptyLineMolecule ell label)) :
    definition57ExactClusterParticleNumber
      (equation588RootedEmptyLineMolecule ell label) cluster = 1 := by
  have hpos := definition57ExactClusterParticleNumber_pos
    (equation588RootedEmptyLineMolecule ell label) cluster
  have hle := definition57ExactClusterParticleNumber_le_lineCount
    (equation588RootedEmptyLineMolecule ell label) cluster
  change definition57ExactClusterParticleNumber
      (equation588RootedEmptyLineMolecule ell label) cluster ≤ 1 at hle
  omega

/-- Every exact deleted cluster has no retained C-atom. -/
theorem equation588RootedEmptyLineMolecule_clusterCAtoms_eq_empty
    (ell label : ℕ)
    (cluster : Definition57ExactCluster
      (equation588RootedEmptyLineMolecule ell label)) :
    definition57ExactClusterCAtoms
      (equation588RootedEmptyLineMolecule ell label) cluster = ∅ := by
  classical
  apply Finset.eq_empty_of_forall_notMem
  intro atom _
  exact RawIncidence.emptyLineIncidence_atom_isEmpty.false atom.1

/-- Every exact deleted cluster has recollision number zero. -/
theorem equation588RootedEmptyLineMolecule_clusterRecollisionNumber_eq_zero
    (ell label : ℕ)
    (cluster : Definition57ExactCluster
      (equation588RootedEmptyLineMolecule ell label)) :
    definition57ExactClusterRecollisionNumber
      (equation588RootedEmptyLineMolecule ell label) cluster = 0 :=
  definition57ExactClusterRecollisionNumber_eq_zero_of_cAtoms_eq_empty
    (equation588RootedEmptyLineMolecule ell label) cluster
    (equation588RootedEmptyLineMolecule_clusterCAtoms_eq_empty ell label cluster)

/-- The exact per-cluster bounds reduce to `1 <= Lambda`; `Gamma` is
automatic because the recollision number is zero. -/
theorem equation588RootedEmptyLineMolecule_everyClusterWithinBounds
    (parameters : Definition57Parameters) (ell label : ℕ)
    (hLambda : 1 ≤ parameters.Lambda) :
    Definition57ExactEveryClusterWithinBounds parameters
      (equation588RootedEmptyLineMolecule ell label) := by
  intro cluster
  rw [equation588RootedEmptyLineMolecule_clusterParticleNumber_eq_one,
    equation588RootedEmptyLineMolecule_clusterRecollisionNumber_eq_zero]
  exact ⟨hLambda, by simp⟩

/-- Every exact complete component has exactly one deleted cluster. -/
theorem equation588RootedEmptyLineMolecule_componentClusterNumber_eq_one
    (ell label : ℕ)
    (component : Definition57ExactComponent
      (equation588RootedEmptyLineMolecule ell label)) :
    definition57ExactComponentClusterNumber
      (equation588RootedEmptyLineMolecule ell label) component = 1 :=
  definition57ExactComponentClusterNumber_eq_one_of_isCMolecule
    (equation588RootedEmptyLineMolecule ell label)
    (equation588RootedEmptyLineMolecule_isCMolecule ell label) component

/-- The auxiliary all-O-deleted cluster graph is a one-vertex, zero-edge
forest. -/
theorem equation588RootedEmptyLineMolecule_clusterGraphIsForest
    (ell label : ℕ) :
    Definition57ExactClusterGraphIsForest
      (equation588RootedEmptyLineMolecule ell label) := by
  let graph := (equation588RootedEmptyLineMolecule ell label).data.incidence
    |>.deletedClusterGraph
      (equation588RootedEmptyLineMolecule ell label).wellFormed.atomsHaveTwoBottomPorts
  apply graph.isForest_of_accountingCertificate
  refine
    { edgeVertex := fun edge ↦ (Identity.equivFin edge.1).elim0
      componentRoot := fun component ↦ Quotient.out component
      edgeVertex_injective := ?_
      componentRoot_component := ?_
      edgeVertex_ne_componentRoot := ?_ }
  · intro edge
    exact (Identity.equivFin edge.1).elim0
  · intro component
    exact Quotient.out_eq component
  · intro edge
    exact (Identity.equivFin edge.1).elim0

/-- The bundled molecule is an exact regular Definition-5.7 representative
at the arbitrary singleton root set whenever the strict component cap allows
its one exact cluster. -/
theorem equation588RootedEmptyLineMolecule_isExactFRepresentativeAtRoot
    (parameters : Definition57Parameters) (ell label : ℕ)
    (hell : 1 ≤ ell) (hLambda : 1 < parameters.Lambda) :
    Definition57ExactIsFRepresentativeAtRoot parameters ell {label}
      (equation588RootedEmptyLineMolecule ell label) := by
  constructor
  · exact ⟨hell, ⟨rfl, rfl⟩,
      equation588RootedEmptyLineMolecule_rootLabelSet ell label,
      equation588RootedEmptyLineMolecule_componentContainsRoot ell label,
      equation588RootedEmptyLineMolecule_everyClusterWithinBounds
        parameters ell label (Nat.le_of_lt hLambda),
      equation588RootedEmptyLineMolecule_clusterGraphIsForest ell label⟩
  · intro component
    rw [equation588RootedEmptyLineMolecule_componentClusterNumber_eq_one]
    exact hLambda

/-- The exact representative's unique root top end is nevertheless empty.
This is the formal single-piece non-implication boundary. -/
theorem equation588_exists_exactFRepresentativeAtRoot_with_empty_root_top
    (parameters : Definition57Parameters) (ell label : ℕ)
    (hell : 1 ≤ ell) (hLambda : 1 < parameters.Lambda) :
    ∃ (M : Definition57ExactFAtRoot parameters ell {label})
        (root : RootLine M.1.data.layers),
      M.1.data.incidence.edgeForm
          (rootLineEquivRootTopEnd M.1 root).1.1 = .emptyEnd := by
  let M : Definition57ExactFAtRoot parameters ell {label} :=
    ⟨equation588RootedEmptyLineMolecule ell label,
      equation588RootedEmptyLineMolecule_isExactFRepresentativeAtRoot
        parameters ell label hell hLambda⟩
  let root : RootLine M.1.data.layers :=
    ⟨equation588RootedEmptyLine, equation588RootedEmptyLine_isRootLine ell⟩
  exact ⟨M, root, rfl⟩

/-! ## Exact equation-(5.87) sequence obstruction -/

/-- The constant singleton-root sequence of rooted empty lines.  Its only
extra hypothesis is the literal strict Definition-5.7 component cap at each
selected layer. -/
def equation588RootedEmptyLineExactSequence
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (label : ℕ)
    (hLambda : ∀ k : PositiveCumulantLayerIndex ell.1,
      1 < parameters.Lambda k.1) :
    Equation587ExactRegularRepresentativeSequence parameters ell {label} where
  roots := fun _ ↦ {label}
  pieces := fun k ↦
    ⟨equation588RootedEmptyLineMolecule k.1 label,
      equation588RootedEmptyLineMolecule_isExactFRepresentativeAtRoot
        (parameters.definition57ParametersAt
          (equation587AmbientPositiveLayer ell k))
        k.1 label (Finset.mem_Icc.mp k.2).1 (by
          change 1 < parameters.Lambda k.1
          exact hLambda k)⟩
  rootDescends := fun k ↦ by
    have hroot := definition514RootDescendsIntoLabels_rootLabelSet
      (equation588RootedEmptyLineMolecule k.1 label)
    rw [equation588RootedEmptyLineMolecule_rootLabelSet] at hroot
    exact hroot
  terminalRoot_eq := rfl

/-- The exact sequence fields themselves do not imply matched-end
nonemptiness.  With at least two pieces, the constant rooted-empty-line
sequence has a canonical adjacent occurrence whose two matched source ends
are both empty. -/
theorem equation588_exists_exactSequence_interface_with_both_ends_empty
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (label : ℕ)
    (hell : 2 ≤ ell.1)
    (hLambda : ∀ k : PositiveCumulantLayerIndex ell.1,
      1 < parameters.Lambda k.1) :
    ∃ (sequence :
          Equation587ExactRegularRepresentativeSequence parameters ell {label})
        (interface : Equation588InterfaceOccurrence sequence),
      (sequence.pieces interface.1.1).1.data.incidence.edgeForm
          (equation588InterfaceLeftTopEnd sequence interface).1.1 =
        .emptyEnd ∧
      (sequence.pieces
        (equation588AdjacentInterfaceNext interface.1)).1.data.incidence.edgeForm
          (equation588InterfaceRightBottomEnd sequence interface).1.1 =
        .emptyEnd := by
  let sequence := equation588RootedEmptyLineExactSequence
    parameters ell label hLambda
  let first : PositiveCumulantLayerIndex ell.1 :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let interfaceIndex : Equation588AdjacentInterfaceIndex ell :=
    ⟨first, by
      dsimp only [first]
      omega⟩
  let root : RootLine (sequence.pieces first).1.data.layers :=
    ⟨equation588RootedEmptyLine, equation588RootedEmptyLine_isRootLine 1⟩
  let interface : Equation588InterfaceOccurrence sequence :=
    ⟨interfaceIndex, root⟩
  refine ⟨sequence, interface, ?_, ?_⟩
  · rfl
  · rfl

/-- Consequently, even a fully typed equation-(5.87) exact representative
sequence need not make every adjacent occurrence eligible for the literal
one-bond-per-interface replacement. -/
theorem equation588_exists_exactSequence_interface_not_endpointsNonempty
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (label : ℕ)
    (hell : 2 ≤ ell.1)
    (hLambda : ∀ k : PositiveCumulantLayerIndex ell.1,
      1 < parameters.Lambda k.1) :
    ∃ (sequence :
          Equation587ExactRegularRepresentativeSequence parameters ell {label})
        (interface : Equation588InterfaceOccurrence sequence),
      ¬ Equation588InterfaceEndpointsNonempty sequence interface := by
  obtain ⟨sequence, interface, hleft, _hright⟩ :=
    equation588_exists_exactSequence_interface_with_both_ends_empty
      parameters ell label hell hLambda
  exact ⟨sequence, interface,
    equation588Interface_not_endpointsNonempty_of_left_empty
      sequence interface hleft⟩

end

end Boltzmann.HardSphere
