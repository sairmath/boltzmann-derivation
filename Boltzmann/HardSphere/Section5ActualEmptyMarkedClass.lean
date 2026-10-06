module

public import Boltzmann.HardSphere.Section5ActualNextLayerScalars
public import Boltzmann.HardSphere.Section5EmptyCComplement
public import Boltzmann.HardSphere.Definition57ExactRegularParticleBound

/-!
# The original marked class carrier at empty roots

The genuine regular particle bound forces every representative at empty
roots to have no particle lines. All other incidence carriers are then
empty by well-formedness. Hence the original eligible AnyRoot class fiber
contains exactly the original empty marked class. This is the structural
input for the empty-cumulant readback; it does not replace the raw sum by
a normalized definition or assert its integral value.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical Boltzmann.Molecule
open Definition514MarkedExactFAtRootIso

noncomputable section

private theorem no_lines {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactFAtRoot parameters ell ∅) : IsEmpty M.1.data.incidence.Line := by
  have bound := definition57ExactFAtRoot_particleLineNumber_le M
  simp only [Finset.card_empty, zero_mul, Nat.le_zero,
    RawIncidence.particleLineNumber_eq_lineCount] at bound
  refine ⟨fun line => ?_⟩
  have range := line.val.isLt
  omega

private theorem no_edges (M : LabeledMolecule) [IsEmpty M.data.incidence.Line] :
    IsEmpty M.data.incidence.Edge :=
  ⟨fun edge => isEmptyElim (M.data.incidence.lineOfEdge edge)⟩

private theorem no_ports (M : LabeledMolecule) [IsEmpty M.data.incidence.Line] :
    IsEmpty M.data.incidence.Port := by
  letI := no_edges M
  exact ⟨fun port => isEmptyElim (M.data.incidence.portEdge port)⟩

private theorem no_atoms (M : LabeledMolecule) [IsEmpty M.data.incidence.Line] :
    IsEmpty M.data.incidence.Atom := by
  letI := no_ports M
  refine ⟨fun atom => ?_⟩
  have positive : 0 < (M.data.incidence.topPortsAt atom).card := by
    rw [M.wellFormed.atomsHaveTwoTopPorts atom]
    decide
  obtain ⟨port, _⟩ := Finset.card_pos.mp positive
  exact isEmptyElim port

private theorem no_links (M : LabeledMolecule) [IsEmpty M.data.incidence.Line] :
    IsEmpty M.data.incidence.Link := by
  letI := no_edges M
  refine ⟨fun link => ?_⟩
  have pair := M.data.links.linkEnds link
  induction pair using Sym2.inductionOn with
  | _ first second => exact isEmptyElim first.1

private theorem bounds_ext (first second : LayerBounds)
    (lower : first.ellLo = second.ellLo) (upper : first.ellHi = second.ellHi) :
    first = second := by
  cases first
  cases second
  cases lower
  cases upper
  rfl

private def empty_iso {parameters : Definition57Parameters} {ell : ℕ}
    (source target : Definition57ExactFAtRoot parameters ell ∅) :
    LabeledMoleculeIso source.1 target.1 := by
  letI := no_lines source
  letI := no_lines target
  letI := no_edges source.1
  letI := no_edges target.1
  letI := no_ports source.1
  letI := no_ports target.1
  letI := no_atoms source.1
  letI := no_atoms target.1
  letI := no_links source.1
  letI := no_links target.1
  have bounds : source.1.data.layers.bounds = target.1.data.layers.bounds := by
    exact bounds_ext _ _ (source.2.1.2.1.1.trans target.2.1.2.1.1.symm)
      (source.2.1.2.1.2.trans target.2.1.2.1.2.symm)
  exact {
    dataIso := {
      incidenceIso := {
        atomEquiv := Equiv.equivOfIsEmpty _ _
        edgeEquiv := Equiv.equivOfIsEmpty _ _
        portEquiv := Equiv.equivOfIsEmpty _ _
        lineEquiv := Equiv.equivOfIsEmpty _ _
        linkEquiv := Equiv.equivOfIsEmpty _ _
        atomKind_map := fun atom => isEmptyElim atom
        edgeForm_map := fun edge => isEmptyElim edge
        portEdge_map := fun port => isEmptyElim port
        portAtom_map := fun port => isEmptyElim port
        portSide_map := fun port => isEmptyElim port
        lineOfEdge_map := fun edge => isEmptyElim edge }
      bounds_eq := bounds
      atomLayer_map := fun atom => isEmptyElim atom
      startLayer_map := fun line => isEmptyElim line
      finishLayer_map := fun line => isEmptyElim line
      linkEnds_map := fun link => isEmptyElim link }
    rootLabel_map := fun line => isEmptyElim line }

/-- The actual empty marked representative in the original positive layer. -/
def actualEmptyMarkedRepresentative (parameters : Definition57Parameters) {ell : ℕ}
    (positive : 1 ≤ ell) (two : 2 ≤ parameters.Lambda) :
    Definition514MarkedExactFAtRoot parameters ell ∅ := by
  let M := emptyCComplement positive ∅
  have conditions := emptyCComplement_conditions positive ∅ parameters two
  have absent (line : M.molecule.data.incidence.Line) : False := by
    have member := (M.molecule.labels.mem_labelSet (M.molecule.labels line)).mpr ⟨line, rfl⟩
    rw [conditions.1] at member
    exact Finset.notMem_empty _ member
  letI : IsEmpty M.molecule.data.incidence.Line := ⟨absent⟩
  letI := no_edges M.molecule
  have noComponent (component : Definition57ExactComponent M.molecule) : False := by
    induction component using Quotient.inductionOn with
    | _ edge => exact isEmptyElim edge
  refine ⟨⟨M.molecule, ?_⟩, ∅, Finset.empty_subset _⟩
  exact ⟨⟨positive, ⟨rfl, rfl⟩, conditions.2.2.2.2.1,
    fun component => (noComponent component).elim, conditions.2.2.2.2.2,
    cMolecule_exactClusterGraphIsForest M.molecule conditions.2.1⟩,
    fun component => (noComponent component).elim⟩

/-- The genuine original eligible class at empty roots, built from the
existing physical empty-word molecule in the same positive layer. -/
def actualEmptyEligibleMarkedClass (parameters : Definition57Parameters) {ell : ℕ}
    (positive : 1 ≤ ell) (two : 2 ≤ parameters.Lambda) :
    {class_ : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell class_ = ∅ ∧
        Definition514Equation561RetainedClassEligible parameters ell class_} := by
  let marked := actualEmptyMarkedRepresentative parameters positive two
  refine ⟨definition514AnyRootMarkedExactFClass parameters ell ⟨∅, marked⟩, rfl,
    ⟨⟨∅, marked⟩, rfl, marked.previousLabels_subset, ?_⟩⟩
  letI := no_lines marked.molecule
  intro line
  exact isEmptyElim line

/-- There is only one ORIGINAL marked class at empty roots. In particular,
the raw empty-cumulant class sum has exactly one term; no target value is
inserted into its definition. -/
theorem actualEmptyEligibleMarkedClass_unique
    (parameters : Definition57Parameters) {ell : ℕ}
    (positive : 1 ≤ ell) (two : 2 ≤ parameters.Lambda)
    (retained : {class_ : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell class_ = ∅ ∧
        Definition514Equation561RetainedClassEligible parameters ell class_}) :
    retained = actualEmptyEligibleMarkedClass parameters positive two := by
  apply Subtype.ext
  obtain ⟨representative, same, _⟩ := retained.2.2
  have roots : representative.rootLabels = ∅ := by
    exact (congrArg (definition514AnyRootMarkedExactFClassRootLabels parameters ell) same).trans
      retained.2.1
  rcases representative with ⟨labels, marked⟩
  dsimp only at roots
  subst labels
  rw [← same]
  apply Quotient.sound
  letI := no_lines marked.molecule
  exact ⟨{
    moleculeIso := empty_iso marked.molecule (actualEmptyMarkedRepresentative parameters positive two).molecule
    previous_mem_map := fun line => isEmptyElim line }⟩

/-- The original raw sum at empty roots reads its sole genuine class term.
The value of that actual integral is left intact. -/
theorem actualNextLayerRawCumulant_empty_eq_class
    (parameters : Definition57Parameters) {ell : ℕ}
    (ellPositive : 1 ≤ ell) (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d ∅) :
    actualNextLayerRawCumulant parameters ell two hd positive tau fA cumulant ∅ z =
      actualEligibleMarkedClassOrbitScalar (actualEmptyEligibleMarkedClass parameters ellPositive two)
        two hd positive tau fA cumulant.coherent z := by
  unfold actualNextLayerRawCumulant
  apply tsum_eq_single (actualEmptyEligibleMarkedClass parameters ellPositive two)
  intro other different
  exact (different (actualEmptyEligibleMarkedClass_unique parameters ellPositive two other)).elim

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
