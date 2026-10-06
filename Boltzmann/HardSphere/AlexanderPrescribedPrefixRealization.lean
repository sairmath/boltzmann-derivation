module

public import Boltzmann.HardSphere.AlexanderPrescribedPrefixMolecule

/-!
# A constructed Definition 8.1 atom-submolecule realization

The literal retained-edge carrier is equivalent to exactly the target
edges having an actual port; vacant synthetic edges cannot enter that
carrier. Combining this map with the proved atom/port/side/serial maps and
the fully proved ambient-layer completion constructs the original
AtomSubmoleculeRealization structure, rather than accepting it as a premise.

This is the explicit AMBIENT-layer completion. It is not a physical
time-prefix reduction: its bounds are unchanged, and no event-time or
maximal-trajectory-piece correspondence is asserted or assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

variable {data : MoleculeData} {completed : AtomSubmolecule data}

/-- Retained original edges correspond exactly to target edges possessing
a real retained port, not to a cardinality-selected subset of target edges. -/
def incidentEdgeEquiv (data : MoleculeData) (completed : AtomSubmolecule data) :
    RetainedSubmoleculeEdge data completed ≃
      {edge : (incidence data completed).Edge //
        ∃ port : (incidence data completed).Port, (incidence data completed).portEdge port = edge} := by
  let assign : RetainedSubmoleculeEdge data completed →
      {edge : (incidence data completed).Edge //
        ∃ port : (incidence data completed).Port, (incidence data completed).portEdge port = edge} :=
    fun edge => ⟨edgeNaming data completed (.inl edge), by
      obtain ⟨port, edgeEq, inside⟩ := edge.2
      let retained : RetainedSubmoleculePort data completed := ⟨port, inside⟩
      exact ⟨portNaming data completed retained, (portEdge_eq_retained_iff retained edge).mpr edgeEq⟩⟩
  apply Equiv.ofBijective assign
  constructor
  · intro first second equal
    exact Sum.inl.inj ((edgeNaming data completed).injective (congrArg Subtype.val equal))
  · rintro ⟨edge, port, incident⟩
    let retained := (portNaming data completed).symm port
    have named : portNaming data completed retained = port :=
      (portNaming data completed).apply_symm_apply port
    refine ⟨retained.edge, Subtype.ext ?_⟩
    exact (portEdge_naming retained).symm.trans
      ((congrArg (incidence data completed).portEdge named).trans incident)

/-- The incidence-edge equivalence uses exactly the previously fixed
retained edge naming, including each distinct parallel edge identity. -/
@[simp] theorem incidentEdgeEquiv_apply_val (edge : RetainedSubmoleculeEdge data completed) :
    (incidentEdgeEquiv data completed edge).1 = edgeNaming data completed (.inl edge) := rfl

/-- Construct the EXISTING complete atom-submolecule realization for the
explicit ambient-layer completion. Only the actual parse and source
well-formedness are inputs; every target carrier law and certificate is proved. -/
def ambientLayerRealization
    {labels : NormalizedLineLabeling data.incidence}
    {word : List (Boltzmann.HardSphere.AlexanderBackwardPair data.incidence.lineCount)}
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    (source : data.WellFormed) :
    AtomSubmoleculeRealization data
      (ambientLayerMolecule parsed source.linePathWellFormed source.parentAcyclic) completed where
  ambientWellFormed := source
  targetWellFormed := ambientLayerMoleculeWellFormed parsed source
  atomEquiv := atomNaming data completed
  edgeEquiv := incidentEdgeEquiv data completed
  portEquiv := portNaming data completed
  lineSource line := line.1
  atomKind_map := atomKind_naming
  edgeForm_map := edgeForm_retained
  portEdge_map := portEdge_naming
  portAtom_map := portAtom_naming
  portSide_map := portSide_naming
  lineOfEdge_map := lineOfEdge_retained
  serialAt_map_iff := serialAt_retained_iff

end Boltzmann.Molecule.AlexanderPrescribedPrefix
