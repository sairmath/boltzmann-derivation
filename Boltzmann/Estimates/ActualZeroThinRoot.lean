module

public import Boltzmann.Estimates.ActualZeroThinCount
public import Boltzmann.Molecule.ActualZeroComponentRootIncidence

/-!
# The original crossing root meets the same actual zero-thin class

Proposition 12.9(6), printed137--138 of arXiv:2408.07818v3, proof Part 3.
An actual atom representative supplies an incident current occurring line;
its inverse under the SAME actual prefix anchors C2625's original root
producer. The produced root's actual incident atom has the same complete
cut owner. The proved zero criterion and closedness then place it in the
SAME queried zero-thin atom-bond class, not a different component.

The final original-source theorem calls the existing zero-count producer
once and keeps all its conclusions on the same target, trace and index.
Empty-line components are preserved; only atom-bearing quotient classes
are queried. Multi-layer assembly and exception counts remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

private def c2626_anchor (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds)
    (atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom) :
    M.data.ExactLayerLine layer :=
  let finalLayer := AtomLayer.cast trace.bounds_eq layer
  let current := (N.data.layerCutAtomEquivIdentity finalLayer).symm atom
  let pair := N.data.incidence.bottomPortPair N.wellFormed.atomsHaveTwoBottomPorts current.val
  (trace.exactLayerLineEquiv layer).symm
    (N.data.exactLayerLineOfAtomOnLine N.wellFormed finalLayer current.val
      ((N.data.layers.mem_atomsAt finalLayer current.val).mp current.property)
      (N.data.incidence.lineOfEdge (N.data.incidence.portEdge pair.first))
      (N.data.atomOnLine_lineOfEdge_portEdge pair.first_mem))

private theorem c2626_anchor_incident (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds)
    (atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom) :
    N.data.incidence.AtomOnLine
      ((N.data.layerCutAtomEquivIdentity (AtomLayer.cast trace.bounds_eq layer)).symm atom).val
      (trace.exactLayerLineEquiv layer (c2626_anchor M N trace layer atom)).val := by
  unfold c2626_anchor
  rw [Equiv.apply_symm_apply]
  exact N.data.atomOnLine_lineOfEdge_portEdge
    (N.data.incidence.bottomPortPair N.wellFormed.atomsHaveTwoBottomPorts
      ((N.data.layerCutAtomEquivIdentity (AtomLayer.cast trace.bounds_eq layer)).symm atom).val).first_mem

private theorem c2626_cut_owner_of_incident (N : LabeledMolecule)
    (layer : AtomLayer N.data.layers.bounds)
    (atom : N.data.incidence.AtomIn (N.data.layers.atomsAt layer))
    (line : N.data.ExactLayerLine layer) (incident : N.data.incidence.AtomOnLine atom.val line.val) :
    layerCutDefinition57ComponentEquiv N layer (N.data.exactLayerComponentOfLine layer line) =
      (N.layerCut layer).data.incidence.moleculeComponentOfAtom
        (N.layerCut layer).wellFormed.atomsHaveTwoBottomPorts
        (N.data.layerCutAtomEquivIdentity layer atom) := by
  rw [layerCutDefinition57ComponentEquiv_componentOfLine]
  apply definition57320_componentOfLine_eq_componentOfAtom_of_atomOnLine
    (N.layerCut layer) _ _
  change (N.data.layerCutRawIncidence N.wellFormed layer
    (N.data.layerCutInitialLinkCount layer)).AtomOnLine _ _
  exact (N.data.layerCutRawIncidence_atomOnLine_naming_iff N.wellFormed layer
    (N.data.layerCutInitialLinkCount layer) atom line).mpr incident

/-- The SAME queried zero-thin class contains a genuine atom on an
original crossing root. The only prefix input used from zero preservation
is forward transport of its actual line fiber; the root is constructed. -/
theorem actual_zeroThin_component_meets_original_root_of_zeroFiber
    {parameters : MoleculeData.Definition320Parameters}
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (member : MoleculeData.ExactIsFRepresentative parameters M ∨
      MoleculeData.ExactIsFErrorRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds)
    (zeroFiber : ∀ a : M.data.ExactLayerLine layer,
      (¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent
          (AtomLayer.cast trace.bounds_eq layer)
          (N.data.exactLayerComponentOfLine (AtomLayer.cast trace.bounds_eq layer)
            (trace.exactLayerLineEquiv layer a)),
        0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed
          (AtomLayer.cast trace.bounds_eq layer) cluster) →
      ∀ b : M.data.ExactLayerLine layer,
        M.data.ExactSameLayerComponent layer a b →
          N.data.ExactSameLayerComponent (AtomLayer.cast trace.bounds_eq layer)
            (trace.exactLayerLineEquiv layer a) (trace.exactLayerLineEquiv layer b))
    (index : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom → ℕ)
    (zeroCriterion : ∀ atom, index atom = 0 ↔
      ¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent
          (AtomLayer.cast trace.bounds_eq layer)
          ((layerCutDefinition57ComponentEquiv N (AtomLayer.cast trace.bounds_eq layer)).symm
            ((N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentOfAtom
              (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.atomsHaveTwoBottomPorts
              atom)),
        0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed
          (AtomLayer.cast trace.bounds_eq layer) cluster)
    (component : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.BondComponent
      (Finset.univ.filter fun atom => index atom = 0)) :
    ∃ root : M.data.ExactLayerLine layer, root.val ∈ M.data.layers.linesCrossingAt layer ∧
      ∃ atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.AtomIn
          (Finset.univ.filter fun atom => index atom = 0),
        (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.atomBondComponent
            (Finset.univ.filter fun atom => index atom = 0) atom = component ∧
        (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.AtomOnLine atom.val
          (N.data.layerCutLineEquivIdentity (AtomLayer.cast trace.bounds_eq layer)
            (trace.exactLayerLineEquiv layer root)) := by
  classical
  let finalLayer := AtomLayer.cast trace.bounds_eq layer
  let cut := N.layerCut finalLayer
  let zeroSet : Finset cut.data.incidence.Atom := Finset.univ.filter fun atom => index atom = 0
  let x := (Quotient.out component).val
  let current := (N.data.layerCutAtomEquivIdentity finalLayer).symm x
  let anchor := c2626_anchor M N trace layer x
  have anchorOn : N.data.incidence.AtomOnLine current.val
      (trace.exactLayerLineEquiv layer anchor).val :=
    c2626_anchor_incident M N trace layer x
  have anchorOwner : layerCutDefinition57ComponentEquiv N finalLayer
      (N.data.exactLayerComponentOfLine finalLayer (trace.exactLayerLineEquiv layer anchor)) =
      cut.data.incidence.moleculeComponentOfAtom cut.wellFormed.atomsHaveTwoBottomPorts x := by
    simpa only [current, Equiv.apply_symm_apply] using
      c2626_cut_owner_of_incident N finalLayer current _ anchorOn
  have zero : ¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent finalLayer
      (N.data.exactLayerComponentOfLine finalLayer (trace.exactLayerLineEquiv layer anchor)),
      0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed finalLayer cluster := by
    have criterion := (zeroCriterion x).mp (Finset.mem_filter.mp (Quotient.out component).property).2
    rw [← anchorOwner, Equiv.symm_apply_apply] at criterion
    exact criterion
  obtain ⟨root, crosses, ⟨targetAtom, inLayer, onRoot⟩, path⟩ :=
    trace.exists_original_root_incident_of_componentFiber M member layer anchor
      ⟨current.val, (N.data.layers.mem_atomsAt _ _).mp current.property, anchorOn⟩
      (zeroFiber anchor zero)
  let rootAtom : N.data.incidence.AtomIn (N.data.layers.atomsAt finalLayer) :=
    ⟨targetAtom, (N.data.layers.mem_atomsAt _ _).mpr inLayer⟩
  let y := N.data.layerCutAtomEquivIdentity finalLayer rootAtom
  have rootOn : N.data.incidence.AtomOnLine rootAtom.val
      (trace.exactLayerLineEquiv layer root).val := by
    simpa only [trace.exactLayerLineEquiv_val] using onRoot
  have rootOwner := c2626_cut_owner_of_incident N finalLayer rootAtom _ rootOn
  have cutOwners : cut.data.incidence.moleculeComponentOfAtom
      cut.wellFormed.atomsHaveTwoBottomPorts x =
      cut.data.incidence.moleculeComponentOfAtom cut.wellFormed.atomsHaveTwoBottomPorts y := by
    rw [← anchorOwner, ← rootOwner]
    exact congrArg (layerCutDefinition57ComponentEquiv N finalLayer)
      ((N.data.exactLayerComponentOfLine_eq_iff finalLayer _ _).mpr path)
  have yZero : index y = 0 := by
    apply (zeroCriterion y).mpr
    rw [← cutOwners]
    exact (zeroCriterion x).mp (Finset.mem_filter.mp (Quotient.out component).property).2
  have yMember : y ∈ zeroSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, yZero⟩
  have closed : cut.data.incidence.def128ClosedIn zeroSet Finset.univ := by
    intro u hu v _ adjacent
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, (zeroCriterion v).mpr ?_⟩
    have owners : cut.data.incidence.moleculeComponentOfAtom
        cut.wellFormed.atomsHaveTwoBottomPorts u =
      cut.data.incidence.moleculeComponentOfAtom cut.wellFormed.atomsHaveTwoBottomPorts v :=
      definition57320_componentOfAtom_eq_of_bondAdjacent cut adjacent
    rw [← owners]
    exact (zeroCriterion u).mp (Finset.mem_filter.mp hu).2
  have componentSets : cut.data.incidence.def128CompOf zeroSet x =
      cut.data.incidence.def128CompOf zeroSet y := by
    rw [cut.data.incidence.def128_compOf_eq_of_closed (Finset.subset_univ _)
        closed (Quotient.out component).property,
      cut.data.incidence.def128_compOf_eq_of_closed (Finset.subset_univ _) closed yMember,
      cut.wellFormed.def128CompOf_univ_eq_moleculeComponentAtoms x,
      cut.wellFormed.def128CompOf_univ_eq_moleculeComponentAtoms y, cutOwners]
  have yInComponent : y ∈ cut.data.incidence.def128CompOf zeroSet x := by
    rw [componentSets]
    exact cut.data.incidence.def128_self_mem_compOf yMember
  obtain ⟨hy, hx, connected⟩ := (cut.data.incidence.def128_mem_compOf zeroSet x y).mp yInComponent
  refine ⟨root, crosses, ⟨y, yMember⟩, ?_, ?_⟩
  · exact ((cut.data.incidence.bondComponentMk_eq_iff zeroSet _ _).mpr connected).trans
      (Quotient.out_eq component)
  · change (N.layerCut finalLayer).data.incidence.AtomOnLine y _
    change (N.data.layerCutRawIncidence N.wellFormed finalLayer
      (N.data.layerCutInitialLinkCount finalLayer)).AtomOnLine y _
    exact (N.data.layerCutRawIncidence_atomOnLine_naming_iff N.wellFormed finalLayer
      (N.data.layerCutInitialLinkCount finalLayer) rootAtom
      (trace.exactLayerLineEquiv layer root)).mpr rootOn

/-- Every actual zero-thin atom-bond component meets a SAME original
crossing root, through a real zero-index atom in that exact queried class.
Original regular/error membership supplies the root internally; the
already-proved zero criterion supplies closedness, not a new hypothesis. -/
theorem actual_zeroThin_component_meets_original_root
    {parameters : MoleculeData.Definition320Parameters}
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (member : MoleculeData.ExactIsFRepresentative parameters M ∨
      MoleculeData.ExactIsFErrorRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds) (refines : trace.IsExactLayerRefining layer)
    (index : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom → ℕ)
    (zeroCriterion : ∀ atom, index atom = 0 ↔
      ¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent
          (AtomLayer.cast trace.bounds_eq layer)
          ((layerCutDefinition57ComponentEquiv N (AtomLayer.cast trace.bounds_eq layer)).symm
            ((N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentOfAtom
              (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.atomsHaveTwoBottomPorts
              atom)),
        0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed
          (AtomLayer.cast trace.bounds_eq layer) cluster)
    (component : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.BondComponent
      (Finset.univ.filter fun atom => index atom = 0)) :
    ∃ root : M.data.ExactLayerLine layer, root.val ∈ M.data.layers.linesCrossingAt layer ∧
      ∃ atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.AtomIn
          (Finset.univ.filter fun atom => index atom = 0),
        (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.atomBondComponent
            (Finset.univ.filter fun atom => index atom = 0) atom = component ∧
        (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.AtomOnLine atom.val
          (N.data.layerCutLineEquivIdentity (AtomLayer.cast trace.bounds_eq layer)
            (trace.exactLayerLineEquiv layer root)) := by
  exact actual_zeroThin_component_meets_original_root_of_zeroFiber M N trace member layer
    (fun a targetZero b connected =>
      ((trace.exactLayer_zero_component_preserved layer refines a targetZero).2 b).mp connected)
    index zeroCriterion component

/-- The original full regular source constructs one SAME actual thin
assignment with its original zero count and a crossing root incident to
each exact zero-thin atom-bond class. No root witness or target-F condition
is added to the original hypotheses. -/
theorem exists_actualRegularThinLayerAssignment_zeroCount_root
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (full : M.data.IsFull) (layer : AtomLayer M.data.layers.bounds) :
    ∃ N : LabeledMolecule, ∃ trace : ODeletionPrefix M.data N.data,
      trace.IsExactLayerRefining layer ∧ N.data.IsFull ∧
      N.data.ExactLayerClusterGraphIsForest N.wellFormed
        (AtomLayer.cast trace.bounds_eq layer) ∧
      (trace.stepCount : ℤ) ≤ M.data.incidence.recollisionNumber
        M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) ∧
      (∀ line : M.data.incidence.Line,
        N.labels (trace.lineEquiv line) = M.labels line) ∧
      let finalLayer := AtomLayer.cast trace.bounds_eq layer
      let cut := N.layerCut finalLayer
      ∃ index : cut.data.incidence.Atom → ℕ,
        (∀ atom, index atom ≤ parameters.recollisionCap + 1) ∧
        ((Finset.range (parameters.recollisionCap + 2)).biUnion
          (fun k => Finset.univ.filter fun atom => index atom = k) = Finset.univ) ∧
        (∀ k k' : ℕ, k ≠ k' →
          Disjoint (Finset.univ.filter fun atom => index atom = k)
            (Finset.univ.filter fun atom => index atom = k')) ∧
        (∀ k : ℕ, cut.data.incidence.IsForestIn cut.wellFormed.bondOrientation
          (Finset.univ.filter fun atom => index atom = k)) ∧
        (∀ k : ℕ, 1 ≤ k →
          (cut.data.incidence.bondComponentNumber
            (Finset.univ.filter fun atom => index atom = k) : ℤ) ≤
              M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
                (M.data.layers.atomsAt layer)) ∧
        (∀ first second : cut.data.incidence.Atom,
          cut.data.incidence.Parent first second → ¬ index first < index second) ∧
        (∀ atom : cut.data.incidence.Atom, index atom = 0 ↔
          ¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent finalLayer
              ((layerCutDefinition57ComponentEquiv N finalLayer).symm
                (cut.data.incidence.moleculeComponentOfAtom
                  cut.wellFormed.atomsHaveTwoBottomPorts atom)),
            0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed
              finalLayer cluster) ∧
        (cut.data.incidence.bondComponentNumber (Finset.univ.filter fun atom => index atom = 0) ≤
          M.data.incidence.bondComponentNumber (M.data.layers.atomsAt layer)) ∧
        ∀ component : cut.data.incidence.BondComponent (Finset.univ.filter fun atom => index atom = 0),
          ∃ root : M.data.ExactLayerLine layer, root.val ∈ M.data.layers.linesCrossingAt layer ∧
            ∃ atom : cut.data.incidence.AtomIn (Finset.univ.filter fun atom => index atom = 0),
              cut.data.incidence.atomBondComponent (Finset.univ.filter fun atom => index atom = 0)
                  atom = component ∧
              cut.data.incidence.AtomOnLine atom.val
                (N.data.layerCutLineEquivIdentity finalLayer (trace.exactLayerLineEquiv layer root)) := by
  obtain ⟨N, trace, refines, targetFull, targetForest, count, labels,
    index, indexBound, cover, disjoint, forests, positiveCounts, order, zeroCriterion, zeroCount⟩ :=
    exists_actualRegularThinLayerAssignment_zeroCount M member full layer
  refine ⟨N, trace, refines, targetFull, targetForest, count, labels,
    index, indexBound, cover, disjoint, forests, positiveCounts, order, zeroCriterion, zeroCount, ?_⟩
  intro component
  exact actual_zeroThin_component_meets_original_root M N trace (Or.inl member)
    layer refines index zeroCriterion component

end

end Boltzmann.HardSphere
