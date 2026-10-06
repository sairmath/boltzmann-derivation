module

public import Boltzmann.Molecule.ActualZeroComponentPrefix
public import Boltzmann.Estimates.ActualRegularThinLayerConsumer

/-!
# The actual zero-thin atom-component count

Proposition 12.9(4), printed137--138 of arXiv:2408.07818v3. Read each
actual zero-thin component's representative atom through the literal cut
decoder and the actual prefix's retained-atom embedding. The resulting
original physical-layer atom-component map is injective: original bond
connectivity gives original line connectivity, the proved zero-fiber law
preserves that connectivity, and actual cut owners identify the terminal
atom components. The zero set is proved closed from its existing exact
zero criterion, without identifying an abstract index with a chosen
`def128ThinIndex` implementation.

The final original-source consumer retains the SAME constructed target,
prefix, index and all earlier conclusions, and adds the original zero
component count. No empty-line component is assigned a fictitious atom.
No legacy ambient-survivor deletion premise is used. Root incidence,
multi-layer exceptions and full P12.9 remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

private def c2624_readAtom (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds)
    (atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom) :
    M.data.incidence.AtomIn (M.data.layers.atomsAt layer) := by
  let current := (N.data.layerCutAtomEquivIdentity
    (AtomLayer.cast trace.bounds_eq layer)).symm atom
  refine ⟨trace.retainedAtomEmbedding current.val, ?_⟩
  apply (M.data.layers.mem_atomsAt layer _).mpr
  apply Subtype.ext
  obtain ⟨bounds, read⟩ := trace.atomLayer_retainedAtomEmbedding
  have readValue := congrArg Subtype.val (read current.val)
  have currentValue := congrArg Subtype.val
    ((N.data.layers.mem_atomsAt _ _).mp current.property)
  simp only [AtomLayer.val_cast] at readValue currentValue
  exact readValue.symm.trans currentValue

private def c2624_originalLine (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds)
    (atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom) :
    M.data.ExactLayerLine layer :=
  let original := c2624_readAtom M N trace layer atom
  let pair := M.data.incidence.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts original.val
  M.data.exactLayerLineOfAtomOnLine M.wellFormed layer original.val
    ((M.data.layers.mem_atomsAt layer original.val).mp original.property)
    (M.data.incidence.lineOfEdge (M.data.incidence.portEdge pair.first))
    (M.data.atomOnLine_lineOfEdge_portEdge pair.first_mem)

private theorem c2624_originalLine_incident (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds)
    (atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom) :
    M.data.incidence.AtomOnLine (c2624_readAtom M N trace layer atom).val
      (c2624_originalLine M N trace layer atom).val := by
  exact M.data.atomOnLine_lineOfEdge_portEdge
    (M.data.incidence.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts
      (c2624_readAtom M N trace layer atom).val).first_mem

private theorem c2624_mapped_cut_owner (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds)
    (atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom) :
    layerCutDefinition57ComponentEquiv N (AtomLayer.cast trace.bounds_eq layer)
        (N.data.exactLayerComponentOfLine (AtomLayer.cast trace.bounds_eq layer)
          (trace.exactLayerLineEquiv layer (c2624_originalLine M N trace layer atom))) =
      (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentOfAtom
        (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.atomsHaveTwoBottomPorts
        atom := by
  let finalLayer := AtomLayer.cast trace.bounds_eq layer
  let current := (N.data.layerCutAtomEquivIdentity finalLayer).symm atom
  let originalLine := c2624_originalLine M N trace layer atom
  have currentOn : N.data.incidence.AtomOnLine current.val
      (trace.exactLayerLineEquiv layer originalLine).val := by
    rw [trace.exactLayerLineEquiv_val]
    exact (trace.atomOnLine_retainedAtomEmbedding_iff current.val originalLine.val).mpr
      (c2624_originalLine_incident M N trace layer atom)
  have namedOn := (N.data.layerCutRawIncidence_atomOnLine_naming_iff N.wellFormed
    finalLayer (N.data.layerCutInitialLinkCount finalLayer) current
    (trace.exactLayerLineEquiv layer originalLine)).mpr currentOn
  have cutOn : (N.layerCut finalLayer).data.incidence.AtomOnLine atom
      (N.data.layerCutLineEquivIdentity finalLayer
        (trace.exactLayerLineEquiv layer originalLine)) := by
    change (N.data.layerCutRawIncidence N.wellFormed finalLayer
      (N.data.layerCutInitialLinkCount finalLayer)).AtomOnLine atom _
    simpa only [current, Equiv.apply_symm_apply] using namedOn
  rw [layerCutDefinition57ComponentEquiv_componentOfLine]
  exact definition57320_componentOfLine_eq_componentOfAtom_of_atomOnLine
    (N.layerCut finalLayer) atom _ cutOn

/-- Reuse the actual zero-fiber atom-component injection under exactly its
needed transport premise: from a mapped zero owner, ORIGINAL connectivity
maps forward along the SAME prefix line equivalence. Original zero
reflection and reverse connectivity are not required by this count proof.
Closedness and the representative injection remain proved here. Actual
single-layer and completed multi-layer consumers discharge the transport
premise with their already proved zero-component preservation laws. -/
theorem actual_zeroThin_bondComponentNumber_le_original_of_zeroFiber
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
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
          (AtomLayer.cast trace.bounds_eq layer) cluster) :
    (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.bondComponentNumber
        (Finset.univ.filter fun atom => index atom = 0) ≤
      M.data.incidence.bondComponentNumber (M.data.layers.atomsAt layer) := by
  classical
  let finalLayer := AtomLayer.cast trace.bounds_eq layer
  let cut := N.layerCut finalLayer
  let zeroSet : Finset cut.data.incidence.Atom := Finset.univ.filter fun atom => index atom = 0
  have closed : cut.data.incidence.def128ClosedIn zeroSet Finset.univ := by
    intro x hx y _ adjacent
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, (zeroCriterion y).mpr ?_⟩
    have owner : cut.data.incidence.moleculeComponentOfAtom
        cut.wellFormed.atomsHaveTwoBottomPorts x =
      cut.data.incidence.moleculeComponentOfAtom cut.wellFormed.atomsHaveTwoBottomPorts y :=
      definition57320_componentOfAtom_eq_of_bondAdjacent cut adjacent
    rw [← owner]
    exact (zeroCriterion x).mp (Finset.mem_filter.mp hx).2
  let toOriginal : cut.data.incidence.BondComponent zeroSet →
      M.data.incidence.BondComponent (M.data.layers.atomsAt layer) :=
    fun component => M.data.incidence.atomBondComponent (M.data.layers.atomsAt layer)
      (c2624_readAtom M N trace layer (Quotient.out component).val)
  have injective : Function.Injective toOriginal := by
    intro c c' same
    let x := (Quotient.out c).val
    let y := (Quotient.out c').val
    let a := c2624_originalLine M N trace layer x
    let b := c2624_originalLine M N trace layer y
    have xZero : index x = 0 := (Finset.mem_filter.mp (Quotient.out c).property).2
    have targetZero : ¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent finalLayer
        (N.data.exactLayerComponentOfLine finalLayer (trace.exactLayerLineEquiv layer a)),
        0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed finalLayer cluster := by
      have criterion := (zeroCriterion x).mp xZero
      rw [← c2624_mapped_cut_owner M N trace layer x, Equiv.symm_apply_apply] at criterion
      exact criterion
    have sourcePath : M.data.incidence.SameBondComponentWithin (M.data.layers.atomsAt layer)
        (c2624_readAtom M N trace layer x) (c2624_readAtom M N trace layer y) :=
      (M.data.incidence.bondComponentMk_eq_iff (M.data.layers.atomsAt layer) _ _).mp same
    have sourceOwner : M.data.exactLayerComponentOfLine layer a =
        M.data.exactLayerComponentOfLine layer b :=
      exactLayerComponentOfLine_eq_of_linesConnectedVia M.data M.wellFormed layer a b
        ⟨(c2624_readAtom M N trace layer x).val, (c2624_readAtom M N trace layer y).val,
          (c2624_readAtom M N trace layer x).property,
          (c2624_readAtom M N trace layer y).property,
          c2624_originalLine_incident M N trace layer x,
          c2624_originalLine_incident M N trace layer y, sourcePath⟩
    have targetPath := zeroFiber a targetZero b
      ((M.data.exactLayerComponentOfLine_eq_iff layer a b).mp sourceOwner)
    have targetOwner := (N.data.exactLayerComponentOfLine_eq_iff finalLayer _ _).mpr targetPath
    have cutOwner := congrArg (layerCutDefinition57ComponentEquiv N finalLayer) targetOwner
    rw [c2624_mapped_cut_owner M N trace layer x,
      c2624_mapped_cut_owner M N trace layer y] at cutOwner
    have wholeComponents : cut.data.incidence.def128CompOf Finset.univ x =
        cut.data.incidence.def128CompOf Finset.univ y := by
      rw [cut.wellFormed.def128CompOf_univ_eq_moleculeComponentAtoms x,
        cut.wellFormed.def128CompOf_univ_eq_moleculeComponentAtoms y, cutOwner]
    apply cut.data.incidence.def128_bondComponent_eq_of_compOf_eq zeroSet
    calc
      cut.data.incidence.def128CompOf zeroSet x =
          cut.data.incidence.def128CompOf Finset.univ x :=
        cut.data.incidence.def128_compOf_eq_of_closed (Finset.subset_univ _)
          closed (Quotient.out c).property
      _ = cut.data.incidence.def128CompOf Finset.univ y := wholeComponents
      _ = cut.data.incidence.def128CompOf zeroSet y :=
        (cut.data.incidence.def128_compOf_eq_of_closed (Finset.subset_univ _)
          closed (Quotient.out c').property).symm
  simp only [RawIncidence.bondComponentNumber, Fintype.card_eq_nat_card]
  exact Nat.card_le_card_of_injective toOriginal injective

/-- The zero fiber of the already constructed actual assignment has at
most the ORIGINAL physical layer's atom-bond component count. The supplied
criterion is exactly the proved output of the actual thin-layer producer;
closedness and the representative injection are proved here, not assumed. -/
theorem actual_zeroThin_bondComponentNumber_le_original
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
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
          (AtomLayer.cast trace.bounds_eq layer) cluster) :
    (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.bondComponentNumber
        (Finset.univ.filter fun atom => index atom = 0) ≤
      M.data.incidence.bondComponentNumber (M.data.layers.atomsAt layer) := by
  exact actual_zeroThin_bondComponentNumber_le_original_of_zeroFiber M N trace layer
    (fun a targetZero b connected =>
      ((trace.exactLayer_zero_component_preserved layer refines a targetZero).2 b).mp connected)
    index zeroCriterion

/-- The original full regular source constructs the SAME actual thin
assignment with all earlier conclusions and now the original zero-thin
atom-component count. The zero criterion is obtained from the existing
producer and immediately consumed; it is not an extra source hypothesis. -/
theorem exists_actualRegularThinLayerAssignment_zeroCount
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
        cut.data.incidence.bondComponentNumber (Finset.univ.filter fun atom => index atom = 0) ≤
          M.data.incidence.bondComponentNumber (M.data.layers.atomsAt layer) := by
  obtain ⟨N, trace, refines, targetFull, targetForest, count, labels,
    index, indexBound, cover, disjoint, forests, positiveCounts, order, zeroCriterion⟩ :=
    exists_actualRegularThinLayerAssignment M member full layer
  exact ⟨N, trace, refines, targetFull, targetForest, count, labels,
    index, indexBound, cover, disjoint, forests, positiveCounts, order, zeroCriterion,
    actual_zeroThin_bondComponentNumber_le_original M N trace layer refines index zeroCriterion⟩

end

end Boltzmann.HardSphere
