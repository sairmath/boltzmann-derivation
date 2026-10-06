module

public import Boltzmann.Molecule.ExactDefinition320

/-!
# Exact interfaces between adjacent occurrence layers

A literal line crosses one physical layer exactly when it occurs both
there and at the adjacent physical layer. The interface carrier retains
two exact occurring-line values together with equality of their underlying
raw line identities. No labels, counts, molecule cut, well-formedness,
nonempty-lifespan condition, representative predicate, or kernel is used.
The existing top-layer crossing/root predicate bridge also gives an exact
raw-identity-preserving carrier equivalence.
-/

@[expose] public section

/-!
Source: Definitions 3.1 and 3.18--3.20, printed pages 25--27 and
31--32, and the layer merge preceding (5.88), pages 57--58 with Figure 11,
of the locked arXiv:2408.07818v3 paper. This is an exact structural helper;
it does not assert a standalone cut molecule or the full (5.88) identity.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- Definition 3.18's literal crossing-line carrier at one physical layer. -/
abbrev ExactLayerCrossingLine (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :=
  {line : data.incidence.Line // line ∈ data.layers.linesCrossingAt layer}

/-- Two exact layer occurrences of the SAME raw line. Adjacency of the
layer indices is supplied only where a crossing equivalence is constructed. -/
abbrev ExactAdjacentLayerLinePair (data : MoleculeData)
    (layer next : AtomLayer data.layers.bounds) :=
  {pair : data.ExactLayerLine layer × data.ExactLayerLine next //
    pair.1.1 = pair.2.1}

/-- The strict finish inequality is exactly occurrence in both consecutive
physical layers, for arbitrary stored lifespans including reversed ones. -/
theorem lineCrossesAt_iff_occursAt_and_occursAt_next
    (data : MoleculeData) (layer next : AtomLayer data.layers.bounds)
    (hnext : layer.1 + 1 = next.1) (line : data.incidence.Line) :
    data.layers.LineCrossesAt line layer ↔
      data.layers.LineOccursAt line layer ∧ data.layers.LineOccursAt line next := by
  rw [data.layers.lineCrossesAt_iff_endpointIndex,
    data.layers.lineOccursAt_iff_endpointIndex,
    data.layers.lineOccursAt_iff_endpointIndex]
  omega

/-- Crossing lines correspond to exact same-raw-line pairs of consecutive
occurrences. Neither an interface label nor a cardinality selects the line. -/
def exactLayerCrossingLineEquivAdjacentPair
    (data : MoleculeData) (layer next : AtomLayer data.layers.bounds)
    (hnext : layer.1 + 1 = next.1) :
    data.ExactLayerCrossingLine layer ≃ data.ExactAdjacentLayerLinePair layer next where
  toFun crossing := by
    have occurs := (lineCrossesAt_iff_occursAt_and_occursAt_next
      data layer next hnext crossing.1).mp
        ((data.layers.mem_linesCrossingAt layer crossing.1).mp crossing.2)
    exact ⟨(⟨crossing.1, (data.layers.mem_linesOccurringAt layer crossing.1).mpr occurs.1⟩,
      ⟨crossing.1, (data.layers.mem_linesOccurringAt next crossing.1).mpr occurs.2⟩), rfl⟩
  invFun pair := by
    refine ⟨pair.1.1.1, (data.layers.mem_linesCrossingAt layer pair.1.1.1).mpr
      ((lineCrossesAt_iff_occursAt_and_occursAt_next
        data layer next hnext pair.1.1.1).mpr ⟨?_, ?_⟩)⟩
    · exact (data.layers.mem_linesOccurringAt layer pair.1.1.1).mp pair.1.1.2
    · rw [pair.2]
      exact (data.layers.mem_linesOccurringAt next pair.1.2.1).mp pair.1.2.2
  left_inv crossing := Subtype.ext rfl
  right_inv pair := by
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext rfl
    · exact Subtype.ext pair.2

@[simp] theorem exactLayerCrossingLineEquivAdjacentPair_lower
    (data : MoleculeData) (layer next : AtomLayer data.layers.bounds)
    (hnext : layer.1 + 1 = next.1)
    (crossing : data.ExactLayerCrossingLine layer) :
    (exactLayerCrossingLineEquivAdjacentPair
      data layer next hnext crossing).1.1.1 = crossing.1 := rfl

@[simp] theorem exactLayerCrossingLineEquivAdjacentPair_upper
    (data : MoleculeData) (layer next : AtomLayer data.layers.bounds)
    (hnext : layer.1 + 1 = next.1)
    (crossing : data.ExactLayerCrossingLine layer) :
    (exactLayerCrossingLineEquivAdjacentPair
      data layer next hnext crossing).1.2.1 = crossing.1 := rfl

@[simp] theorem exactLayerCrossingLineEquivAdjacentPair_symm_lower
    (data : MoleculeData) (layer next : AtomLayer data.layers.bounds)
    (hnext : layer.1 + 1 = next.1)
    (pair : data.ExactAdjacentLayerLinePair layer next) :
    ((exactLayerCrossingLineEquivAdjacentPair
      data layer next hnext).symm pair).1 = pair.1.1.1 := rfl

theorem exactLayerCrossingLineEquivAdjacentPair_symm_upper
    (data : MoleculeData) (layer next : AtomLayer data.layers.bounds)
    (hnext : layer.1 + 1 = next.1)
    (pair : data.ExactAdjacentLayerLinePair layer next) :
    ((exactLayerCrossingLineEquivAdjacentPair
      data layer next hnext).symm pair).1 = pair.1.2.1 := pair.2

/-- The already proved top crossing/root iff restricts the identity raw
line map to the two literal carriers; it is not a new lifespan assumption. -/
def exactTopLayerCrossingLineEquivRootLine (data : MoleculeData) :
    data.ExactLayerCrossingLine data.layers.bounds.top ≃ RootLine data.layers :=
  Equiv.subtypeEquivRight fun line =>
    (data.layers.mem_linesCrossingAt data.layers.bounds.top line).trans
      (data.layers.lineCrossesAt_top_iff_isRootLine line)

@[simp] theorem exactTopLayerCrossingLineEquivRootLine_val
    (data : MoleculeData)
    (crossing : data.ExactLayerCrossingLine data.layers.bounds.top) :
    (exactTopLayerCrossingLineEquivRootLine data crossing).1 = crossing.1 := rfl

@[simp] theorem exactTopLayerCrossingLineEquivRootLine_symm_val
    (data : MoleculeData) (root : RootLine data.layers) :
    ((exactTopLayerCrossingLineEquivRootLine data).symm root).1 = root.1 := rfl

end

end Boltzmann.Molecule.MoleculeData
