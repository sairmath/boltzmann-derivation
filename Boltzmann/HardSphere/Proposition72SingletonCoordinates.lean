module

public import Boltzmann.HardSphere.Proposition72BoundedLayerCode
public import Boltzmann.Molecule.Cutting.Prop123Components

/-!
# Original singleton-layer incidence coordinates

The complete original molecule is presented directly in its literal sole
layer, without renumbering the physical interval. Every atom and line is
retained. Existing empty-edge owner injectivity and the clause-B induced
empty-root theorem bound the original empty-edge coordinate by crossings.
These readers apply in particular to the already defined single-layer T
family, whose original carrier bounds will be reused separately.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
noncomputable section

variable (M : LabeledMolecule)
variable (singleton : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi)

include singleton

/-- Every physical layer is the same literal original top layer. -/
theorem proposition72Singleton_layer_eq_top (layer : AtomLayer M.data.layers.bounds) :
    layer = M.data.layers.bounds.top := by
  apply Subtype.ext
  change layer.1 = M.data.layers.bounds.ellHi
  have lower := layer.lower_le
  have upper := layer.le_upper
  omega

/-- Every original atom occurs at the sole original layer. -/
theorem proposition72Singleton_allAtoms (atom : M.data.incidence.Atom) :
    atom ∈ M.data.layers.atomsAt M.data.layers.bounds.top :=
  (M.data.layers.mem_atomsAt _ atom).mpr
    (proposition72Singleton_layer_eq_top M singleton (M.data.layers.atomLayer atom))

/-- Every original line, including empty lines, occurs at the sole layer. -/
theorem proposition72Singleton_allLines (line : M.data.incidence.Line) :
    line ∈ M.data.layers.linesOccurringAt M.data.layers.bounds.top := by
  apply (M.data.layers.mem_linesOccurringAt _ line).mpr
  have start := proposition72Singleton_layer_eq_top M singleton (M.data.layers.startLayer line)
  have coverage := M.data.layers.allParticleLinesHaveNonemptyLifespan_of_ellLo_eq_ellHi singleton line
  rw [start] at coverage
  exact ⟨by rw [start], coverage⟩

/-- The original molecule itself supplies the complete singleton presentation;
the original physical index and complete original carriers are unchanged. -/
def proposition72SingletonPresentation : Proposition72SingleLayerPresentation :=
  ⟨M, M.data.layers.bounds.top, proposition72Singleton_allAtoms M singleton⟩

/-- The incidence code's atom index is exactly the original total atom count. -/
theorem proposition72SingletonPresentation_atoms :
    (proposition72SingletonPresentation M singleton).incidenceCode.1.1 = M.data.incidence.atomCount := by
  change Fintype.card (M.data.incidence.AtomIn (M.data.layers.atomsAt M.data.layers.bounds.top)) = _
  rw [← Fintype.card_congr (proposition72AllLayerAtomEquiv M M.data.layers.bounds.top
    (proposition72Singleton_allAtoms M singleton)), Identity.card]

/-- The extra-edge index retains the original sole-layer recollision number. -/
theorem proposition72SingletonPresentation_extra :
    (proposition72SingletonPresentation M singleton).incidenceCode.1.2.1 =
      (M.layerRecollisionNumber M.data.layers.bounds.top).toNat := rfl

variable (clauseB : M.data.Definition320ClauseBAt M.wellFormed M.data.layers.bounds.top)

private theorem originalEmpty_isInducedEmpty (edge : Proposition72EmptyEdge M) :
    M.data.IsInducedEmptyLineAt M.data.layers.bounds.top (M.data.incidence.lineOfEdge edge.1) := by
  refine ⟨proposition72Singleton_allLines M singleton _, ?_⟩
  rintro ⟨atom, _, onLine⟩
  have member := (M.data.incidence.mem_atomsOnLine _ atom).mpr onLine
  rw [M.data.atomsOnLine_lineOfEdge_eq_empty_of_emptyEnd M.wellFormed edge.2] at member
  exact Finset.notMem_empty _ member

/-- Every original empty-edge identity injects into its original crossing
line. Existing uniqueness of empty edges on one line supplies injectivity. -/
def proposition72SingletonEmptyEdgeEmbedding :
    Proposition72EmptyEdge M ↪ M.data.ExactLayerCrossingLine M.data.layers.bounds.top where
  toFun edge := ⟨M.data.incidence.lineOfEdge edge.1,
    M.data.crossesAt_of_isInducedEmptyLineAt M.wellFormed M.data.layers.bounds.top clauseB _
      (originalEmpty_isInducedEmpty M singleton edge)⟩
  inj' first second same := Subtype.ext
    (M.data.lineOfEdge_injOn_emptyEnds M.wellFormed first.2 second.2 (congrArg Subtype.val same))

include clauseB

/-- The direct original singleton reader has the same complete empty-count
budget as the layer-cut reader, including all atom-free source lines. -/
theorem proposition72SingletonPresentation_empty_le_crossing :
    (proposition72SingletonPresentation M singleton).incidenceCode.2 ≤
      M.layerCrossingNumber M.data.layers.bounds.top := by
  calc
    _ ≤ Fintype.card (M.data.ExactLayerCrossingLine M.data.layers.bounds.top) :=
      Fintype.card_le_of_injective _ (proposition72SingletonEmptyEdgeEmbedding M singleton clauseB).injective
    _ = _ := Fintype.card_coe _

end
end Boltzmann.HardSphere
