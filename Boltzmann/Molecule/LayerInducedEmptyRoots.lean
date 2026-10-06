module

public import Boltzmann.Molecule.LayerOccurrenceInterfaces

/-!
# Induced empty lines are roots of their physical layer

Definition 3.20(1b), printed pages 31--32, forces every occurring line
which meets no atom of that layer to cross the layer. The other alternative
would connect it to a crossing line through an actual atom of the same
layer, contradicting the defining empty-line condition.

The existing `IsInducedEmptyLineAt` predicate is used unchanged. The line
need not be globally atom-free, and crossing one physical layer does not
assert that it is a root of the whole molecule. This supplies the local-root
property needed for an induced zero-port empty-end branch, without assuming
or constructing a standalone layer molecule.
-/

@[expose] public section

/-!
Source: Definition 3.1, pages 25--27; Definitions 3.18--3.20, pages 31--32;
and the layer merge preceding (5.88), pages 57--58 with Figure 11, of the
locked arXiv:2408.07818v3 paper. Retained edge forms additionally use the
ordinary sub-molecule rule in Definition 8.1(3), pages 67--68, not the
separate asymmetric operation of Definition 8.3. Full reverse coverage
and a standalone well-formed temporal layer molecule remain unproved.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- An induced empty line crosses its layer by the actual first clause of
Definition 3.20(1b), without a global atom-free assumption. -/
theorem crossesAt_of_isInducedEmptyLineAt (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (clauseB : data.Definition320ClauseBAt h layer)
    (line : data.incidence.Line) (hempty : data.IsInducedEmptyLineAt layer line) :
    line ∈ data.layers.linesCrossingAt layer := by
  rcases clauseB.1 line hempty.1 with ⟨rootLine, _, connected⟩ | crossing
  · exact False.elim (hempty.2 connected.first_intersects)
  · exact crossing

/-- The local-root property holds for every arbitrary source-exact F
representative, by its stored clause (1b) at the selected layer. -/
theorem exactIsFRepresentative_crossesAt_of_isInducedEmptyLineAt
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds) (line : M.data.incidence.Line)
    (hempty : M.data.IsInducedEmptyLineAt layer line) :
    line ∈ M.data.layers.linesCrossingAt layer :=
  M.data.crossesAt_of_isInducedEmptyLineAt M.wellFormed layer
    (hF.2.2.2.2.1 layer) line hempty

/-- Every literal induced-empty-line identity embeds into the complete
crossing-line carrier, retaining the original raw line. This is not an
equivalence: crossing lines may contain layer atoms. -/
def inducedEmptyLineEmbeddingCrossing (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (clauseB : data.Definition320ClauseBAt h layer) :
    {line : data.incidence.Line // data.IsInducedEmptyLineAt layer line} ↪
      data.ExactLayerCrossingLine layer where
  toFun line := ⟨line.1,
    data.crossesAt_of_isInducedEmptyLineAt h layer clauseB line.1 line.2⟩
  inj' _ _ same := Subtype.ext
    (congrArg (fun line : data.ExactLayerCrossingLine layer => line.1) same)

/-- The embedding changes only the proof of membership, not raw identity. -/
@[simp] theorem inducedEmptyLineEmbeddingCrossing_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (clauseB : data.Definition320ClauseBAt h layer)
    (line : {line : data.incidence.Line // data.IsInducedEmptyLineAt layer line}) :
    (data.inducedEmptyLineEmbeddingCrossing h layer clauseB line).1 =
      line.1 := rfl

end

end Boltzmann.Molecule.MoleculeData
