module

public import Boltzmann.Combinatorics.FiniteMultigraphIso
public import Boltzmann.Combinatorics.FiniteMultigraphInsertEdge
public import Mathlib.Logic.Equiv.Option

/-!
# Transporting one literal inserted edge through a graph isomorphism

The inserted edge is the SAME `none` identity on both sides. Every original
edge is retained under `some` and mapped by the original edge equivalence.
The vertex equivalence is unchanged, and the new endpoints are exactly
the images of the two original endpoints.

No distinctness, connectivity, cardinality or endpoint-alignment premise
is added. In particular, loops and parallel edge identities are retained.
This generic construction supplies only an exact graph representation;
it makes no assertion about collision occurrence, chronology or dynamics.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraphIso

noncomputable section

variable {Vertex Edge Vertex' Edge' : Type*}
    [Fintype Vertex] [Fintype Edge] [Fintype Vertex'] [Fintype Edge']
    {source : FiniteUndirectedMultigraph Vertex Edge}
    {target : FiniteUndirectedMultigraph Vertex' Edge'}

/-- Extend a genuine graph isomorphism by one literal edge. The new edge
maps to the new edge, and all original edge identities remain separate. -/
def insertEdge (iso : FiniteUndirectedMultigraphIso source target)
    (first second : Vertex) :
    FiniteUndirectedMultigraphIso
      (source.insertEdge first second)
      (target.insertEdge (iso.vertexEquiv first) (iso.vertexEquiv second)) where
  vertexEquiv := iso.vertexEquiv
  edgeEquiv := Equiv.optionCongr iso.edgeEquiv
  endpoints_map edge := by
    cases edge with
    | none => rfl
    | some edge => exact iso.endpoints_map edge

/-- Inserting the edge does not alter the original vertex equivalence. -/
theorem insertEdge_vertexEquiv (iso : FiniteUndirectedMultigraphIso source target)
    (first second : Vertex) :
    (iso.insertEdge first second).vertexEquiv = iso.vertexEquiv := rfl

/-- The exact edge equivalence is `Option` congruence of the original one. -/
theorem insertEdge_edgeEquiv (iso : FiniteUndirectedMultigraphIso source target)
    (first second : Vertex) :
    (iso.insertEdge first second).edgeEquiv = Equiv.optionCongr iso.edgeEquiv := rfl

/-- The inserted edge maps to the SAME inserted edge identity. -/
theorem insertEdge_edgeEquiv_none (iso : FiniteUndirectedMultigraphIso source target)
    (first second : Vertex) :
    (iso.insertEdge first second).edgeEquiv none = none := rfl

/-- Every retained edge maps through the SAME original edge equivalence. -/
theorem insertEdge_edgeEquiv_some (iso : FiniteUndirectedMultigraphIso source target)
    (first second : Vertex) (edge : Edge) :
    (iso.insertEdge first second).edgeEquiv (some edge) =
      some (iso.edgeEquiv edge) := rfl

/-- The inverse likewise preserves the inserted edge identity. -/
theorem insertEdge_edgeEquiv_symm_none (iso : FiniteUndirectedMultigraphIso source target)
    (first second : Vertex) :
    (iso.insertEdge first second).edgeEquiv.symm none = none := rfl

/-- The inverse retained-edge reader is the original inverse edge map. -/
theorem insertEdge_edgeEquiv_symm_some (iso : FiniteUndirectedMultigraphIso source target)
    (first second : Vertex) (edge : Edge') :
    (iso.insertEdge first second).edgeEquiv.symm (some edge) =
      some (iso.edgeEquiv.symm edge) := rfl

/-- When the supplied isomorphism fixes every vertex, insert the SAME
displayed endpoints in both graphs. The direct constructor avoids any
dependent transport of the target graph. -/
def insertEdge_fixedVertices
    {fixedTarget : FiniteUndirectedMultigraph Vertex Edge'}
    (iso : FiniteUndirectedMultigraphIso source fixedTarget)
    (fixed : iso.vertexEquiv = Equiv.refl Vertex) (first second : Vertex) :
    FiniteUndirectedMultigraphIso
      (source.insertEdge first second) (fixedTarget.insertEdge first second) where
  vertexEquiv := iso.vertexEquiv
  edgeEquiv := Equiv.optionCongr iso.edgeEquiv
  endpoints_map edge := by
    cases edge with
    | none =>
      change Sym2.mk first second = Sym2.map iso.vertexEquiv (Sym2.mk first second)
      simp only [fixed, Sym2.map_mk, Equiv.refl_apply]
    | some edge => exact iso.endpoints_map edge

/-- The fixed-vertex insertion retains the SAME original vertex map. -/
theorem insertEdge_fixedVertices_vertexEquiv
    {fixedTarget : FiniteUndirectedMultigraph Vertex Edge'}
    (iso : FiniteUndirectedMultigraphIso source fixedTarget)
    (fixed : iso.vertexEquiv = Equiv.refl Vertex) (first second : Vertex) :
    (iso.insertEdge_fixedVertices fixed first second).vertexEquiv = iso.vertexEquiv := rfl

/-- The fixed-vertex variant has the SAME literal `none`/`some` edge map
and inverse as the general insertion, with no equality cast on the carrier. -/
theorem insertEdge_fixedVertices_edgeEquiv
    {fixedTarget : FiniteUndirectedMultigraph Vertex Edge'}
    (iso : FiniteUndirectedMultigraphIso source fixedTarget)
    (fixed : iso.vertexEquiv = Equiv.refl Vertex) (first second : Vertex) :
    (iso.insertEdge_fixedVertices fixed first second).edgeEquiv =
      Equiv.optionCongr iso.edgeEquiv := rfl

end

end Boltzmann.Combinatorics.FiniteUndirectedMultigraphIso
