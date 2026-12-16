module

public import Boltzmann.Molecule.PhysicalCollisionWordAtomPresentation
public import Boltzmann.HardSphere.RegularStrictCollisionEventEnumeration
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# The constructed incidence has the literal physical collision-word graph

Locked source: arXiv:2408.07818v3, Definitions 3.1, 3.7--3.9
and 4.3, printed pages 25--28 and 35. The original lineCollisionGraph
uses a classically selected bottom-port pair. Its endpoints are proved
equal to the constructor's SAME physical event pair, independent of that
selection. The graph isomorphism uses the exact line and event naming
equivalences, retaining isolated particles and repeated-pair edge identities.

This is the actual graph of the newly constructed raw incidence, with
atom arity proved rather than supplied. It is not a line-path, layer,
recollision-bound or topological-reduction existence theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics
noncomputable section

variable {N : ℕ}
variable (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})

/-- The intrinsic chosen bottom pair has the exact original physical
endpoints. The only possible ambiguity is the simultaneous swap. -/
theorem physicalCollisionWordRawIncidence_lineEndpoints
    (event : Fin word.length) :
    (physicalCollisionWordRawIncidence word).lineEndpoints
      (physicalCollisionWordRawIncidence_atomsHaveTwoBottomPorts word)
      (physicalCollisionWordAtomEquivIdentity word event) =
    Sym2.mk
      (physicalCollisionWordLineEquivIdentity word (word.get event).1.1)
      (physicalCollisionWordLineEquivIdentity word (word.get event).1.2) := by
  let incidence := physicalCollisionWordRawIncidence word
  let pair := incidence.bottomPortPair
    (physicalCollisionWordRawIncidence_atomsHaveTwoBottomPorts word)
    (physicalCollisionWordAtomEquivIdentity word event)
  let presentation := physicalCollisionWordAtomBranchPresentation word event
  have firstOptions := presentation.bottom_exhaustive pair.first pair.first_mem
  have secondOptions := presentation.bottom_exhaustive pair.second pair.second_mem
  change Sym2.mk (incidence.lineOfEdge (incidence.portEdge pair.first))
    (incidence.lineOfEdge (incidence.portEdge pair.second)) = _
  rcases firstOptions with first | first <;> rcases secondOptions with second | second
  · exact False.elim (pair.first_ne_second (first.trans second.symm))
  · rw [first, second]
    change Sym2.mk
      (incidence.lineOfEdge (incidence.portEdge
        (physicalCollisionWordPortEquivIdentity word (event, false, .bottom))))
      (incidence.lineOfEdge (incidence.portEdge
        (physicalCollisionWordPortEquivIdentity word (event, true, .bottom)))) = _
    rw [physicalCollisionWordRawIncidence_port_owner,
      physicalCollisionWordRawIncidence_port_owner]
    rfl
  · rw [first, second]
    change Sym2.mk
      (incidence.lineOfEdge (incidence.portEdge
        (physicalCollisionWordPortEquivIdentity word (event, true, .bottom))))
      (incidence.lineOfEdge (incidence.portEdge
        (physicalCollisionWordPortEquivIdentity word (event, false, .bottom)))) = _
    rw [physicalCollisionWordRawIncidence_port_owner,
      physicalCollisionWordRawIncidence_port_owner]
    exact Sym2.eq_swap
  · exact False.elim (pair.first_ne_second (first.trans second.symm))

/-- Exact graph correspondence uses the original naming maps on BOTH
carriers, not an isomorphism chosen from matching vertex/edge counts. -/
def physicalCollisionWordRawIncidence_graphIso :
    FiniteUndirectedMultigraphIso
      ((physicalCollisionWordRawIncidence word).lineCollisionGraph
        (physicalCollisionWordRawIncidence_atomsHaveTwoBottomPorts word))
      (orderedPhysicalCollisionWordGraph word) where
  vertexEquiv := (physicalCollisionWordLineEquivIdentity word).symm
  edgeEquiv := (physicalCollisionWordAtomEquivIdentity word).symm
  endpoints_map := by
    intro atom
    obtain ⟨event, rfl⟩ := (physicalCollisionWordAtomEquivIdentity word).surjective atom
    change Sym2.mk (word.get ((physicalCollisionWordAtomEquivIdentity word).symm
      (physicalCollisionWordAtomEquivIdentity word event))).1.1
      (word.get ((physicalCollisionWordAtomEquivIdentity word).symm
        (physicalCollisionWordAtomEquivIdentity word event))).1.2 =
      Sym2.map (physicalCollisionWordLineEquivIdentity word).symm
        ((physicalCollisionWordRawIncidence word).lineEndpoints
          (physicalCollisionWordRawIncidence_atomsHaveTwoBottomPorts word)
          (physicalCollisionWordAtomEquivIdentity word event))
    rw [physicalCollisionWordRawIncidence_lineEndpoints, Sym2.map_mk]
    simp only [Equiv.symm_apply_apply]

/-- Every named physical particle goes back to that SAME particle. -/
theorem physicalCollisionWordRawIncidence_graphIso_vertex_naming (particle : Fin N) :
    (physicalCollisionWordRawIncidence_graphIso word).vertexEquiv
      (physicalCollisionWordLineEquivIdentity word particle) = particle :=
  (physicalCollisionWordLineEquivIdentity word).symm_apply_apply _

/-- Every named collision goes back to its SAME original word index. -/
theorem physicalCollisionWordRawIncidence_graphIso_edge_naming (event : Fin word.length) :
    (physicalCollisionWordRawIncidence_graphIso word).edgeEquiv
      (physicalCollisionWordAtomEquivIdentity word event) = event :=
  (physicalCollisionWordAtomEquivIdentity word).symm_apply_apply _

end

end Boltzmann.Molecule
