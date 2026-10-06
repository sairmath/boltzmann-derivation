module

public import Boltzmann.HardSphere.Section5CreationTraceOriginalClocks

/-!
# Original physical pairs of every atom in a creation trace

Both retained C atoms and inserted O atoms read their original unordered
particle-line pairs through the exact complete-deletion line equivalence.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Definition510CreationTrace
open Classical Boltzmann.Molecule
noncomputable section

variable {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {G : Finset (Definition510PossibleOverlap base)} {schedule : Definition510OverlapSchedule base G}
  {target : LabeledMolecule} (trace : Definition510CreationTrace base G schedule target)

/-- The original physical pair attached to each entry of the mixed catalogue. -/
def originalLinePair (base : Definition55FullOneLayerCMolecule N ell)
    (G : Finset (Definition510PossibleOverlap base)) :
    base.1.data.incidence.Atom ⊕ G → Sym2 base.1.data.incidence.Line :=
  Sum.elim (base.1.data.incidence.lineEndpoints base.1.wellFormed.atomsHaveTwoBottomPorts)
    (fun overlap => Sym2.mk (base.1.data.incidence.lineOfEdge overlap.1.firstEdge)
      (base.1.data.incidence.lineOfEdge overlap.1.secondEdge))

/-- C-atom physical pairs are preserved by the existing deletion atom and line maps. -/
theorem cAtom_linePair (atom : target.data.incidence.CAtom) :
    Sym2.map trace.allODeletion.lineEquiv
        (target.data.incidence.lineEndpoints target.wellFormed.atomsHaveTwoBottomPorts atom.1) =
      base.1.data.incidence.lineEndpoints base.1.wellFormed.atomsHaveTwoBottomPorts
        (trace.allODeletion.cAtomEquiv atom).1 := by
  apply Sym2.ext
  intro line
  obtain ⟨original, rfl⟩ := trace.allODeletion.lineEquiv.surjective line
  simp only [Sym2.mem_map, Equiv.apply_eq_iff_eq, exists_eq_right]
  rw [target.data.incidence.mem_lineEndpoints_iff_atomOnLine target.wellFormed.linePathWellFormed
      target.wellFormed.atomsHaveTwoTopPorts target.wellFormed.atomsHaveTwoBottomPorts,
    base.1.data.incidence.mem_lineEndpoints_iff_atomOnLine base.1.wellFormed.linePathWellFormed
      base.1.wellFormed.atomsHaveTwoTopPorts base.1.wellFormed.atomsHaveTwoBottomPorts]
  exact (trace.allODeletion.cAtomOnLine_map_iff atom original).symm

/-- O-atom physical pairs are the owners of the two literal edges of its original tag. -/
theorem oAtom_linePair (atom : target.data.incidence.OAtom) :
    Sym2.map trace.allODeletion.lineEquiv
        (target.data.incidence.lineEndpoints target.wellFormed.atomsHaveTwoBottomPorts atom.1) =
      Sym2.mk (base.1.data.incidence.lineOfEdge (trace.canonicalTargetOAtomEquivSet atom).1.firstEdge)
        (base.1.data.incidence.lineOfEdge (trace.canonicalTargetOAtomEquivSet atom).1.secondEdge) := by
  have mapped := congrArg (Sym2.map base.1.data.incidence.lineOfEdge)
    (trace.canonicalTargetOAtomEquivSet_bottomEdgePair_map atom)
  simp only [definition510OAtomBottomEdgePair, Sym2.map_mk] at mapped
  have owner (edge : target.data.incidence.Edge) :
      trace.allODeletion.lineEquiv (target.data.incidence.lineOfEdge edge) =
        base.1.data.incidence.lineOfEdge (trace.edgeToBase edge) := by
    rw [trace.allODeletion_lineEquiv]
    exact lineToStartEquiv_lineOfEdge trace.chain edge
  simpa only [RawIncidence.lineEndpoints, Sym2.map_mk, owner] using mapped

/-- Every target atom's physical pair is determined by its original mixed catalogue entry. -/
theorem linePair_originalAtomEquiv (atom : target.data.incidence.Atom) :
    Sym2.map trace.allODeletion.lineEquiv
        (target.data.incidence.lineEndpoints target.wellFormed.atomsHaveTwoBottomPorts atom) =
      originalLinePair base G (trace.originalAtomEquiv atom) := by
  cases kind : target.data.incidence.atomKind atom with
  | C =>
      rw [trace.originalAtomEquiv_cAtom ⟨atom, kind⟩]
      exact trace.cAtom_linePair ⟨atom, kind⟩
  | O =>
      rw [trace.originalAtomEquiv_oAtom ⟨atom, kind⟩]
      exact trace.oAtom_linePair ⟨atom, kind⟩

/-- The mixed catalogue retains the original C/O mark. -/
theorem kind_originalAtomEquiv (atom : target.data.incidence.Atom) :
    Sum.elim (fun _ => AtomKind.C) (fun _ => AtomKind.O) (trace.originalAtomEquiv atom) =
      target.data.incidence.atomKind atom := by
  cases kind : target.data.incidence.atomKind atom with
  | C => rw [trace.originalAtomEquiv_cAtom ⟨atom, kind⟩]; rfl
  | O => rw [trace.originalAtomEquiv_oAtom ⟨atom, kind⟩]; rfl

end
end Boltzmann.HardSphere.Definition510CreationTrace
