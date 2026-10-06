module

public import Boltzmann.Molecule.OriginalLineSerialComponents

/-!
# Original line reconstruction from local port incidence data

This intermediate datum contains only complete atom, edge and port maps,
their local incidence laws, and same-line pairing at one atom. It contains
no line map and no global same-line kernel. Original line-path certificates
then recover the complete line map from the generated serial relation.
The Proposition 7.2 application must construct these local laws from its
actual code; they are not an assumed molecule reconstruction theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- Complete primitive maps with only local pairing information. The full
edge carrier includes empty edges even though they have no ports. -/
structure LocalPortIncidenceEquiv (source target : RawIncidence) where
  atomEquiv : source.Atom ≃ target.Atom
  edgeEquiv : source.Edge ≃ target.Edge
  portEquiv : source.Port ≃ target.Port
  portAtom_map : ∀ port, target.portAtom (portEquiv port) = atomEquiv (source.portAtom port)
  portEdge_map : ∀ port, target.portEdge (portEquiv port) = edgeEquiv (source.portEdge port)
  portSide_map : ∀ port, target.portSide (portEquiv port) = source.portSide port
  sameLineAtAtom : ∀ first second, source.portAtom first = source.portAtom second →
    (target.lineOfEdge (target.portEdge (portEquiv first)) =
        target.lineOfEdge (target.portEdge (portEquiv second)) ↔
      source.lineOfEdge (source.portEdge first) = source.lineOfEdge (source.portEdge second))

namespace LocalPortIncidenceEquiv

variable {source target : RawIncidence} (maps : LocalPortIncidenceEquiv source target)

/-- Local side incidence follows from the complete primitive maps. -/
theorem edgeAtAtomOnSide_iff (atom : source.Atom) (edge : source.Edge) (side : Side) :
    target.EdgeAtAtomOnSide (maps.atomEquiv atom) side (maps.edgeEquiv edge) ↔
      source.EdgeAtAtomOnSide atom side edge := by
  rw [target.edgeAtAtomOnSide_iff, source.edgeAtAtomOnSide_iff]
  constructor
  · rintro ⟨targetPort, atomAt, sideAt, edgeAt⟩
    obtain ⟨port, rfl⟩ := maps.portEquiv.surjective targetPort
    rw [maps.portAtom_map] at atomAt
    rw [maps.portSide_map] at sideAt
    rw [maps.portEdge_map] at edgeAt
    exact ⟨port, maps.atomEquiv.injective atomAt, sideAt, maps.edgeEquiv.injective edgeAt⟩
  · rintro ⟨port, atomAt, sideAt, edgeAt⟩
    exact ⟨maps.portEquiv port, (maps.portAtom_map port).trans (congrArg maps.atomEquiv atomAt),
      (maps.portSide_map port).trans sideAt,
      (maps.portEdge_map port).trans (congrArg maps.edgeEquiv edgeAt)⟩

/-- Original local seriality is both preserved and reflected. No global
same-line correspondence or line map is an input. -/
theorem serialAt_iff (atom : source.Atom) (first second : source.Edge) :
    target.SerialAt (maps.atomEquiv atom) (maps.edgeEquiv first) (maps.edgeEquiv second) ↔
      source.SerialAt atom first second := by
  have owners (bottom : source.EdgeAtAtomOnSide atom .bottom first)
      (top : source.EdgeAtAtomOnSide atom .top second) :
      target.lineOfEdge (maps.edgeEquiv first) = target.lineOfEdge (maps.edgeEquiv second) ↔
        source.lineOfEdge first = source.lineOfEdge second := by
    obtain ⟨p, pa, _, pe⟩ := (source.edgeAtAtomOnSide_iff atom .bottom first).mp bottom
    obtain ⟨q, qa, _, qe⟩ := (source.edgeAtAtomOnSide_iff atom .top second).mp top
    have paired := maps.sameLineAtAtom p q (pa.trans qa.symm)
    rwa [maps.portEdge_map, maps.portEdge_map, pe, qe] at paired
  constructor
  · rintro ⟨bottom, top, same⟩
    have originalBottom := (maps.edgeAtAtomOnSide_iff atom first .bottom).mp bottom
    have originalTop := (maps.edgeAtAtomOnSide_iff atom second .top).mp top
    exact ⟨originalBottom, originalTop, (owners originalBottom originalTop).mp same⟩
  · rintro ⟨bottom, top, same⟩
    exact ⟨(maps.edgeAtAtomOnSide_iff atom first .bottom).mpr bottom,
      (maps.edgeAtAtomOnSide_iff atom second .top).mpr top, (owners bottom top).mpr same⟩

/-- Existence of an original serial junction is exactly invariant. -/
theorem exists_serialAt_iff (first second : source.Edge) :
    (∃ atom, target.SerialAt atom (maps.edgeEquiv first) (maps.edgeEquiv second)) ↔
      ∃ atom, source.SerialAt atom first second := by
  constructor
  · rintro ⟨targetAtom, serial⟩
    obtain ⟨atom, rfl⟩ := maps.atomEquiv.surjective targetAtom
    exact ⟨atom, (maps.serialAt_iff atom first second).mp serial⟩
  · rintro ⟨atom, serial⟩
    exact ⟨maps.atomEquiv atom, (maps.serialAt_iff atom first second).mpr serial⟩

end LocalPortIncidenceEquiv
end Boltzmann.Molecule
