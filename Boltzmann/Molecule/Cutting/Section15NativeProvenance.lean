module

public import Boltzmann.Molecule.Cutting.ToyCutMainReaders

/-!
# Original endpoint provenance for native Section 15 components

Source: Definitions 8.12, 8.16 and 9.4, printed pages 72--74 and 83--84.
The complete output and its common-source reader are unchanged. This
certificate records actual original edge and atom decoders and their
universal coordinate-copying laws. It contains no shape, goodness, count,
support restriction or integral assumption. The cut constructor uses the
existing literal cut decoders. Initial links are read on the ORIGINAL
molecule, so links crossing final components are not discarded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section

/-- Coordinate provenance on the complete actual output, including empty
edges. It is independent of any selected support or goodness condition. -/
structure Section15NativeReadOrigin (source : MoleculeData) (d : ℕ)
    (output : ToyCutReadOutput source.incidence d) where
  edges : output.1.incidence.Edge → source.incidence.Edge
  atoms : output.1.incidence.Atom → source.incidence.Atom
  phase : ∀ z edge, (output.2 z).1 edge = z.1 (edges edge)
  time : ∀ z atom, (output.2 z).2 atom = z.2 (atoms atom)

namespace Section15NativeReadOrigin

/-- The identity reader has the identity original carriers. -/
def initial (source : MoleculeData) (d : ℕ) :
    Section15NativeReadOrigin source d ⟨source, id⟩ where
  edges := id
  atoms := id
  phase _ _ := rfl
  time _ _ := rfl

/-- Compose the exact native cut edge/atom decoders with their existing
original decoders. Both free and fixed outputs, including empty edges,
are covered without postulating a new reader. -/
def cut {source : MoleculeData} {d : ℕ}
    {output : ToyCutReadOutput source.incidence d}
    (origin : Section15NativeReadOrigin source d output)
    (wf : output.1.WellFormed) (A : Finset output.1.incidence.Atom) (side : Bool) :
    Section15NativeReadOrigin source d
      ⟨output.1.toyCutOutput wf A side,
        output.1.toyCutOutputReader wf A side d ∘ output.2⟩ where
  edges edge := origin.edges (output.1.toyCutOutputEdgeOriginal wf A side edge)
  atoms atom := origin.atoms (output.1.toyCutOutputAtoms wf A side atom).val
  phase z edge := origin.phase z (output.1.toyCutOutputEdgeOriginal wf A side edge)
  time z atom := origin.time z (output.1.toyCutOutputAtoms wf A side atom).val

/-- Exact membership of the unordered pair in the original initial-link
structure. Two separate incidence tests would incorrectly admit a repeated
endpoint of a nondiagonal link; the full unordered pair is retained here. -/
def Linked {source : MoleculeData} {d : ℕ}
    {first second : ToyCutReadOutput source.incidence d}
    (left : Section15NativeReadOrigin source d first)
    (right : Section15NativeReadOrigin source d second)
    (edge : first.1.incidence.Edge) (other : second.1.incidence.Edge) : Prop :=
  ∃ a b : source.incidence.BottomEnd, ∃ link : source.incidence.Link,
    a.val = left.edges edge ∧ b.val = right.edges other ∧
      source.links.linkEnds link = s(a, b)

/-- An empty end is good precisely when its actual original endpoint
participates in some original initial link. Its partner need not lie in
this output or in an earlier output. -/
def InInitialLink {source : MoleculeData} {d : ℕ}
    {output : ToyCutReadOutput source.incidence d}
    (origin : Section15NativeReadOrigin source d output)
    (edge : output.1.incidence.Edge) : Prop :=
  ∃ a : source.incidence.BottomEnd, ∃ link : source.incidence.Link,
    a.val = origin.edges edge ∧ source.links.EndIncident link a

end Section15NativeReadOrigin

end
end Boltzmann.Molecule
