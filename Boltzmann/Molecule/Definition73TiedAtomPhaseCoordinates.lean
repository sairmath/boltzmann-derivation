module

public import Boltzmann.Molecule.Definition73TiedAtomIncomingLines
public import Boltzmann.Molecule.Definition73SelectedLinePhaseCoordinates

/-!
# Exact four-line phase coordinates at distinct equal-time atoms

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.5 and
7.3, with Remark 7.4, printed pages 26--27 and 64--65. The two
ordered incoming branches at each of two actual atoms define a literal
Fin-2-by-Fin-2 selection of ORIGINAL particle lines.

Strict parent-time order and equality of the two distinct atom times
derive injectivity of that selection, including every cross-atom pair.
The actual selected-line measurable chart therefore gives an exact
ordinary reference-volume factorization with the original complement.
No four-line chart, distinctness or coordinate alignment is supplied.

All real original times and both atom kinds are retained. This is a
REFERENCE volume identity; the complement is not integrated out or
normalized, and no actual history independence or time-nullity is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

variable {M : RawIncidence} {first second : M.Atom}

/-- First index selects the actual atom and second index its actual
ordered incoming branch. Every value is an original line owner. -/
def definition73TwoAtomIncomingLineSelection
    (firstPresentation : M.Definition73AtomBranchPresentation first)
    (secondPresentation : M.Definition73AtomBranchPresentation second)
    (index : Fin 2 × Fin 2) : M.Line :=
  if index.1 = 0 then
    if index.2 = 0 then M.lineOfEdge (M.portEdge firstPresentation.bottomFirst)
    else M.lineOfEdge (M.portEdge firstPresentation.bottomSecond)
  else
    if index.2 = 0 then M.lineOfEdge (M.portEdge secondPresentation.bottomFirst)
    else M.lineOfEdge (M.portEdge secondPresentation.bottomSecond)

/-- The four original ports are read in the literal two-atom, two-branch order. -/
theorem definition73TwoAtomIncomingLineSelection_readers
    (firstPresentation : M.Definition73AtomBranchPresentation first)
    (secondPresentation : M.Definition73AtomBranchPresentation second) :
    definition73TwoAtomIncomingLineSelection firstPresentation secondPresentation (0, 0) =
        M.lineOfEdge (M.portEdge firstPresentation.bottomFirst) ∧
    definition73TwoAtomIncomingLineSelection firstPresentation secondPresentation (0, 1) =
        M.lineOfEdge (M.portEdge firstPresentation.bottomSecond) ∧
    definition73TwoAtomIncomingLineSelection firstPresentation secondPresentation (1, 0) =
        M.lineOfEdge (M.portEdge secondPresentation.bottomFirst) ∧
    definition73TwoAtomIncomingLineSelection firstPresentation secondPresentation (1, 1) =
        M.lineOfEdge (M.portEdge secondPresentation.bottomSecond) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- All four selected coordinates are distinct, derived from actual
equal-time incidences and original within-atom branch distinctness. -/
theorem injective_definition73TwoAtomIncomingLineSelection_of_tied
    (hpath : M.LinePathWellFormed) (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    (different : first ≠ second) (equalTime : times first = times second)
    (firstPresentation : M.Definition73AtomBranchPresentation first)
    (secondPresentation : M.Definition73AtomBranchPresentation second) :
    Function.Injective
      (definition73TwoAtomIncomingLineSelection firstPresentation secondPresentation) := by
  let firstPair : M.BottomPortPair first :=
    ⟨firstPresentation.bottomFirst, firstPresentation.bottomSecond,
      firstPresentation.bottomFirst_ne_second, firstPresentation.bottomPortsAt_eq_pair⟩
  let secondPair : M.BottomPortPair second :=
    ⟨secondPresentation.bottomFirst, secondPresentation.bottomSecond,
      secondPresentation.bottomFirst_ne_second, secondPresentation.bottomPortsAt_eq_pair⟩
  have firstDistinct := firstPair.lineOfPortEdge_ne hpath
  have secondDistinct := secondPair.lineOfPortEdge_ne hpath
  have cross00 := hpath.definition73LineOfEdge_ne_of_tied_bottomIncidences times horder
    different equalTime (M.edgeAtAtomOnBottom_portEdge firstPresentation.bottomFirst_mem)
      (M.edgeAtAtomOnBottom_portEdge secondPresentation.bottomFirst_mem)
  have cross01 := hpath.definition73LineOfEdge_ne_of_tied_bottomIncidences times horder
    different equalTime (M.edgeAtAtomOnBottom_portEdge firstPresentation.bottomFirst_mem)
      (M.edgeAtAtomOnBottom_portEdge secondPresentation.bottomSecond_mem)
  have cross10 := hpath.definition73LineOfEdge_ne_of_tied_bottomIncidences times horder
    different equalTime (M.edgeAtAtomOnBottom_portEdge firstPresentation.bottomSecond_mem)
      (M.edgeAtAtomOnBottom_portEdge secondPresentation.bottomFirst_mem)
  have cross11 := hpath.definition73LineOfEdge_ne_of_tied_bottomIncidences times horder
    different equalTime (M.edgeAtAtomOnBottom_portEdge firstPresentation.bottomSecond_mem)
      (M.edgeAtAtomOnBottom_portEdge secondPresentation.bottomSecond_mem)
  rintro ⟨i, j⟩ ⟨k, l⟩ equal
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp_all [definition73TwoAtomIncomingLineSelection, firstPair, secondPair]

/-- The derived four-line selection has the genuine selected/complement
phase-volume chart, with scalar one and no discarded complementary mass. -/
theorem measurePreserving_definition73TiedAtomIncomingPhaseChart
    {d : ℕ} (hpath : M.LinePathWellFormed) (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    (different : first ≠ second) (equalTime : times first = times second)
    (firstPresentation : M.Definition73AtomBranchPresentation first)
    (secondPresentation : M.Definition73AtomBranchPresentation second) :
    let selected := definition73TwoAtomIncomingLineSelection firstPresentation secondPresentation
    let injective := injective_definition73TwoAtomIncomingLineSelection_of_tied
      hpath times horder different equalTime firstPresentation secondPresentation
    MeasurePreserving (definition73SelectedLinePhaseMeasurableEquiv (d := d) selected injective)
      (volume : Measure (Definition73LinePhaseConfiguration d M))
      ((volume : Measure ((Fin 2 × Fin 2) → PhasePoint d)).prod
        (volume : Measure ({line : M.Line // line ∉ Set.range selected} → PhasePoint d))) :=
  measurePreserving_definition73SelectedLinePhaseMeasurableEquiv
    (definition73TwoAtomIncomingLineSelection firstPresentation secondPresentation)
    (injective_definition73TwoAtomIncomingLineSelection_of_tied
      hpath times horder different equalTime firstPresentation secondPresentation)

end

end Boltzmann.Molecule
