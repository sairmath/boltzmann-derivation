module

public import Boltzmann.HardSphere.Section5MarkedActualIntrinsicForest
public import Boltzmann.HardSphere.ExactDefinition57Definition320Bridge
public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterEdgeOnLine
public import Boltzmann.HardSphere.Definition514ProjectedCarrierPrimitives
public import Boltzmann.Molecule.AllODeletionNormalForm
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# The actual AL-prime multiplier in the connected single-O native row

The original marked slot's physical root line and complete component connectivity
force every original line through its sole O-atom. Its own complete deletion
and the established physical terminal map therefore leave exactly the two
edges read by that atom's original bottom pair. The intrinsic forest theorem
then puts every actual possible overlap in the original selection forest.
Consequently the slot's recomputed AL-prime is empty and its complete actual
noninteraction multiplier is one on every physical input.

These are the actual factors needed by the signed single-O native source.
The explicit connectivity condition also applies to the residual slot: an
atom count of one alone does not discard its possible empty spectators.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualSingleOAllowed

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
open Section5ActualAE.Topological
open scoped NNReal BigOperators

noncomputable section

@[reducible] private def overlapFintype (M : LabeledMolecule) :
    Fintype (Definition510LabeledPossibleOverlap M) := Fintype.ofFinite _
attribute [local instance] overlapFintype

variable {N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (H : Finset ℕ) (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)

private abbrev retained := (canonicalSourceSplit split).retainedOwnerMolecule small
private abbrev Part := Option (Definition514SingleRoot (retained split small) H)
private abbrev localM (part : Part split small H) :=
  definition514ActualComponentOneLayerMolecule (retained split small) H part

private theorem only_atom (part : Part split small H)
    (one : (localM split small H part).molecule.data.incidence.atomCount = 1)
    (first second : (localM split small H part).molecule.data.incidence.Atom) :
    second = first := by
  have cardinal : Fintype.card (localM split small H part).molecule.data.incidence.Atom = 1 := by
    simpa only [Identity.card] using one
  obtain ⟨_chosen, unique⟩ := Fintype.card_eq_one_iff.mp cardinal
  exact (unique second).trans (unique first).symm

variable (part : Part split small H)
  (one : (localM split small H part).molecule.data.incidence.atomCount = 1)
  (atom : Definition57LayerOAtom (localM split small H part))
  (rootLine : (localM split small H part).molecule.data.incidence.Line)
  (connected : ∀ line : (localM split small H part).molecule.data.incidence.Line,
    definition57ExactComponentOfLine (localM split small H part).molecule
      rootLine =
    definition57ExactComponentOfLine (localM split small H part).molecule line)

include one atom rootLine connected

private theorem source_atomOnLine
    (line : (localM split small H part).molecule.data.incidence.Line) :
    (localM split small H part).molecule.data.incidence.AtomOnLine atom.1.1 line := by
  let M := (localM split small H part).molecule
  let ports := M.data.incidence.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts atom.1.1
  let first := M.data.incidence.lineOfEdge (M.data.incidence.portEdge ports.first)
  have firstOn : M.data.incidence.AtomOnLine atom.1.1 first :=
    ⟨ports.first, ((M.data.incidence.mem_bottomPortsAt atom.1.1 ports.first).mp ports.first_mem).1, rfl⟩
  have same : definition57ExactComponentOfLine M first = definition57ExactComponentOfLine M line :=
    (connected first).symm.trans (connected line)
  rcases (definition57320_componentOfLine_eq_iff_eq_or_linesConnectedVia
    (localM split small H part).isSingleLayerAt first line).mp same with equal | linked
  · exact equal ▸ firstOn
  · obtain ⟨_, other, _, _, _, onLine, _⟩ := linked
    simpa only [only_atom split small H part one atom.1.1 other] using onLine

private theorem source_line_cases
    (line : (localM split small H part).molecule.data.incidence.Line) :
    let M := (localM split small H part).molecule
    let ports := M.data.incidence.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts atom.1.1
    line = M.data.incidence.lineOfEdge (M.data.incidence.portEdge ports.first) ∨
      line = M.data.incidence.lineOfEdge (M.data.incidence.portEdge ports.second) := by
  let M := (localM split small H part).molecule
  have member : line ∈ M.data.incidence.linesAtAtom atom.1.1 :=
    (M.data.incidence.mem_linesAtAtom atom.1.1 line).mpr
      (source_atomOnLine split small H part one atom rootLine connected line)
  rw [M.data.incidence.linesAtAtom_eq_bottomLinesAtAtom M.wellFormed.linePathWellFormed
    M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts atom.1.1,
    M.data.incidence.bottomLinesAtAtom_eq_pair M.wellFormed.atomsHaveTwoBottomPorts atom.1.1] at member
  simpa only [Finset.mem_insert, Finset.mem_singleton] using member

include roots

/-- The sole original O-atom's own actual terminal pair contains every
edge of precisely the physical C-base used by this slot's AL-prime. -/
theorem actualSingleO_terminalPair_exhausts
    (edge : (markedActualCBase (canonicalSourceSplit split) small H part).data.incidence.Edge) :
    edge ∈ markedActualTerminalOAtomPair split small H roots part atom := by
  let M := (localM split small H part).molecule
  let deleted := markedActualDeletion split small H roots part
  let base := markedActualCBase (canonicalSourceSplit split) small H part
  let iso : RawIncidenceIso deleted.target.incidence base.data.incidence :=
    (markedActualTerminalPhysicalIso split small H roots part).dataIso.incidenceIso
  have noC (other : M.data.incidence.Atom) : M.data.incidence.atomKind other ≠ .C := by
    intro kind
    have original : M.data.incidence.atomKind atom.1.1 = .C := by
      simpa only [only_atom split small H part one atom.1.1 other] using kind
    rw [atom.1.2] at original
    cases original
  letI : IsEmpty deleted.target.incidence.Atom := ⟨fun other => by
    let original := deleted.deletion.cAtomEquiv.symm ⟨other, deleted.deletion.target_isCMolecule other⟩
    exact noC original.1 original.2⟩
  letI : IsEmpty base.data.incidence.Atom := ⟨fun other => isEmptyElim (iso.atomEquiv.symm other)⟩
  have singleton (line : base.data.incidence.Line) :
      base.data.incidence.edgesOfLine line =
        {(base.wellFormed.linePathWellFormed.lineEnds.bottomEndOf line).1} := by
    rcases base.wellFormed.linePathWellFormed.formsPath line with empty | nonempty
    · exact empty.2
    · obtain ⟨other, _walk, _certificate⟩ := nonempty.2.2
      exact isEmptyElim other
  have endpoint (other : base.data.incidence.Edge) :
      other = (base.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
        (base.data.incidence.lineOfEdge other)).1 := by
    have member := base.data.incidence.mem_edgesOfLine_owner other
    rw [singleton] at member
    exact Finset.mem_singleton.mp member
  have ownerInjective : Function.Injective base.data.incidence.lineOfEdge := by
    intro first second same
    calc
      first = (base.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
        (base.data.incidence.lineOfEdge first)).1 := endpoint first
      _ = (base.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
        (base.data.incidence.lineOfEdge second)).1 :=
        congrArg (fun line => (base.wellFormed.linePathWellFormed.lineEnds.bottomEndOf line).1) same
      _ = second := (endpoint second).symm
  let edgeMap : M.data.incidence.Edge → base.data.incidence.Edge := fun original =>
    iso.edgeEquiv (definition57AllODeletionEdgeMap deleted.deletion original)
  let lineMap : M.data.incidence.Line ≃ base.data.incidence.Line :=
    deleted.deletion.lineEquiv.trans iso.lineEquiv
  have owner (original : M.data.incidence.Edge) :
      base.data.incidence.lineOfEdge (edgeMap original) = lineMap (M.data.incidence.lineOfEdge original) :=
    (iso.lineOfEdge_map _).trans
      (congrArg iso.lineEquiv (definition57AllODeletion_lineOfEdge_map deleted.deletion original))
  let ports := M.data.incidence.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts atom.1.1
  let line := lineMap.symm (base.data.incidence.lineOfEdge edge)
  have read : lineMap line = base.data.incidence.lineOfEdge edge := lineMap.apply_symm_apply _
  have cases : edge = edgeMap (M.data.incidence.portEdge ports.first) ∨
      edge = edgeMap (M.data.incidence.portEdge ports.second) := by
    rcases source_line_cases split small H part one atom rootLine connected line with first | second
    · left
      apply ownerInjective
      rw [owner]
      exact read.symm.trans (congrArg lineMap first)
    · right
      apply ownerInjective
      rw [owner]
      exact read.symm.trans (congrArg lineMap second)
  unfold markedActualTerminalOAtomPair
  rw [definition510OAtomBottomEdgePair_eq_pair _ _ atom.1 ports, Sym2.map_mk, Sym2.mem_iff]
  change edge = edgeMap (M.data.incidence.portEdge ports.first) ∨
    edge = edgeMap (M.data.incidence.portEdge ports.second)
  exact cases

/-- Every actual possible-overlap identity is supplied by the same slot's
own O-atom, so its independently induced original forest is the full set. -/
theorem actualSingleO_selectionForest_eq_univ :
    (markedActualSelectionForest (canonicalSourceSplit split) small H part).1 = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro overlap
  apply (markedActualSelectionForest_mem_iff_ownOAtom split small H roots part overlap).mpr
  refine ⟨atom, ?_⟩
  exact sym2_eq_pair_of_distinct_mem
    (actualSingleO_terminalPair_exhausts split small H roots part one atom rootLine connected overlap.1.1.1)
    (actualSingleO_terminalPair_exhausts split small H roots part one atom rootLine connected overlap.1.1.2)
    overlap.1.edges_ne

/-- The slot's original recomputed AL-prime contains no residual pair. -/
theorem actualSingleO_allowedPrime_eq_empty :
    markedActualAllowedPrime (canonicalSourceSplit split) small H part = ∅ := by
  have forest := actualSingleO_selectionForest_eq_univ split small H roots part one atom rootLine connected
  simp [markedActualAllowedPrime, penroseAllowedPrime, penroseAllowedSet, forest]

/-- The complete actual AL-prime multiplier is neutral on every original
physical input, with the original parameters and physical slot unchanged. -/
theorem actualSingleO_allowedMultiplier {d : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : ℝ≥0)
    (initial : Definition51FullConfiguration d N) :
    markedActualAllowedMultiplier (canonicalSourceSplit split) small H hd positive tau initial part = 1 := by
  have empty := actualSingleO_allowedPrime_eq_empty split small H roots part one atom rootLine connected
  simp only [markedActualAllowedMultiplier, empty, Finset.prod_empty]

end
end Boltzmann.HardSphere.Section14ActualSingleOAllowed
