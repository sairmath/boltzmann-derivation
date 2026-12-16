module

public import Boltzmann.HardSphere.Section5FullBoundedMarkedSupport
public import Boltzmann.HardSphere.Section5Equation588CoherentInterfaces
public import Boltzmann.HardSphere.Definition514MarkedDataIsoWeight
public import Boltzmann.Molecule.Definition71IsomorphismInvariance

/-!
# Marked input transport from the actual coherent interfaces

For every positive layer after the first, the preceding-root marking is
exactly the range of the adjacent line interface. Its existing commuting
square therefore transports that marking in both directions. At the first
layer, the original pregluing condition identifies the marking with the
initial-link support, which the actual molecule-data isomorphism preserves.

Thus coherent changes of a pregluing representative produce the marked
data isomorphisms needed by the existing integral naturality theorems.
Intermediate literal label sets may change; no equality of those sets or
additional marking-preservation premise is introduced. This construction
does not itself prove Penrose covariance or the iterated class-sum identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5Equation588

open Boltzmann.Molecule Classical
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private theorem incoming_forward
    {source target : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (iso : CoherentIso source target)
    (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
    (line : (source.pieces next).1.data.incidence.Line)
    (member : (source.pieces next).1.labels line ∈ source.roots (equation587CurrentRootIndex current)) :
    (target.pieces next).1.labels ((iso.pieceIso next).incidenceIso.lineEquiv line) ∈
      target.roots (equation587CurrentRootIndex current) := by
  let selected : {line : (source.pieces next).1.data.incidence.Line //
      line ∈ (source.pieces next).1.labels.linesLabeledBy
        (source.roots (equation587CurrentRootIndex current))} :=
    ⟨line, ((source.pieces next).1.labels.mem_linesLabeledBy _ _).mpr member⟩
  obtain ⟨root, names⟩ := (source.interfaceLineEquiv current next adjacent).surjective selected
  have original : (source.interfaceLineEquiv current next adjacent root).1 = line :=
    congrArg Subtype.val names
  rw [← original, iso.compatible current next adjacent root]
  exact ((target.pieces next).1.labels.mem_linesLabeledBy _ _).mp
    (target.interfaceLineEquiv current next adjacent ((iso.pieceIso current).rootLineEquiv root)).2

private theorem label_mem_initial_iff (M : LabeledMolecule) (line : M.data.incidence.Line) :
    M.labels line ∈ initialLinkLabelSet M ↔ M.data.LineHasInitialLink M.wellFormed line := by
  constructor
  · intro member
    obtain ⟨other, linked, equal⟩ := (mem_initialLinkLabelSet M (M.labels line)).mp member
    exact M.labels.injective equal ▸ linked
  · intro linked
    exact (mem_initialLinkLabelSet M (M.labels line)).mpr ⟨line, linked, rfl⟩

/-- All previous-root markings are transported by the original coherent
piece maps. The first marking comes from original initial links, and every
later marking comes from the exact adjacent-interface range. -/
theorem CoherentIso.previous_mem_map
    {source target : Equation588ExactRegularPregluingData parameters ell H}
    (iso : CoherentIso source.toEquation587ExactRegularRepresentativeSequence
      target.toEquation587ExactRegularRepresentativeSequence)
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : (source.pieces piece).1.data.incidence.Line) :
    (target.pieces piece).1.labels ((iso.pieceIso piece).incidenceIso.lineEquiv line) ∈
        target.roots (equation587PreviousRootIndex piece) ↔
      (source.pieces piece).1.labels line ∈ source.roots (equation587PreviousRootIndex piece) := by
  by_cases first : piece.1 = 1
  · have same : piece = equation588FirstPositiveLayer ell := Subtype.ext first
    subst piece
    rw [equation588PreviousRootIndex_first_eq_zeroRootIndex,
      ← source.firstInitialLinkLabelSet_eq, ← target.firstInitialLinkLabelSet_eq,
      label_mem_initial_iff, label_mem_initial_iff]
    exact (iso.pieceIso (equation588FirstPositiveLayer ell)).lineHasInitialLink_iff
      (source.pieces (equation588FirstPositiveLayer ell)).1.wellFormed
      (target.pieces (equation588FirstPositiveLayer ell)).1.wellFormed line
  · have positive := (Finset.mem_Icc.mp piece.2).1
    have upper := (Finset.mem_Icc.mp piece.2).2
    let previous : PositiveCumulantLayerIndex ell.1 :=
      ⟨piece.1 - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have adjacent : previous.1 + 1 = piece.1 := by dsimp only [previous]; omega
    rw [← equation587CurrentRootIndex_eq_previousRootIndex_of_succ previous piece adjacent]
    constructor
    · intro member
      have back := incoming_forward iso.symm previous piece adjacent
        ((iso.pieceIso piece).incidenceIso.lineEquiv line) member
      change (source.pieces piece).1.labels
        ((iso.pieceIso piece).incidenceIso.lineEquiv.symm
          ((iso.pieceIso piece).incidenceIso.lineEquiv line)) ∈ _ at back
      simpa only [Equiv.symm_apply_apply] using back
    · exact incoming_forward iso previous piece adjacent line

/-- The actual coherent interface relation supplies the existing marked
data isomorphism at every layer, allowing intermediate root names to vary.
No separate marked-isomorphism witness is supplied by the caller. -/
def CoherentIso.markedPieceIso
    {source target : Equation588ExactRegularPregluingData parameters ell H}
    (iso : CoherentIso source.toEquation587ExactRegularRepresentativeSequence
      target.toEquation587ExactRegularRepresentativeSequence)
    (piece : PositiveCumulantLayerIndex ell.1) :
    Definition514MarkedDataIso
      (equation587PieceMarked source.toEquation587ExactRegularRepresentativeSequence piece)
      (equation587PieceMarked target.toEquation587ExactRegularRepresentativeSequence piece) where
  dataIso := iso.pieceIso piece
  previous_mem_map := iso.previous_mem_map piece

end
end Boltzmann.HardSphere.Section5Equation588
