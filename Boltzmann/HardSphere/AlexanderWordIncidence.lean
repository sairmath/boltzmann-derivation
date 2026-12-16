module

public import Boltzmann.HardSphere.AlexanderBackwardWord
public import Boltzmann.Molecule.Classification
public import Mathlib.Data.Finset.Sort

/-!
# Literal finite incidence carriers from a collision word

Atoms are POSITIONS in the reversed backward word, hence ordered from early
to late. Every original physical particle has a line, including particles
with no event. Its edges are all consecutive visit slots, including both
ends; its ports are the two temporal sides of each actual visit. Repeated
collisions of the same unordered pair remain distinct atom identities.

Finite namings only encode these explicit carriers in `RawIncidence`.
No physical equivalence is inferred from cardinalities. This module does
not yet supply line paths, layers, initial links or a trajectory reduction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Classical

namespace Boltzmann.HardSphere.AlexanderWordIncidence

open Boltzmann.Molecule

variable {N : ℕ} (word : List (AlexanderBackwardPair N))

/-- The actual pair at a chronological word position, without identifying
different occurrences of the same unordered pair. -/
def pairAt (atom : Fin word.length) : AlexanderBackwardPair N :=
  word.reverse.get ⟨atom.val, by simp⟩

/-- The literal event positions visited by one fixed physical particle. -/
def visits (i : Fin N) : Finset (Fin word.length) :=
  Finset.univ.filter fun atom => i = (pairAt word atom).1.1 ∨ i = (pairAt word atom).1.2

/-- Membership means participation in precisely this word occurrence. -/
@[simp] theorem mem_visits (i : Fin N) (atom : Fin word.length) :
    atom ∈ visits word i ↔ i = (pairAt word atom).1.1 ∨ i = (pairAt word atom).1.2 := by
  simp [visits]

/-- The increasing enumeration of actual visits, not an arbitrary finite
equivalence chosen solely from a count. -/
def visitOrder (i : Fin N) : Fin (visits word i).card ≃o (visits word i) :=
  (visits word i).orderIsoOfFin rfl

/-- The actual chronological event position of a particle's local visit. -/
def visitAt (i : Fin N) (k : Fin (visits word i).card) : Fin word.length :=
  (visitOrder word i k).1

/-- Every enumerated local visit really involves its physical particle. -/
theorem visitAt_mem (i : Fin N) (k : Fin (visits word i).card) :
    visitAt word i k ∈ visits word i := (visitOrder word i k).2

/-- The local index of an actual participating event. -/
def visitRank (i : Fin N) (atom : Fin word.length) (member : atom ∈ visits word i) :
    Fin (visits word i).card := (visitOrder word i).symm ⟨atom, member⟩

/-- Local indexing retains the SAME event occurrence. -/
@[simp] theorem visitAt_visitRank (i : Fin N) (atom : Fin word.length)
    (member : atom ∈ visits word i) :
    visitAt word i (visitRank word i atom member) = atom :=
  congrArg Subtype.val ((visitOrder word i).apply_symm_apply ⟨atom, member⟩)

/-- No local particle visit is repeated by the enumeration. -/
theorem visitAt_injective (i : Fin N) : Function.Injective (visitAt word i) := by
  intro a b same
  exact (visitOrder word i).injective (Subtype.ext same)

/-- Local visit order is genuine chronological word-position order. -/
theorem visitAt_strictMono (i : Fin N) : StrictMono (visitAt word i) :=
  (visitOrder word i).strictMono

/-- Each physical line has ALL gaps between successive visits and its
two exterior gaps. A vacant particle has its own single zero-visit slot. -/
abbrev Edge := Σ i : Fin N, Fin ((visits word i).card + 1)

/-- A port retains the physical particle, its actual local visit and the
temporal side: false is bottom/incoming, true is top/outgoing. -/
abbrev Port := Σ i : Fin N, Fin (visits word i).card × Bool

/-- Finite naming of explicit edge identities; parallel bonds stay distinct. -/
def edgeNaming : Edge word ≃ EdgeId (Fintype.card (Edge word)) :=
  (Fintype.equivFin _).trans Identity.equivFin.symm

/-- Finite naming of the literal visit-and-side port identities. -/
def portNaming : Port word ≃ PortId (Fintype.card (Port word)) :=
  (Fintype.equivFin _).trans Identity.equivFin.symm

/-- A visit's incoming and outgoing ports meet its two ADJACENT gaps. -/
def portEdge (port : Port word) : Edge word :=
  ⟨port.1, if port.2.2 then port.2.1.succ else port.2.1.castSucc⟩

/-- Actual word event carrying a port. -/
def portAtom (port : Port word) : Fin word.length := visitAt word port.1 port.2.1

/-- The literal temporal side retained by a port. -/
def portSide (port : Port word) : Side := if port.2.2 then .top else .bottom

/-- Internal gaps are bonds, exterior gaps are free nonempty ends, and
the unique gap on each vacant physical particle is an empty end. -/
def edgeForm (edge : Edge word) : EdgeForm :=
  if (visits word edge.1).card = 0 then .emptyEnd
  else if edge.2.val = 0 ∨ edge.2.val = (visits word edge.1).card then .nonemptyEnd .free
  else .bond

/-- The actual port for a specified participating event and temporal side. -/
def portAt (i : Fin N) (atom : Fin word.length) (member : atom ∈ visits word i)
    (side : Bool) : Port word := ⟨i, visitRank word i atom member, side⟩

/-- The complete raw C-incidence of a finite word on ALL physical labels.
Initial links have not been chosen: the raw link carrier is explicitly empty. -/
abbrev incidence : RawIncidence where
  atomCount := word.length
  edgeCount := Fintype.card (Edge word)
  portCount := Fintype.card (Port word)
  lineCount := N
  linkCount := 0
  atomKind _ := .C
  edgeForm e := edgeForm word ((edgeNaming word).symm e)
  portEdge p := edgeNaming word (portEdge word ((portNaming word).symm p))
  portAtom p := ⟨portAtom word ((portNaming word).symm p)⟩
  portSide p := portSide word ((portNaming word).symm p)
  lineOfEdge e := ⟨((edgeNaming word).symm e).1⟩

/-- Every actual word occurrence is a C-atom. -/
theorem isCMolecule : (incidence word).IsCMolecule := fun _ => rfl

/-- Named edge forms retain the explicit gap classification. -/
@[simp] theorem edgeForm_named (e : Edge word) :
    (incidence word).edgeForm (edgeNaming word e) = edgeForm word e := by
  simp

/-- Named ports preserve the literal adjacent-gap map. -/
@[simp] theorem portEdge_named (p : Port word) :
    (incidence word).portEdge (portNaming word p) = edgeNaming word (portEdge word p) := by
  simp [incidence]

/-- Named ports preserve the actual atom position. -/
@[simp] theorem portAtom_named (p : Port word) :
    (incidence word).portAtom (portNaming word p) = ⟨portAtom word p⟩ := by
  simp [incidence]

/-- Named ports preserve incoming versus outgoing temporal side. -/
@[simp] theorem portSide_named (p : Port word) :
    (incidence word).portSide (portNaming word p) = portSide word p := by
  simp

/-- A named edge retains its ORIGINAL physical particle owner. -/
@[simp] theorem lineOfEdge_named (e : Edge word) :
    (incidence word).lineOfEdge (edgeNaming word e) = ⟨e.1⟩ := by
  simp [incidence]

end Boltzmann.HardSphere.AlexanderWordIncidence
