module

public import Boltzmann.Molecule.Classification
public import Boltzmann.Molecule.Definition73AtomBranchCoordinates
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sigma

/-!
# Literal incidence of a chronological physical collision word

Locked source: arXiv:2408.07818v3, Definition 3.1(1)--(2), (5),
Definitions 3.2 and 3.7--3.8, printed pages 25--28. The input is a list
of ordered DISTINCT physical pairs. Its list positions, not the pairs,
are the C-atom identities. All physical particles remain particle lines.

On each particle, the edges are the gaps before, between and after its
participating events. A port records its original event, participant slot
and literal bottom/top side. Its incoming gap is the number of earlier
participating events, and its outgoing gap is that number plus one.
Repeated pairs retain separate events and parallel bonds are not identified.
A particle with no events retains its unique empty edge.

This module constructs the actual RawIncidence and exact carrier readers.
It proves C-onlyness and fullness, but does NOT assume or yet prove the
line-path, bond-arity or acyclicity certificates. There are no layers,
initial links, trajectory phases, times, reduction or history oracle.
The word is not silently identified with a closed collision history.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

variable {N : ℕ}
variable (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})

/-- The two participant slots retain the input orientation: false is first. -/
def physicalCollisionWordParticipant (event : Fin word.length) : Bool → Fin N
  | false => (word.get event).1.1
  | true => (word.get event).1.2

/-- The two oriented slots are the original distinct physical particles. -/
theorem physicalCollisionWordParticipant_distinct (event : Fin word.length) :
    physicalCollisionWordParticipant word event false ≠
      physicalCollisionWordParticipant word event true := (word.get event).2

/-- Original event indices touching one physical particle, without deduping pairs. -/
def physicalCollisionWordTouches (particle : Fin N) : Finset (Fin word.length) :=
  Finset.univ.filter fun event =>
    physicalCollisionWordParticipant word event false = particle ∨
      physicalCollisionWordParticipant word event true = particle

/-- The number of participating events, not the number of distinct partners. -/
def physicalCollisionWordTouchCount (particle : Fin N) : ℕ :=
  (physicalCollisionWordTouches word particle).card

/-- The incoming gap index at an event on the selected participant line. -/
def physicalCollisionWordRank (event : Fin word.length) (slot : Bool) : ℕ :=
  ((physicalCollisionWordTouches word (physicalCollisionWordParticipant word event slot)).filter
    fun earlier => earlier < event).card

/-- The event itself is a further touch after all strictly earlier touches. -/
theorem physicalCollisionWordRank_lt_touchCount (event : Fin word.length) (slot : Bool) :
    physicalCollisionWordRank word event slot <
      physicalCollisionWordTouchCount word (physicalCollisionWordParticipant word event slot) := by
  have member : event ∈ physicalCollisionWordTouches word
      (physicalCollisionWordParticipant word event slot) := by
    cases slot <;> simp [physicalCollisionWordTouches]
  unfold physicalCollisionWordRank physicalCollisionWordTouchCount
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
  exact ⟨event, member, by simp⟩

/-- One gap edge per particle before its first event and after each event. -/
abbrev PhysicalCollisionWordEdge :=
  Σ particle : Fin N, Fin (physicalCollisionWordTouchCount word particle + 1)

/-- Four ports at every original event, with a literal molecule Side. -/
abbrev PhysicalCollisionWordPort := Fin word.length × (Bool × Side)

private def physicalCollisionWordSideEquivBool : Side ≃ Bool where
  toFun side := match side with | .bottom => false | .top => true
  invFun side := if side then .top else .bottom
  left_inv side := by cases side <;> rfl
  right_inv side := by cases side <;> rfl

/-- Exact finite atom naming keeps the list-position identity. -/
def physicalCollisionWordAtomEquivIdentity :
    Fin word.length ≃ AtomId word.length := Identity.equivFin.symm

/-- Every original physical particle is a line, including isolated ones. -/
def physicalCollisionWordLineEquivIdentity
    (_word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2}) : Fin N ≃ LineId N :=
  Identity.equivFin.symm

/-- Exact finite names for the complete dependent gap-edge carrier. -/
def physicalCollisionWordEdgeEquivIdentity :
    PhysicalCollisionWordEdge word ≃ EdgeId (Fintype.card (PhysicalCollisionWordEdge word)) :=
  (Fintype.equivFin _).trans Identity.equivFin.symm

/-- Exact port naming encodes Side through its two constructors, not a new side rule. -/
def physicalCollisionWordPortEquivIdentity :
    PhysicalCollisionWordPort word ≃ PortId (Fintype.card (Fin word.length × (Bool × Bool))) :=
  ((Equiv.refl (Fin word.length)).prodCongr
    ((Equiv.refl Bool).prodCongr physicalCollisionWordSideEquivBool)).trans
      ((Fintype.equivFin _).trans Identity.equivFin.symm)

/-- Attach each port to its actual incoming or outgoing gap on its actual particle. -/
def physicalCollisionWordPortEdge (port : PhysicalCollisionWordPort word) :
    PhysicalCollisionWordEdge word :=
  ⟨physicalCollisionWordParticipant word port.1 port.2.1,
    ⟨physicalCollisionWordRank word port.1 port.2.1 +
        (match port.2.2 with | .bottom => 0 | .top => 1), by
      have bound := physicalCollisionWordRank_lt_touchCount word port.1 port.2.1
      cases port.2.2 <;> dsimp only <;> omega⟩⟩

/-- Exact edge forms: isolated empty edge; free endpoints; otherwise a bond. -/
def physicalCollisionWordEdgeForm (edge : PhysicalCollisionWordEdge word) : EdgeForm :=
  if physicalCollisionWordTouchCount word edge.1 = 0 then .emptyEnd
  else if edge.2.val = 0 ∨ edge.2.val = physicalCollisionWordTouchCount word edge.1 then
    .nonemptyEnd .free
  else .bond

/-- The full raw C-incidence of the specified word; no initial-link identities are added. -/
def physicalCollisionWordRawIncidence : RawIncidence where
  atomCount := word.length
  edgeCount := Fintype.card (PhysicalCollisionWordEdge word)
  portCount := Fintype.card (Fin word.length × (Bool × Bool))
  lineCount := N
  linkCount := 0
  atomKind _ := .C
  edgeForm edge := physicalCollisionWordEdgeForm word
    ((physicalCollisionWordEdgeEquivIdentity word).symm edge)
  portEdge port := physicalCollisionWordEdgeEquivIdentity word
    (physicalCollisionWordPortEdge word ((physicalCollisionWordPortEquivIdentity word).symm port))
  portAtom port := physicalCollisionWordAtomEquivIdentity word
    ((physicalCollisionWordPortEquivIdentity word).symm port).1
  portSide port := ((physicalCollisionWordPortEquivIdentity word).symm port).2.2
  lineOfEdge edge := physicalCollisionWordLineEquivIdentity word
    ((physicalCollisionWordEdgeEquivIdentity word).symm edge).1

/-- The raw atom count, all-particle line count and absent-link count are literal. -/
theorem physicalCollisionWordRawIncidence_counts :
    (physicalCollisionWordRawIncidence word).atomCount = word.length ∧
      (physicalCollisionWordRawIncidence word).lineCount = N ∧
      (physicalCollisionWordRawIncidence word).linkCount = 0 := ⟨rfl, rfl, rfl⟩

/-- Every original event remains a C-atom, even if another event has the same pair. -/
theorem physicalCollisionWordRawIncidence_isCMolecule :
    (physicalCollisionWordRawIncidence word).IsCMolecule := by
  intro atom
  rfl

/-- The raw carrier has no fixed ends. This is not a line-path certificate. -/
theorem physicalCollisionWordRawIncidence_isFull :
    (physicalCollisionWordRawIncidence word).IsFull := by
  rw [RawIncidence.isFull_iff_no_fixedEnd]
  intro edge
  change physicalCollisionWordEdgeForm word
    ((physicalCollisionWordEdgeEquivIdentity word).symm edge) ≠ _
  unfold physicalCollisionWordEdgeForm
  split_ifs <;> simp

/-- Literal form reader through the exact edge naming. -/
@[simp] theorem physicalCollisionWordRawIncidence_edgeForm_naming
    (edge : PhysicalCollisionWordEdge word) :
    (physicalCollisionWordRawIncidence word).edgeForm
      (physicalCollisionWordEdgeEquivIdentity word edge) =
        physicalCollisionWordEdgeForm word edge := by
  simp only [physicalCollisionWordRawIncidence, Equiv.symm_apply_apply]

/-- Literal port-to-gap reader, preserving both side and participant. -/
@[simp] theorem physicalCollisionWordRawIncidence_portEdge_naming
    (port : PhysicalCollisionWordPort word) :
    (physicalCollisionWordRawIncidence word).portEdge
      (physicalCollisionWordPortEquivIdentity word port) =
        physicalCollisionWordEdgeEquivIdentity word (physicalCollisionWordPortEdge word port) := by
  simp only [physicalCollisionWordRawIncidence, Equiv.symm_apply_apply]

/-- The event projection is unchanged by port naming. -/
@[simp] theorem physicalCollisionWordRawIncidence_portAtom_naming
    (port : PhysicalCollisionWordPort word) :
    (physicalCollisionWordRawIncidence word).portAtom
      (physicalCollisionWordPortEquivIdentity word port) =
        physicalCollisionWordAtomEquivIdentity word port.1 := by
  simp only [physicalCollisionWordRawIncidence, Equiv.symm_apply_apply]

/-- The original molecule Side is recovered exactly. -/
@[simp] theorem physicalCollisionWordRawIncidence_portSide_naming
    (port : PhysicalCollisionWordPort word) :
    (physicalCollisionWordRawIncidence word).portSide
      (physicalCollisionWordPortEquivIdentity word port) = port.2.2 := by
  simp only [physicalCollisionWordRawIncidence, Equiv.symm_apply_apply]

/-- Every gap retains its original physical owner. -/
@[simp] theorem physicalCollisionWordRawIncidence_lineOfEdge_naming
    (edge : PhysicalCollisionWordEdge word) :
    (physicalCollisionWordRawIncidence word).lineOfEdge
      (physicalCollisionWordEdgeEquivIdentity word edge) =
        physicalCollisionWordLineEquivIdentity word edge.1 := by
  simp only [physicalCollisionWordRawIncidence, Equiv.symm_apply_apply]

/-- A port's owner is the SAME selected physical participant at its event. -/
theorem physicalCollisionWordRawIncidence_port_owner
    (event : Fin word.length) (slot : Bool) (side : Side) :
    (physicalCollisionWordRawIncidence word).lineOfEdge
      ((physicalCollisionWordRawIncidence word).portEdge
        (physicalCollisionWordPortEquivIdentity word (event, slot, side))) =
      physicalCollisionWordLineEquivIdentity word
        (physicalCollisionWordParticipant word event slot) := by
  rw [physicalCollisionWordRawIncidence_portEdge_naming,
    physicalCollisionWordRawIncidence_lineOfEdge_naming]
  rfl

/-- The bottom port uses exactly the number of earlier participating events. -/
theorem physicalCollisionWordPortEdge_bottom_rank (event : Fin word.length) (slot : Bool) :
    (physicalCollisionWordPortEdge word (event, slot, .bottom)).2.val =
      physicalCollisionWordRank word event slot := rfl

/-- The top port uses the next gap, never the incoming gap. -/
theorem physicalCollisionWordPortEdge_top_rank (event : Fin word.length) (slot : Bool) :
    (physicalCollisionWordPortEdge word (event, slot, .top)).2.val =
      physicalCollisionWordRank word event slot + 1 := rfl

/-- Exact side-incidence reader; no atom or side is identified by finite naming. -/
theorem physicalCollisionWordRawIncidence_port_mem_atSide_iff
    (port : PhysicalCollisionWordPort word) (event : Fin word.length) (side : Side) :
    physicalCollisionWordPortEquivIdentity word port ∈
        (physicalCollisionWordRawIncidence word).portsAtAtomOnSide
          (physicalCollisionWordAtomEquivIdentity word event) side ↔
      port.1 = event ∧ port.2.2 = side := by
  calc
    _ ↔ (physicalCollisionWordRawIncidence word).portAtom
          (physicalCollisionWordPortEquivIdentity word port) =
            physicalCollisionWordAtomEquivIdentity word event ∧
        (physicalCollisionWordRawIncidence word).portSide
          (physicalCollisionWordPortEquivIdentity word port) = side :=
      (physicalCollisionWordRawIncidence word).mem_portsAtAtomOnSide _ _ _
    _ ↔ _ := by
      rw [physicalCollisionWordRawIncidence_portAtom_naming,
        physicalCollisionWordRawIncidence_portSide_naming]
      exact and_congr (physicalCollisionWordAtomEquivIdentity word).injective.eq_iff Iff.rfl

/-- An isolated physical particle's gap has the actual empty-end form. -/
theorem physicalCollisionWordRawIncidence_emptyEdge_form (particle : Fin N)
    (noTouches : physicalCollisionWordTouchCount word particle = 0) :
    (physicalCollisionWordRawIncidence word).edgeForm
      (physicalCollisionWordEdgeEquivIdentity word
        ⟨particle, ⟨0, Nat.zero_lt_succ _⟩⟩) = .emptyEnd := by
  rw [physicalCollisionWordRawIncidence_edgeForm_naming]
  simp [physicalCollisionWordEdgeForm, noTouches]

/-- An isolated particle owns EXACTLY its one empty edge; it is not deleted. -/
theorem physicalCollisionWordRawIncidence_isolatedLine_fiber (particle : Fin N)
    (noTouches : physicalCollisionWordTouchCount word particle = 0)
    (edge : (physicalCollisionWordRawIncidence word).Edge) :
    (physicalCollisionWordRawIncidence word).lineOfEdge edge =
        physicalCollisionWordLineEquivIdentity word particle ↔
      edge = physicalCollisionWordEdgeEquivIdentity word
        ⟨particle, ⟨0, Nat.zero_lt_succ _⟩⟩ := by
  obtain ⟨⟨owner, gap⟩, rfl⟩ := (physicalCollisionWordEdgeEquivIdentity word).surjective edge
  rw [physicalCollisionWordRawIncidence_lineOfEdge_naming]
  constructor
  · intro sameOwner
    have same : owner = particle := (physicalCollisionWordLineEquivIdentity word).injective sameOwner
    subst owner
    apply congrArg (physicalCollisionWordEdgeEquivIdentity word)
    apply congrArg (fun index : Fin (physicalCollisionWordTouchCount word particle + 1) =>
      (⟨particle, index⟩ : PhysicalCollisionWordEdge word))
    apply Fin.ext
    have bound := gap.isLt
    change gap.val = 0
    omega
  · intro sameEdge
    have same := (physicalCollisionWordEdgeEquivIdentity word).injective sameEdge
    exact congrArg (physicalCollisionWordLineEquivIdentity word) (congrArg Sigma.fst same)

end

end Boltzmann.Molecule
