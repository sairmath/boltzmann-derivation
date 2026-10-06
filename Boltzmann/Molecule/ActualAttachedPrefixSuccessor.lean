module

public import Boltzmann.Molecule.ActualFinitePrefixIntegral

/-!
# The exact actual attached-prefix successor

The angular tuple lives on the actual successor prefix. Its restriction to
the earlier prefix and its value at the actual next terminal give precisely
one further nativePolarStep, with the whole existing weight and literal
original clock update. No angular completion outside the prefix occurs.

The two finite source-coordinate images grow by the corresponding actual
next spectator and original atom. This is a finite execution identity, not
an integral/source equality or a claim about a contact-profile limit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualAttachedPrefixSuccessor

open Classical Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalPartnerSourceChart
open ActualTerminalClassStarSource ActualNonownerNativeCopyFactor
open ActualOrderedNativeElimination ActualOrderedComplementZero
open ActualNativePolarPrefix ActualFinitePrefixIntegral
open scoped ENNReal

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The literal inclusion of actual attached prefixes. It introduces no
new angular value, and is defined even when the full order is exhausted. -/
def prefixIndexInclusion
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree)) (m : ℕ) :
    PrefixIndex tree active m → PrefixIndex tree active (m + 1) :=
  fun i => ⟨i.val, List.take_subset_take_left (selectedExecutionOrder tree active)
    (Nat.le_succ m) i.property⟩

/-- The actual next terminal as an element of the successor's attached
carrier, without choosing any outside/default angular parameter. -/
def nextPrefixIndex
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (m : ℕ) (hasNext : m < (selectedExecutionOrder tree active).length) :
    PrefixIndex tree active (m + 1) := by
  refine ⟨(selectedExecutionOrder tree active)[m]'hasNext, ?_⟩
  rw [List.take_succ_eq_append_getElem hasNext]
  exact List.mem_append_right _ List.mem_cons_self

private theorem attached_successor
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (m : ℕ) (hasNext : m < (selectedExecutionOrder tree active).length) :
    ((selectedExecutionOrder tree active).take (m + 1)).attach =
      ((selectedExecutionOrder tree active).take m).attach.map
          (prefixIndexInclusion tree active m) ++
        [nextPrefixIndex tree active m hasNext] := by
  apply (List.map_inj_right
    (f := fun i : PrefixIndex tree active (m + 1) => i.val)
    (fun _ _ equal => Subtype.ext equal)).mp
  calc
    (((selectedExecutionOrder tree active).take (m + 1)).attach.map
        (fun i : PrefixIndex tree active (m + 1) => i.val)) =
        (selectedExecutionOrder tree active).take (m + 1) := List.attach_map_subtype_val _
    _ = (selectedExecutionOrder tree active).take m ++
        [(selectedExecutionOrder tree active)[m]'hasNext] :=
      List.take_succ_eq_append_getElem hasNext
    _ = (((selectedExecutionOrder tree active).take m).attach.map
          (prefixIndexInclusion tree active m) ++
        [nextPrefixIndex tree active m hasNext]).map
          (fun i : PrefixIndex tree active (m + 1) => i.val) := by
      rw [List.map_append, List.map_map, List.map_cons, List.map_nil]
      change (selectedExecutionOrder tree active).take m ++
          [(selectedExecutionOrder tree active)[m]'hasNext] =
        ((selectedExecutionOrder tree active).take m).attach.map Subtype.val ++
          [(selectedExecutionOrder tree active)[m]'hasNext]
      rw [List.attach_map_subtype_val]

/-- The successor prefix performs exactly one additional native polar
step after the SAME restricted prefix. The complete previous weight is
multiplied by that step's exact radius/profile/epsilon/negative-flux weight. -/
theorem prefixReconstruction_succ
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (d : ℕ) (epsilon : ℝ) (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (residual : ↥active → PhasePoint d) (m : ℕ)
    (hasNext : m < (selectedExecutionOrder tree active).length)
    (theta : PrefixIndex tree active (m + 1) → Angular d)
    (spectators : {r : RootCoordinate tree // r ∉ Set.range outgoing} → PhasePoint d) :
    let earlier := fun i : PrefixIndex tree active m =>
      theta (prefixIndexInclusion tree active m i)
    let next := nextPrefixIndex tree active m hasNext
    let rebuilt := prefixReconstruction tree active incoming outgoing different ownIncoming
      ownOutgoing atom copy d epsilon radial residual m earlier spectators
    let step := nativePolarStep tree active incoming outgoing different ownIncoming ownOutgoing
      atom copy d epsilon radial residual
      (fun _ => (theta next).1) (fun _ => (theta next).2.1)
      (fun _ => (theta next).2.2.1) (fun _ => (theta next).2.2.2) rebuilt.1 next.val
    prefixReconstruction tree active incoming outgoing different ownIncoming ownOutgoing
      atom copy d epsilon radial residual (m + 1) theta spectators =
      (step.1, rebuilt.2 * step.2) := by
  intro earlier next rebuilt step
  unfold prefixReconstruction
  rw [attached_successor tree active m hasNext, List.foldl_append, List.foldl_map]
  rfl

/-- The successor clock fold makes exactly the one new original-atom
update. The earlier attached angular values are the identical restriction
used by prefixReconstruction_succ, and every other original clock remains. -/
theorem prefixClocks_succ
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (d : ℕ) (m : ℕ) (hasNext : m < (selectedExecutionOrder tree active).length)
    (theta : PrefixIndex tree active (m + 1) → Angular d)
    (times : data.incidence.Atom → ℝ) :
    let earlier := fun i : PrefixIndex tree active m =>
      theta (prefixIndexInclusion tree active m i)
    let next := nextPrefixIndex tree active m hasNext
    prefixClocks tree active atom d (m + 1) theta times =
      Function.update (prefixClocks tree active atom d m earlier times)
        (terminalAtomSigmaEquiv tree ⟨next.val.val, atom next.val⟩) (theta next).2.1 := by
  intro earlier next
  unfold prefixClocks
  rw [attached_successor tree active m hasNext, List.foldl_append, List.foldl_map]
  rfl

/-- Both actual retained-source complements lose exactly their next
coordinate. These are images of the original order, not new selected sets;
freshness for the inserted coordinates is provided separately by C2072. -/
theorem actualPrefix_extracted_sets_succ
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (m : ℕ) (hasNext : m < (selectedExecutionOrder tree active).length) :
    let order := selectedExecutionOrder tree active
    let next := order[m]'hasNext
    let selected : ↥active → {r : RootCoordinate tree // r ∉ Set.range outgoing} :=
      fun i => ⟨incoming i, incoming_not_selected tree active incoming outgoing different
        ownIncoming ownOutgoing i⟩
    let originalAtom := fun i : ↥active => terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩
    (order.take (m + 1)).toFinset.image selected =
        insert (selected next) ((order.take m).toFinset.image selected) ∧
      (order.take (m + 1)).toFinset.image originalAtom =
        insert (originalAtom next) ((order.take m).toFinset.image originalAtom) := by
  intro order next selected originalAtom
  have setSucc : (order.take (m + 1)).toFinset = insert next (order.take m).toFinset := by
    rw [List.take_succ_eq_append_getElem hasNext]
    ext i
    simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert]
    exact or_comm
  constructor <;> rw [setSucc, Finset.image_insert]

end

end Boltzmann.Molecule.ActualAttachedPrefixSuccessor
