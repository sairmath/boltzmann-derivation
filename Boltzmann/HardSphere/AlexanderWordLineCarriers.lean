module

public import Boltzmann.HardSphere.AlexanderWordParentOrder
public import Mathlib.Data.List.FinRange

/-!
# Literal ordered line carriers and their actual serial steps

Every line's complete gap carrier is enumerated without repetition, as are
its actual visited atoms. Consecutive local visits supply the precise
serial incidences and oriented parent bond. This is the input for a future
full `LineTraversal`; the remaining endpoint/path certificate is not assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Classical

namespace Boltzmann.HardSphere.AlexanderWordIncidence

open Boltzmann.Molecule

variable {N : ℕ} (word : List (AlexanderBackwardPair N))

/-- The entire gap list of one original physical particle, in its actual
visit order. It has one empty edge when the particle has no event. -/
def lineEdges (i : Fin N) : List (incidence word).Edge :=
  (List.finRange ((visits word i).card + 1)).map fun k => edgeNaming word ⟨i, k⟩

/-- The actual event occurrences along that particle in chronological order. -/
def lineAtoms (i : Fin N) : List (incidence word).Atom :=
  (List.finRange (visits word i).card).map fun k => ⟨visitAt word i k⟩

/-- Distinct gap slots retain distinct edge identities. -/
theorem lineEdges_nodup (i : Fin N) : (lineEdges word i).Nodup := by
  unfold lineEdges
  apply List.Nodup.map _ (List.nodup_finRange _)
  intro k l same
  exact Fin.ext (congrArg (fun e : Edge word => e.2.val) ((edgeNaming word).injective same))

/-- The increasing actual visit map never repeats an atom on one line. -/
theorem lineAtoms_nodup (i : Fin N) : (lineAtoms word i).Nodup := by
  unfold lineAtoms
  apply List.Nodup.map _ (List.nodup_finRange _)
  intro k l same
  exact visitAt_injective word i (congrArg Identity.val same)

/-- The ordered gap list exhausts EXACTLY the full owned edge fiber,
including the singleton gap on a vacant particle. -/
theorem lineEdges_toFinset (i : Fin N) :
    (lineEdges word i).toFinset = (incidence word).edgesOfLine ⟨i⟩ := by
  apply Finset.ext
  intro e
  simp only [lineEdges, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and,
    RawIncidence.mem_edgesOfLine]
  constructor
  · rintro ⟨k, rfl⟩
    exact lineOfEdge_named word ⟨i, k⟩
  · intro owner
    obtain ⟨⟨j, k⟩, rfl⟩ := (edgeNaming word).surjective e
    have equal : j = i := by simpa using congrArg Identity.val owner
    subst j
    exact ⟨k, rfl⟩

/-- Each actual visit serially joins precisely its incoming and outgoing
adjacent gaps, on the SAME physical line. -/
theorem serialAt_visit (i : Fin N) (k : Fin (visits word i).card) :
    (incidence word).SerialAt ⟨visitAt word i k⟩
      (edgeNaming word ⟨i, k.castSucc⟩) (edgeNaming word ⟨i, k.succ⟩) := by
  refine ⟨?_, ?_, by simp⟩
  · apply ((incidence word).edgeAtAtomOnSide_iff _ _ _).mpr
    exact ⟨portNaming word ⟨i, k, false⟩,
      portAtom_named word _, portSide_named word _, portEdge_named word _⟩
  · apply ((incidence word).edgeAtAtomOnSide_iff _ _ _).mpr
    exact ⟨portNaming word ⟨i, k, true⟩,
      portAtom_named word _, portSide_named word _, portEdge_named word _⟩

/-- Successive actual visits share exactly the intervening oriented bond:
bottom at the later parent and top at the earlier child. -/
theorem parentVia_adjacent_visits (i : Fin N) (k l : Fin (visits word i).card)
    (adjacent : l.val = k.val + 1) :
    (incidence word).ParentVia (edgeNaming word ⟨i, k.succ⟩)
      ⟨visitAt word i l⟩ ⟨visitAt word i k⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [edgeForm_named, edgeForm_bond_iff]
    refine ⟨Nat.succ_pos _, ?_⟩
    change k.val + 1 < (visits word i).card
    rw [← adjacent]
    exact l.isLt
  · apply ((incidence word).edgeAtAtomOnSide_iff _ _ _).mpr
    refine ⟨portNaming word ⟨i, l, false⟩,
      portAtom_named word _, portSide_named word _, ?_⟩
    have slots : (⟨i, l.castSucc⟩ : Edge word) = ⟨i, k.succ⟩ :=
      congrArg (fun slot : Fin ((visits word i).card + 1) => (⟨i, slot⟩ : Edge word)) (Fin.ext adjacent)
    exact (portEdge_named word _).trans (congrArg (edgeNaming word) slots)
  · apply ((incidence word).edgeAtAtomOnSide_iff _ _ _).mpr
    exact ⟨portNaming word ⟨i, k, true⟩,
      portAtom_named word _, portSide_named word _, portEdge_named word _⟩

end Boltzmann.HardSphere.AlexanderWordIncidence
