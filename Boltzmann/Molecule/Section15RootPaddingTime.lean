module

public import Boltzmann.Molecule.Section15RootPadding
public import Boltzmann.Molecule.AssociatedTopologicalReduction
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# The two exact clocks of the one-layer padded source

Source: (5.96), (3.10), Remark 3.24 and (7.5). The exceptional source at
absolute layer ell runs for the LOCAL duration tau. Its inherited event
clock is not multiplied by ell. The literal absolute clock used in (7.5)
is that same local clock plus (ell - 1) tau; this translation is explicit.

All padded atoms are original component atoms. Their parent relation,
local clock and strict ordering are preserved by the actual coproduct
inclusion. This module proves time-domain transport, not a physical
reduction indicator or the exceptional lower-layer temporal splice.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical
open scoped NNReal

variable (M : LabeledMolecule) (ell : ℕ) (H : Finset ℕ)
  (noLinks : M.data.incidence.linkCount = 0)

local notation "Padded" => section15RootPadding M ell H noLinks
local notation "Spectators" => section15RootSpectators ell (H \ M.labels.labelSet)

theorem section15RootPadding_atomLayer (atom : (Padded).data.incidence.Atom) :
    ((Padded).data.layers.atomLayer atom).val = ell := by
  exact Nat.le_antisymm (AtomLayer.le_upper ((Padded).data.layers.atomLayer atom))
    (AtomLayer.lower_le ((Padded).data.layers.atomLayer atom))

theorem section15RootPadding_startLayer (line : (Padded).data.incidence.Line) :
    ((Padded).data.layers.startLayer line).val = ell := by
  exact Nat.le_antisymm (AtomLayer.le_upper ((Padded).data.layers.startLayer line))
    (AtomLayer.lower_le ((Padded).data.layers.startLayer line))

/-- Root particles have the actual ell+1 sentinel; the other component
particles finish at the physical layer ell. No reversed lifespan occurs. -/
theorem section15RootPadding_finishIndex (line : (Padded).data.incidence.Line) :
    ((Padded).data.layers.finishLayer line).endpointIndex =
      if (Padded).labels line ∈ H then ell + 1 else ell := by
  by_cases root : (Padded).labels line ∈ H
  · rw [ite_eq_left root]
    exact ((Padded).data.layers.isRootLine_iff_endpointIndex line).mp
      ((section15RootPadding_root_iff M ell H noLinks line).mpr root)
  · rw [ite_eq_right root]
    cases finish : (Padded).data.layers.finishLayer line with
    | physical layer =>
        exact Nat.le_antisymm (AtomLayer.le_upper layer) (AtomLayer.lower_le layer)
    | rootSentinel =>
        exact False.elim (root ((section15RootPadding_root_iff M ell H noLinks line).mp finish))

theorem section15RootPadding_associatedTransportTime (tau : ℝ≥0) :
    associatedTransportTime (Padded).data tau = tau := by
  change (((ell - ell + 1 : ℕ) : ℝ≥0) * tau) = tau
  simp

/-- At every original padded atom the associated window is [0,tau],
regardless of the absolute layer number. -/
theorem section15RootPadding_associatedLayerTimeWindow (tau : ℝ≥0)
    (atom : (Padded).data.incidence.Atom) :
    associatedLayerTimeWindow (Padded).data tau ((Padded).data.layers.atomLayer atom) =
      Set.Icc 0 tau := by
  unfold associatedLayerTimeWindow
  rw [section15RootPadding_atomLayer]
  change Set.Icc (((ell - ell : ℕ) : ℝ≥0) * tau)
    (((ell - ell + 1 : ℕ) : ℝ≥0) * tau) = _
  simp

/-- Exact parent correspondence through the actual left inclusion. -/
theorem section15RootPadding_parent_iff (parent child : M.data.incidence.Atom) :
    (Padded).data.incidence.Parent
        (section15RootPaddingAtomEquiv M ell H noLinks parent)
        (section15RootPaddingAtomEquiv M ell H noLinks child) ↔
      M.data.incidence.Parent parent child := by
  constructor
  · intro related
    rcases RawIncidence.parent_disjointUnion_cases M.data.incidence (Spectators).data.incidence
      related with ⟨leftParent, leftChild, parentEq, childEq, old⟩ |
        ⟨rightParent, _rightChild, _parentEq, _childEq, _old⟩
    · have peq := (RawIncidence.inlAtom M.data.incidence
        (Spectators).data.incidence).injective parentEq
      have ceq := (RawIncidence.inlAtom M.data.incidence
        (Spectators).data.incidence).injective childEq
      exact peq ▸ ceq ▸ old
    · exact (Identity.equivFin rightParent).elim0
  · rintro ⟨edge, via⟩
    exact ⟨RawIncidence.inlEdge _ _ edge, RawIncidence.disjointUnion_parentVia_inl _ _ via⟩

/-- The unchanged inherited local clock, decoded at the SAME source atom. -/
def section15RootPaddingLocalTime (time : M.data.incidence.Atom → ℝ≥0) :
    (Padded).data.incidence.Atom → ℝ≥0 :=
  time ∘ (section15RootPaddingAtomEquiv M ell H noLinks).symm

theorem section15RootPaddingLocalTime_original (time : M.data.incidence.Atom → ℝ≥0)
    (atom : M.data.incidence.Atom) :
    section15RootPaddingLocalTime M ell H noLinks time
      (section15RootPaddingAtomEquiv M ell H noLinks atom) = time atom :=
  section15RootPadding_original_time M ell H noLinks time atom

theorem section15RootPaddingLocalTime_window (time : M.data.incidence.Atom → ℝ≥0)
    (tau : ℝ≥0) (window : ∀ atom, time atom ∈ Set.Ioo 0 tau)
    (atom : (Padded).data.incidence.Atom) :
    section15RootPaddingLocalTime M ell H noLinks time atom ∈ Set.Ioo 0 tau :=
  window ((section15RootPaddingAtomEquiv M ell H noLinks).symm atom)

theorem section15RootPaddingLocalTime_parent (time : M.data.incidence.Atom → ℝ≥0)
    (ordered : ∀ parent child, M.data.incidence.Parent parent child → time child < time parent)
    (parent child : (Padded).data.incidence.Atom)
    (related : (Padded).data.incidence.Parent parent child) :
    section15RootPaddingLocalTime M ell H noLinks time child <
      section15RootPaddingLocalTime M ell H noLinks time parent := by
  apply ordered
  apply (section15RootPadding_parent_iff M ell H noLinks _ _).mp
  simpa only [Equiv.apply_symm_apply] using related

/-- The explicit ORIGINAL absolute layer clock used by equation (7.5).
Only the mandated change of time origin is added; the local event is the
same source event, with no rescaling or reversal. -/
def section15RootPaddingAbsoluteTime (tau : PositiveLayerWidth)
    (time : M.data.incidence.Atom → ℝ≥0) : (Padded).data.incidence.Atom → ℝ :=
  fun atom => ((ell : ℝ) - 1) * (tau.1 : ℝ) +
    (section15RootPaddingLocalTime M ell H noLinks time atom : ℝ)

theorem section15RootPaddingAbsoluteTime_mem_domain (tau : PositiveLayerWidth)
    (time : M.data.incidence.Atom → ℝ≥0)
    (window : ∀ atom, time atom ∈ Set.Ioo 0 tau.1)
    (ordered : ∀ parent child, M.data.incidence.Parent parent child → time child < time parent) :
    section15RootPaddingAbsoluteTime M ell H noLinks tau time ∈
      definition73RealAssociatedTimeDomain (Padded).data.layers tau := by
  constructor
  · intro atom
    rw [section15RootPadding_atomLayer]
    have bounds := section15RootPaddingLocalTime_window M ell H noLinks time tau.1 window atom
    have lo : (0 : ℝ) < (section15RootPaddingLocalTime M ell H noLinks time atom : ℝ) := by
      exact_mod_cast bounds.1
    have hi : (section15RootPaddingLocalTime M ell H noLinks time atom : ℝ) < (tau.1 : ℝ) := by
      exact_mod_cast bounds.2
    unfold section15RootPaddingAbsoluteTime
    constructor <;> nlinarith
  · intro parent child related
    have order := section15RootPaddingLocalTime_parent M ell H noLinks time ordered parent child related
    have realOrder : (section15RootPaddingLocalTime M ell H noLinks time child : ℝ) <
        (section15RootPaddingLocalTime M ell H noLinks time parent : ℝ) := by exact_mod_cast order
    unfold section15RootPaddingAbsoluteTime
    linarith

end
end Boltzmann.Molecule
