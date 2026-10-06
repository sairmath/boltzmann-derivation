module

public import Boltzmann.Molecule.Section14OriginalTreeFreeUpdate

/-!
# Section 14: the active original free inputs of an actual backward prefix

A finite tuple is inserted into its actual original free owner lines.
These are deterministic coordinate assignments, not a new integral or
kernel. Injectivity gives literal readers. The original frontier theorem
shows that current owner writes commute with every earlier insertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory BackwardPrefixSuccessor

noncomputable section

private def insertFree {ι : Type*} {n d : ℕ} [DecidableEq ι]
    (owner : Fin n → ι) : (count : ℕ) → count ≤ n →
      (ι → PhasePoint d) → (Fin count → PhasePoint d) → (ι → PhasePoint d)
  | 0, _, base, _ => base
  | count + 1, bound, base, values =>
      Function.update
        (insertFree owner count (Nat.le_trans (Nat.le_succ count) bound) base
          (fun index => values index.castSucc))
        (owner ⟨count, Nat.lt_of_succ_le bound⟩) (values (Fin.last count))

private theorem insertFree_outside {ι : Type*} {n d : ℕ} [DecidableEq ι]
    (owner : Fin n → ι) (count : ℕ) (bound : count ≤ n)
    (base : ι → PhasePoint d) (values : Fin count → PhasePoint d) (line : ι)
    (outside : ∀ index : Fin count, owner ⟨index.val, Nat.lt_of_lt_of_le index.isLt bound⟩ ≠ line) :
    insertFree owner count bound base values line = base line := by
  induction count with
  | zero => rfl
  | succ count ih =>
      dsimp only [insertFree]
      exact (Function.update_of_ne (Ne.symm (outside (Fin.last count))) _ _).trans
        (ih _ _ (fun index => outside index.castSucc))

private theorem insertFree_read {ι : Type*} {n d : ℕ} [DecidableEq ι]
    (owner : Fin n → ι) (injective : Function.Injective owner) (count : ℕ) (bound : count ≤ n)
    (base : ι → PhasePoint d) (values : Fin count → PhasePoint d) (index : Fin count) :
    insertFree owner count bound base values
      (owner ⟨index.val, Nat.lt_of_lt_of_le index.isLt bound⟩) = values index := by
  induction count with
  | zero => exact Fin.elim0 index
  | succ count ih =>
      refine Fin.lastCases ?_ (fun earlier => ?_) index
      · exact Function.update_self _ _ _
      · dsimp only [insertFree]
        have different : owner ⟨earlier.val, Nat.lt_of_lt_of_le earlier.castSucc.isLt bound⟩ ≠
            owner ⟨count, Nat.lt_of_succ_le bound⟩ := by
          intro equal
          have same := congrArg Fin.val (injective equal)
          exact (Nat.ne_of_lt earlier.isLt) same
        exact (Function.update_of_ne different _ _).trans (ih _ _ earlier)

private theorem insertFree_commute {ι : Type*} {n d : ℕ} [DecidableEq ι]
    (owner : Fin n → ι) (count : ℕ) (bound : count ≤ n)
    (base : ι → PhasePoint d) (values : Fin count → PhasePoint d) (line : ι) (phase : PhasePoint d)
    (outside : ∀ index : Fin count, owner ⟨index.val, Nat.lt_of_lt_of_le index.isLt bound⟩ ≠ line) :
    insertFree owner count bound (Function.update base line phase) values =
      Function.update (insertFree owner count bound base values) line phase := by
  induction count with
  | zero => rfl
  | succ count ih =>
      dsimp only [insertFree]
      rw [ih _ _ (fun index => outside index.castSucc)]
      exact Function.update_comm (Ne.symm (outside (Fin.last count))) _ _ _

private theorem measurable_insertFree {ι : Type*} {n d : ℕ} [DecidableEq ι]
    (owner : Fin n → ι) (count : ℕ) (bound : count ≤ n) :
    Measurable (fun pair : (ι → PhasePoint d) × (Fin count → PhasePoint d) =>
      insertFree owner count bound pair.1 pair.2) := by
  induction count with
  | zero => exact measurable_fst
  | succ count ih =>
      have restrict : Measurable (fun pair : (ι → PhasePoint d) × (Fin (count + 1) → PhasePoint d) =>
          (pair.1, fun index : Fin count => pair.2 index.castSucc)) := by fun_prop
      have previous := (ih (Nat.le_trans (Nat.le_succ count) bound)).comp restrict
      exact measurable_update'.comp (previous.prodMk
        ((measurable_pi_apply (Fin.last count)).comp measurable_snd))

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (allDescendants : M.data.incidence.descendantsOf
    (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)

/-- Insert precisely the active original free phases of this actual prefix. -/
def section14OriginalTreeActiveTop {d : ℕ} (count : ℕ) (bound : count ≤ M.data.incidence.atomCount)
    (base : Definition73LinePhaseConfiguration d M.data.incidence) (values : Fin count → PhasePoint d) :
    Definition73LinePhaseConfiguration d M.data.incidence :=
  insertFree (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule)
    count bound base values

/-- A zero-length prefix inserts no free phase. -/
theorem section14OriginalTreeActiveTop_zero {d : ℕ}
    (bound : 0 ≤ M.data.incidence.atomCount)
    (base : Definition73LinePhaseConfiguration d M.data.incidence) (values : Fin 0 → PhasePoint d) :
    M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule 0 bound base values = base := rfl

/-- The last active coordinate is inserted at the actual last scheduled
free owner; all earlier coordinates keep their original indices. -/
theorem section14OriginalTreeActiveTop_succ {d : ℕ}
    (count : ℕ) (bound : count + 1 ≤ M.data.incidence.atomCount)
    (base : Definition73LinePhaseConfiguration d M.data.incidence) (values : Fin (count + 1) → PhasePoint d) :
    M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule (count + 1) bound base values =
      Function.update
        (M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule count
          (Nat.le_trans (Nat.le_succ count) bound) base (fun index => values index.castSucc))
        (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule
          ⟨count, Nat.lt_of_succ_le bound⟩) (values (Fin.last count)) := rfl

/-- Joint measurability includes every background line and active free input. -/
theorem measurable_section14OriginalTreeActiveTop {d : ℕ}
    (count : ℕ) (bound : count ≤ M.data.incidence.atomCount) :
    Measurable (fun pair : Definition73LinePhaseConfiguration d M.data.incidence × (Fin count → PhasePoint d) =>
      M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule count bound pair.1 pair.2) :=
  measurable_insertFree _ count bound

/-- Each active free owner reads its own original phase, exactly. -/
theorem section14OriginalTreeActiveTop_read {d : ℕ}
    (count : ℕ) (bound : count ≤ M.data.incidence.atomCount)
    (base : Definition73LinePhaseConfiguration d M.data.incidence) (values : Fin count → PhasePoint d)
    (index : Fin count) :
    M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule count bound base values
      (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule
        ⟨index.val, Nat.lt_of_lt_of_le index.isLt bound⟩) = values index :=
  insertFree_read _ (M.section14OriginalTreeFreeOwner_injective uniqueRoot connected hasAtom allDescendants rhoZero schedule)
    count bound base values index

/-- The actual next anchor is independent of all earlier free inputs. -/
theorem section14OriginalTreeActiveTop_anchor {d : ℕ}
    (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
    (index : Fin M.data.incidence.atomCount)
    (base : Definition73LinePhaseConfiguration d M.data.incidence) (values : Fin index.val → PhasePoint d) :
    M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule index.val
      (Nat.le_of_lt index.isLt) base values
      (M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index) =
      base (M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index) := by
  apply insertFree_outside
  intro earlier
  exact M.section14OriginalTreeAnchor_ne_earlier uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations ⟨earlier.val, Nat.lt_trans earlier.isLt index.isLt⟩ index earlier.isLt

/-- Both actual current owner writes commute with ALL earlier original
free insertions. The next background tuple is therefore a genuine input
of the previous actual prefix, without a supplied freshness certificate. -/
theorem section14OriginalTreeActiveTop_owner_updates {d : ℕ}
    (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
    (index : Fin M.data.incidence.atomCount)
    (base : Definition73LinePhaseConfiguration d M.data.incidence) (values : Fin index.val → PhasePoint d)
    (first second : PhasePoint d) :
    let owners := actualBottomOwnerPair schedule presentations index
    M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule index.val
      (Nat.le_of_lt index.isLt) (Function.update (Function.update base owners.1 first) owners.2 second) values =
      Function.update (Function.update
        (M.section14OriginalTreeActiveTop uniqueRoot connected hasAtom allDescendants rhoZero schedule index.val
          (Nat.le_of_lt index.isLt) base values) owners.1 first) owners.2 second := by
  dsimp only [section14OriginalTreeActiveTop]
  have absent (earlier : Fin index.val) := M.section14OriginalTreeFreeOwner_ne_later
    uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
    ⟨earlier.val, Nat.lt_trans earlier.isLt index.isLt⟩ index earlier.isLt
  rw [insertFree_commute _ _ _ _ _ _ _ (fun earlier => (absent earlier).2),
    insertFree_commute _ _ _ _ _ _ _ (fun earlier => (absent earlier).1)]

end

end Boltzmann.Molecule.LabeledMolecule
