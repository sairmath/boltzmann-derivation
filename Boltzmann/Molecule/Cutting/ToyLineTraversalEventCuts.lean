module

public import Boltzmann.Molecule.Cutting.ToyLineTraversalIndices
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Data.NNReal.Basic

/-!
# Actual traversal events between the original time endpoints

The cuts are `0`, the times of the original traversal atoms in their
original list order, and the supplied horizon. Parent time increase makes
that order strict. The edge at position `i` corresponds to the consecutive
gap with endpoints `cuts i` and `cuts (i + 1)`; the serial transition at
atom `i` joins the two gaps at that atom's actual time.

No traversal, atom ordering, or edge carrier is replaced by a cardinality
argument, and no collision or free-flight property is assumed or asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LineTraversal

open scoped NNReal

/-- Original atom times, with the original initial and terminal endpoints. -/
def toyEventCuts {M : RawIncidence} {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (time : M.Atom → ℝ≥0)
    (horizon : ℝ≥0) : Fin (walk.atoms.length + 2) → ℝ≥0 :=
  Fin.snoc (Fin.cons 0 (fun index => time (walk.atoms.get index))) horizon

/-- The first original cut is zero. -/
@[simp] theorem toyEventCuts_zero {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (time : M.Atom → ℝ≥0)
    (horizon : ℝ≥0) : walk.toyEventCuts time horizon 0 = 0 := by
  unfold toyEventCuts
  rw [Fin.snoc_apply_zero, Fin.cons_zero]

/-- The final original cut is the supplied horizon. -/
@[simp] theorem toyEventCuts_last {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (time : M.Atom → ℝ≥0)
    (horizon : ℝ≥0) :
    walk.toyEventCuts time horizon (Fin.last (walk.atoms.length + 1)) = horizon := by
  simp only [toyEventCuts, Fin.snoc_last]

/-- Each internal cut reads the actual original atom at its list index. -/
@[simp] theorem toyEventCuts_atom {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (time : M.Atom → ℝ≥0)
    (horizon : ℝ≥0) (index : Fin walk.atoms.length) :
    walk.toyEventCuts time horizon index.succ.castSucc = time (walk.atoms.get index) := by
  simp only [toyEventCuts, Fin.snoc_castSucc, Fin.cons_succ]

/-- Original parent time increase orders the actual traversal's atom times. -/
theorem toy_atomTime_strictMono {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (time : M.Atom → ℝ≥0)
    (hparent : ∀ parent child, M.Parent parent child → time child < time parent) :
    StrictMono (fun index : Fin walk.atoms.length => time (walk.atoms.get index)) := by
  letI : IsTrans M.Atom (fun first second => time first < time second) :=
    ⟨fun _ _ _ hfirst hsecond => hfirst.trans hsecond⟩
  have hchain : walk.atoms.IsChain (fun first second => time first < time second) :=
    walk.atoms_isChain_child.imp (fun first second hchild => hparent second first hchild)
  intro first second hlt
  exact (List.isChain_iff_pairwise.mp hchain).rel_get_of_lt hlt

private theorem cons_strictMono {n : ℕ} (times : Fin n → ℝ≥0)
    (hmono : StrictMono times) (hpositive : ∀ index, 0 < times index) :
    StrictMono (Fin.cons 0 times) := by
  cases n with
  | zero =>
      intro first second hlt
      have : ¬ first < second := by omega
      exact (this hlt).elim
  | succ n => exact strictMono_vecCons.mpr ⟨hpositive 0, hmono⟩

private theorem snoc_strictMono {n : ℕ} (times : Fin n → ℝ≥0)
    (horizon : ℝ≥0) (hmono : StrictMono times)
    (hbefore : ∀ index, times index < horizon) :
    StrictMono (Fin.snoc times horizon) := by
  intro first second hlt
  induction second using Fin.lastCases with
  | last =>
      induction first using Fin.lastCases with
      | last => exact (lt_irrefl _ hlt).elim
      | cast first => simpa using hbefore first
  | cast second =>
      induction first using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _) hlt).elim
      | cast first =>
          simpa using hmono (Fin.castSucc_lt_castSucc_iff.mp hlt)

/-- The actual original event cuts are strictly increasing. The endpoint
bounds are required for the actual atoms in this traversal only. -/
theorem toyEventCuts_strictMono {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (time : M.Atom → ℝ≥0)
    (horizon : ℝ≥0)
    (hparent : ∀ parent child, M.Parent parent child → time child < time parent)
    (hwindow : ∀ atom ∈ walk.atoms, 0 < time atom ∧ time atom < horizon) :
    StrictMono (walk.toyEventCuts time horizon) := by
  have hatom (index : Fin walk.atoms.length) := hwindow _ (List.get_mem _ index)
  have hstart := hwindow start walk.current_mem_atoms
  apply snoc_strictMono
  · exact cons_strictMono _ (walk.toy_atomTime_strictMono time hparent)
      (fun index => (hatom index).1)
  · intro index
    induction index using Fin.cases with
    | zero => simpa using hstart.1.trans hstart.2
    | succ index => simpa using (hatom index).2

/-- Each original edge gap is nonempty and lies between zero and the
supplied horizon, using its actual consecutive cut indices. -/
theorem toyEventCuts_gap {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (time : M.Atom → ℝ≥0)
    (horizon : ℝ≥0)
    (hparent : ∀ parent child, M.Parent parent child → time child < time parent)
    (hwindow : ∀ atom ∈ walk.atoms, 0 < time atom ∧ time atom < horizon)
    (index : Fin (walk.atoms.length + 1)) :
    walk.toyEventCuts time horizon index.castSucc <
        walk.toyEventCuts time horizon index.succ ∧
      (Set.Ioo (walk.toyEventCuts time horizon index.castSucc)
        (walk.toyEventCuts time horizon index.succ)).Nonempty ∧
      Set.Ioo (walk.toyEventCuts time horizon index.castSucc)
        (walk.toyEventCuts time horizon index.succ) ⊆ Set.Ioo 0 horizon := by
  have hmono := walk.toyEventCuts_strictMono time horizon hparent hwindow
  have hlt := hmono index.castSucc_lt_succ
  refine ⟨hlt, Set.nonempty_Ioo.mpr hlt, ?_⟩
  intro value hvalue
  constructor
  · exact (show (0 : ℝ≥0) ≤ _ from zero_le).trans_lt hvalue.1
  · exact hvalue.2.trans_le (by
      simpa using hmono.monotone (Fin.le_last index.succ))

/-- The two adjacent original edge gaps meet at their actual serial atom's
time. The edges are literal traversal reads, not edges selected by counts. -/
theorem toyEventCuts_serialAt {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (time : M.Atom → ℝ≥0)
    (horizon : ℝ≥0) (index : Fin walk.atoms.length) :
    M.SerialAt (walk.atoms.get index)
      (walk.edges.get ⟨index.val, by
        have hlength := walk.length_edges_eq_length_atoms_add_one
        omega⟩)
      (walk.edges.get ⟨index.val + 1, by
        have hlength := walk.length_edges_eq_length_atoms_add_one
        omega⟩) ∧
      walk.toyEventCuts time horizon index.castSucc.succ = time (walk.atoms.get index) ∧
      walk.toyEventCuts time horizon index.succ.castSucc = time (walk.atoms.get index) := by
  refine ⟨walk.toy_serialAt_get index, ?_, walk.toyEventCuts_atom time horizon index⟩
  simpa only [Fin.succ_castSucc] using walk.toyEventCuts_atom time horizon index

end Boltzmann.Molecule.RawIncidence.LineTraversal
