module

public import Boltzmann.Molecule.Cutting.Definition94

/-!
# Definition 12.4: strongly degenerate and primitive atom pairs

Locked source: arXiv:2408.07818v3, Definition 12.4, printed page 132:

> "Let `M` be a molecule as in Proposition 10.4.  Define a pair of atoms
> `{n, n′}` in `M` to be strongly degenerate if (i) they are ov-adjacent and
> in the same layer (`ℓ[n] = ℓ[n′]`); (ii) there exist edges `(e, e′)` at `n`
> and `n′` respectively, such that cutting `{n, n′}` as free in `M` and
> turning `(e, e′)` into fixed ends results in a `{33A}` molecule, as in
> Definition 8.11; (iii) we have the restriction that `|x_e − x_{e′}| ≤ ε^{1−υ}`
> and `|v_e − v_{e′}| ≤ ε^{1−υ}`.
> We also define an atom pair `{n, n′}` in `M` to be primitive, if they are in
> the same layer (`ℓ[n] = ℓ[n′]`), `n` is ov-parent of `n′`, and there do not
> exist C-atoms `q_j` (`1 ≤ j ≤ r`) with `r ≥ 1`, such that `q_{j+1}` is
> ov-child of `q_j` for each `j` with `q_0 = n` and `q_{r+1} = n′`."

Clause (ii) is read on the component cut off the whole molecule
(Definition 8.3): the piece `{n, n′}` of the whole molecule is a `{44}`
molecule with free ends `e` at `n` and `e′` at `n′` which becomes a `{33A}`
molecule once these are turned into fixed ends, the notion already used by
Definition 9.4(3d).  A molecule is always regular (Definition 8.2, "this
property will be assumed for all the molecules studied below"), so the
`{33A}` molecule obtained after fixing `e` and `e′` is regular: at an O-atom
the new fixed end is serial with a free end (`RegularAfterFixing`); this is
the clause the proof of Proposition 12.5, Choice 3 (page 134) invokes
("the edge `e′_j` cannot be serial with the bonds between `n_j` and `n′_j`,
otherwise `{n_j, n′_j}` will not be regular").  Clause (iii) is a
restriction of the support, read on the sub-case restriction of the goodness
context.  Consequently a strongly
degenerate pair cut as free from the whole molecule is a good `{44}`
molecule, the observation opening Choice 1 in the proof of Proposition 12.5
(page 133).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-- The component cut off the whole molecule by cutting a pair as free. -/
noncomputable def pairPiece (M : RawIncidence) (n n' : M.Atom) : M.CutComponent :=
  (CutComponent.whole M).piece {n, n'}

/-- **Definition 8.2 for the fixed end `e` at an O-atom:** every port serial
with `e` carries a free end of the component. -/
def CutComponent.RegularAfterFixing (X : M.CutComponent) (e : M.Port) : Prop :=
  M.atomKind (M.portAtom e) = .O → ∀ q : M.Port, M.SerialPortsAt e q →
    X.portForm q = .nonemptyEnd .free

/-- **Definition 12.4, strongly degenerate pair.** -/
def GoodnessContext.StronglyDegeneratePair {d : ℕ} (ctx : GoodnessContext d M)
    (n n' : M.Atom) : Prop :=
  n ≠ n' ∧ M.OvAdjacent n n' ∧ ctx.layers.atomLayer n = ctx.layers.atomLayer n' ∧
    ∃ e e' : M.Port, M.portAtom e = n ∧ M.portAtom e' = n' ∧
      (M.pairPiece n n').IsFortyFour ∧
      (M.pairPiece n n').IsFreePort e ∧ (M.pairPiece n n').IsFreePort e' ∧
      (M.pairPiece n n').BecomesThirtyThreeA n n' e e' ∧
      (M.pairPiece n n').RegularAfterFixing e ∧ (M.pairPiece n n').RegularAfterFixing e' ∧
      ctx.PositionsNear (M.portEdge e) (M.portEdge e') ∧
      ctx.VelocitiesNearWeak (M.portEdge e) (M.portEdge e')

/-- **Definition 12.4, primitive pair.**  `n` is an ov-parent of `n′` in the
same layer, and no chain of C-atoms `q_1, …, q_r` (`r ≥ 1`) descends by
ov-childhood from `n` to `n′`. -/
def PrimitivePair (M : RawIncidence) (layers : LayerData M) (n n' : M.Atom) : Prop :=
  layers.atomLayer n = layers.atomLayer n' ∧ M.OvParent n n' ∧
    ¬ ∃ chain : List M.Atom, chain ≠ [] ∧ (∀ q ∈ chain, M.atomKind q = .C) ∧
      List.IsChain M.OvParent (n :: chain ++ [n'])

/-- **A strongly degenerate pair cut as free is a good `{44}` molecule**
(Definition 9.4(3d)); this is the first step of Choice 1 in the proof of
Proposition 12.5. -/
theorem GoodnessContext.isGoodFortyFour_pairPiece_of_stronglyDegeneratePair {d : ℕ}
    (ctx : GoodnessContext d M) {n n' : M.Atom} (h : ctx.StronglyDegeneratePair n n') :
    ctx.IsGoodFortyFour (M.pairPiece n n') := by
  obtain ⟨hne, _, _, e, e', he, he', hfour, hfree, hfree', hbecomes, _, _, hpos, hvel⟩ := h
  exact ⟨hfour, n, n', hne, by rw [pairPiece, CutComponent.piece_atoms], e, e', hfree, he,
    hfree', he', hbecomes, hpos, hvel⟩

/-- The pair is symmetric in its two atoms. -/
theorem GoodnessContext.StronglyDegeneratePair.symm {d : ℕ} {ctx : GoodnessContext d M}
    {n n' : M.Atom} (h : ctx.StronglyDegeneratePair n n') : ctx.StronglyDegeneratePair n' n := by
  obtain ⟨hne, hadj, hlayer, e, e', he, he', hfour, hfree, hfree', hbecomes, hreg, hreg', hpos,
    hvel⟩ := h
  have hpair : ({n', n} : Finset M.Atom) = {n, n'} := Finset.pair_comm n' n
  have hpiece : M.pairPiece n' n = M.pairPiece n n' := by
    unfold pairPiece; rw [hpair]
  refine ⟨Ne.symm hne, ovAdjacent_symm hadj, hlayer.symm, e', e, he', he, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hpiece]; exact hfour
  · rw [hpiece]; exact hfree'
  · rw [hpiece]; exact hfree
  · rw [hpiece]
    exact hbecomes.symm
  · rw [hpiece]; exact hreg'
  · rw [hpiece]; exact hreg
  · intro z hz
    rw [dist_comm]
    exact hpos z hz
  · intro z hz
    rw [dist_comm]
    exact hvel z hz

end Boltzmann.Molecule.RawIncidence
