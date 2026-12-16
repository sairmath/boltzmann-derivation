module

public import Boltzmann.Molecule.Cutting.Elementary
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definition 9.4: normal, bad and good elementary molecules

Locked source: arXiv:2408.07818v3, Definition 9.4, printed pages 83--84:

> "Suppose `M'` is formed from a full molecule `M` by an operation sequence
> (Definition 8.10) and picking one sub-case at each splitting, and `M'`
> contains only elementary molecules.  The initial link structure `L` between
> the bottom ends of `M'` are inherited from that of `M` (as the operations do
> not affect any bottom end).  Note also that in the splitting steps, by
> selecting a sub-case each time, we may have made certain extra restrictions
> to the support of `Q` in (7.6).
>   Based on all this information, we now define the notions of good, normal
> and bad molecules.  Below, for any one-atom molecule `{n1}`, we denote the 4
> edges by `e1, ..., e4`, where `e1` is serial with `e3`, and `e2` is serial
> with `e4`.  For two-atom molecule `{n1, n2}`, we denote the 7 edges by
> `e1, ..., e7` with `e1` and `e7` being the fixed ends in the case of `{33}`
> molecules, see Figure 15.  Recall also the constant `v := 3^(-d-1)`.
>   (1) The following molecules are normal:
>       (a) Any `{2}` molecule.
>       (b) Any `{3}` molecule, except those described in (3a) below.
>       (c) Any `{33A}` molecule, except those described in (3b) below.
>   (2) The following molecules are bad:
>       (a) Any `{4}` molecule.
>       (b) By convention, we also view any empty end as bad.
>   (3) The following molecules are good:
>       (a) Any `{3}` molecule `X = {n}` with fixed end `e1`, where either the
>           extra restriction includes one of the following conditions:
>
>             `|t_n - t_n'| <= e^v` or `|v_ei - v_ej| <= e^v` or
>             `|x_e - x_e'| <= e^(1-v)` or `|x_ei - x_ej| <= e^(1-v)`   (9.46)
>
>           or `(ei, ej) in L`, or `(e, e') in L` (i.e. the relevant pair of
>           ends are initial linked as in Definition 3.1; see also the `1_eL`
>           factor in Definition 7.3).
>               Here in (9.46) we assume that (i) `n'` is an atom in a molecule
>           `Y` with `Y <cut X` (Definition 8.16), and `e'` is a free end or
>           bond at `n'`; (ii) `e` is a free end at `n` and `ei != ej` are two
>           ends at `n`; (iii) if `n` is O-atom, then `e'` is not serial with
>           `e1`, and `ei` not serial with `ej`.  In this case, `t_n'` and
>           `x_e'` are fixed variables, so the extra restrictions (or initial
>           link) makes `X` good.
>       (b) Any `{33A}` molecule `X = {n1, n2}` with fixed ends `(e1, e7)`,
>           where either the extra restriction includes one of the following
>           conditions:
>
>             `|x_e1 - x_e7| >= e^(1-v)` or `|v_e1 - v_e7| >= e^(1-v)` or
>             `|t_n1 - t_n2| >= e^v`,                                   (9.47)
>
>           or `l[n1] != l[n2]`.  In this case `X` is good as a `{33A}`
>           molecule without strong degeneracy.
>       (c) Any `{33B}` molecule `X = {n1, n2}` of two C-atoms with fixed ends
>           `(e1, e7)`, where the extra restriction includes both of the
>           following conditions:
>
>             `|v_ei - v_ej| >= e^v`  and  `|t_n1 - t_n2| >= e^v`.      (9.48)
>
>           Here `(ei, ej)` are two different ends at the same atom (`n1` or
>           `n2`).  In this case `X` is good as a `{33B}` molecule without weak
>           degeneracy.
>       (d) Any `{44}` molecule `X = {n1, n2}`, where the extra restriction
>           includes both of the following conditions:
>
>             `|x_e1 - x_e7| <= e^(1-v)`  and  `|v_e1 - v_e7| <= e^(1-v)`.
>                                                                       (9.49)
>
>           Here `(e1, e7)` are two free ends at `n1` and `n2` respectively,
>           such that `M` becomes a `{33A}` molecule after turning these two
>           free ends into fixed ends.  In this case the strong extra
>           restrictions (9.49) makes `X` good.
>       (e) Any `{4}` molecule `X = {n}`, where either the extra restriction
>           includes one of the following conditions:
>
>             `|v_ei - v_ej| <= e^v` or `|x_e - x_e'| <= e^(1-v)` or
>             `|x_ei - x_ej| <= e^(1-v)`,                               (9.50)
>
>           or `(ei, ej) in L`, or `(e, e') in L` (i.e. the relevant pair of
>           ends are initial linked as in Definition 3.1; see also the `1_eL`
>           factor in Definition 7.3).
>               Here in (9.50) we assume that (i) `n'` is an atom in a molecule
>           `Y` with `Y <cut X` (Definition 8.16), and `e'` is a free end or
>           bond at `n'`; (ii) `e` is a free end at `n`; (iii) `(ei, ej)` are
>           two different ends at `n`, and are non-serial when `n` is O-atom.
>           In this case, `x_e'` is a fixed variable, so the extra restrictions
>           (or initial link) makes `X` good.
>       (f) Finally, by convention, we also view an empty end `e` as good, if
>           `(e, e') in L` for some `e'`, i.e. `e` is involved in some initial
>           link.  In this case the initial link condition (see the `1_eL`
>           factor in Definition 7.3) will ensure the gain and thus we view `e`
>           as good."

Remark 9.5(1), printed page 84:

> "Note that Definition 9.4 allows for some `{4}` molecules and empty ends to
> be both good and bad; this will not cause any confusion, because in practice
> the property of good/non-good and bad/non-bad are always exploited
> independently."

## How this is represented

A cut piece is the pair `(S, A)`: `S` is the surviving atom set and `A` the
subset that Definition 8.3 cuts off as free, so the piece is described by
`piecePortForm`, `pieceDegree` and the shape predicates of Definition 8.11 in
`Boltzmann.Molecule.Cutting.Elementary`.

The analytic variables of Definition 7.3(1) do not exist in this combinatorial
layer, so they enter as an explicit parameter `SplittingData`: the scale `e`,
the dimension `d`, the position and velocity halves `x_e` and `v_e` of the
associated variable `z_e = (x_e, v_e)` of each edge, the time variable `t_n` of
each atom, the initial link relation `L` of Definition 3.1(3), the ordering
`<cut` of Definition 8.16, the layer index `l[n]`, and the record of which
ports of an already cut component carry a bond or a free end there.

Definition 8.9 splits the domain of integration into finitely many sub-cases,
and Definition 9.4 asks whether the sub-case selected "includes" one of the
printed conditions.  A sub-case is a subset of the variable space on which the
classification is used uniformly, so the conditions are read here pointwise: a
`SplittingData` is one point of the variable space that satisfies the extra
restriction, and "the extra restriction includes a condition" becomes "that
condition holds at this point".

Every edge quantity is addressed through a port, because a port of the piece
keeps the edge identity it had in `M` while only its edge form changes; the
associated variable of the piece-edge carried by a port `p` is therefore the
variable of `M.portEdge p`.  Definition 7.3's Dirac factors force all the `z_e`
along one maximal ov-segment to agree, which is exactly the identification of
variables that Definition 8.12(3) performs, so this addressing is faithful.

Clauses (2b) and (3f) speak about an empty end rather than about a molecule;
they are stated separately as `IsBadEmptyEnd` and `IsGoodEmptyEnd`, and the
piece-level `IsBadPiece` carries only clause (2a).

Two readings are recorded here explicitly.

First, `L` is a collection of unordered pairs of bottom ends, so
`SplittingData` carries the field `initialLink_symm`, which says exactly
that.  Every clause may then name an initial link in one order only, and
clauses (3a), (3e) and (3f) all do.

Second, seriality is the local notion of Definition 3.1: two edges of one
particle line meeting at one atom, which is `SerialPortsAt` here.  Clause
(3a)(iii) prints "if `n` is O-atom, then `e'` is not serial with `e1`, and
`ei` not serial with `ej`".  Under the local notion the first half holds of
its own accord whenever `e'` lies at an atom other than `n`, since `e1` lies
at `n`; the condition that carries content for the alternatives naming `e'`
is the one Proposition 9.2(1) states for the very same alternatives, printed
page 77:

> "In the second and fourth cases in (9.14), we require `i != j`, and also
> `{i, j} != {1, 3}, {2, 4}` when `M` is an O-atom.  In the third case we
> require `j != 1`, and also `j != 3` when `M` is an O-atom."

The third case of (9.14) is `|x_j - x*| <= e^(1-v)`, the counterpart of
`|x_e - x_e'| <= e^(1-v)` in (9.46), and `e3` is the edge serial with `e1`.
So the end of `X` paired with the fixed variable `x_e'` must differ from the
fixed end `e1` -- which `PieceFreeEndAt` already gives -- and, at an O-atom,
must not be serial with `e1`.  That end is the free end `e` at `n`.  Both
halves are required here: the printed `e'` non-serial with `e1`, and the
`e` non-serial with `e1` of Proposition 9.2(1).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## The constant `v = 3^(-d-1)` -/

/-- **Definition 9.4.**  "Recall also the constant `v := 3^(-d-1)`."

This is the exponent that measures the gain of one good molecule and the loss
of one bad molecule in Remark 9.5(1). -/
noncomputable def upsilon (d : ℕ) : ℝ := (3 : ℝ) ^ (-(d : ℤ) - 1)

/-- The constant `v = 3^(-d-1)` written as a positive reciprocal power. -/
theorem upsilon_eq (d : ℕ) : upsilon d = ((3 : ℝ) ^ (d + 1))⁻¹ := by
  have h : (-(d : ℤ) - 1) = -((d + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [upsilon, h, zpow_neg, zpow_natCast]

/-- The constant `v = 3^(-d-1)` is positive. -/
theorem upsilon_pos (d : ℕ) : 0 < upsilon d := by
  rw [upsilon_eq]
  positivity

/-- The constant `v = 3^(-d-1)` is smaller than one, so `e^(1-v)` is a weaker
localisation than `e` and `e^v` is a weaker one than `e`. -/
theorem upsilon_lt_one (d : ℕ) : upsilon d < 1 := by
  have h3 : (1 : ℝ) < (3 : ℝ) ^ (d + 1) := by
    induction d with
    | zero => norm_num
    | succ k ih => rw [pow_succ]; nlinarith
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (d + 1) := by positivity
  have hmul : ((3 : ℝ) ^ (d + 1))⁻¹ * (3 : ℝ) ^ (d + 1) = 1 :=
    inv_mul_cancel₀ (ne_of_gt hpos)
  rw [upsilon_eq]
  nlinarith [inv_pos.mpr hpos, hmul, h3]

/-! ## The data that a selected sub-case of Definition 8.9 provides -/

/-- The variables and the auxiliary structure that Definition 9.4 reads off a
selected sub-case of the splitting of Definition 8.9.

The fields are the paper's own objects: the scale `e`, the associated
variables `z_e = (x_e, v_e)` of Definition 7.3(1) and `t_n`, the initial link
structure `L` of Definition 3.1(3), the ordering `<cut` of Definition 8.16,
the layer index `l[n]`, and, for an atom of an already cut component, which of
its ports carried a bond or a free end there.

The last field is history that the surviving atom set `S` no longer records:
once a component `Y` has been cut, its port decoration is not a function of
`S`, while clauses (3a) and (3e) still name a free end or bond `e'` at an atom
`n'` of such a `Y`. -/
structure SplittingData (M : RawIncidence) (d : ℕ) where
  /-- The scale `e` of the hard sphere diameter. -/
  eps : ℝ
  /-- The scale is positive. -/
  eps_pos : 0 < eps
  /-- The position half `x_e` of the associated variable `z_e = (x_e, v_e)`
  of Definition 7.3(1). -/
  x : M.Edge → EuclideanSpace ℝ (Fin d)
  /-- The velocity half `v_e` of the associated variable `z_e = (x_e, v_e)`
  of Definition 7.3(1). -/
  v : M.Edge → EuclideanSpace ℝ (Fin d)
  /-- The time variable `t_n` of Definition 7.3(1). -/
  t : M.Atom → ℝ
  /-- The initial link structure `L` of Definition 3.1(3): a collection of
  pairs of bottom ends. -/
  initialLink : M.Edge → M.Edge → Prop
  /-- **Definition 3.1(3).**  The links of `L` are *unordered* pairs of
  bottom ends, so being initially linked does not depend on the order in
  which the two ends are named. -/
  initialLink_symm : ∀ e f : M.Edge, initialLink e f → initialLink f e
  /-- The ordering `<cut` of Definition 8.16 between final components;
  `precedesCut Y X` is the paper's `Y <cut X`. -/
  precedesCut : Finset M.Atom → Finset M.Atom → Prop
  /-- "`e'` is a free end or bond at `n'`", for an atom `n'` of a final
  component `Y` that has already been cut. -/
  freeEndOrBondIn : Finset M.Atom → M.Port → Prop
  /-- The layer index `l[n]` of an atom. -/
  layer : M.Atom → ℕ

/-- The threshold `e^v` of (9.46), (9.47), (9.48) and (9.50). -/
noncomputable def SplittingData.epsUpsilon {d : ℕ}
    (D : M.SplittingData d) : ℝ :=
  D.eps ^ upsilon d

/-- The threshold `e^(1-v)` of (9.46), (9.47), (9.49) and (9.50). -/
noncomputable def SplittingData.epsOneMinusUpsilon {d : ℕ}
    (D : M.SplittingData d) : ℝ :=
  D.eps ^ (1 - upsilon d)

/-- Both thresholds are positive, because the scale is. -/
theorem SplittingData.epsUpsilon_pos {d : ℕ} (D : M.SplittingData d) :
    0 < D.epsUpsilon :=
  Real.rpow_pos_of_pos D.eps_pos _

/-- The threshold `e^(1-v)` is positive, because the scale is. -/
theorem SplittingData.epsOneMinusUpsilon_pos {d : ℕ}
    (D : M.SplittingData d) : 0 < D.epsOneMinusUpsilon :=
  Real.rpow_pos_of_pos D.eps_pos _

/-- **Definition 3.1(3).**  The two orders of an initial link say the same
thing, because `L` is a collection of unordered pairs.  This is what lets
clauses (3a), (3e) and (3f) each name an initial link in one order only. -/
theorem SplittingData.initialLink_comm {d : ℕ} (D : M.SplittingData d)
    (e f : M.Edge) : D.initialLink e f ↔ D.initialLink f e :=
  ⟨D.initialLink_symm e f, D.initialLink_symm f e⟩

/-! ## Ends of a piece, and the atoms of earlier components -/

/-- "`ei` are two ends at `n`": a port of `n` carrying an end, rather than a
bond, of the piece cut off as free. -/
def PieceEndAt (M : RawIncidence) (S A : Finset M.Atom) (n : M.Atom)
    (p : M.Port) : Prop :=
  M.portAtom p = n ∧ M.piecePortForm S A p ≠ .bond

/-- "`e` is a free end at `n`", inside the piece cut off as free. -/
def PieceFreeEndAt (M : RawIncidence) (S A : Finset M.Atom) (n : M.Atom)
    (p : M.Port) : Prop :=
  M.portAtom p = n ∧ M.piecePortForm S A p = .nonemptyEnd .free

/-- "`X = {n}` with fixed end `e1`", inside the piece cut off as free. -/
def PieceFixedEndAt (M : RawIncidence) (S A : Finset M.Atom) (n : M.Atom)
    (p : M.Port) : Prop :=
  M.portAtom p = n ∧ M.piecePortForm S A p = .nonemptyEnd .fixed

/-- "`n'` is an atom in a molecule `Y` with `Y <cut X`" (Definition 8.16),
where `X` is the piece `A` being cut. -/
def PriorAtom (M : RawIncidence) {d : ℕ} (D : M.SplittingData d)
    (A : Finset M.Atom) (n' : M.Atom) : Prop :=
  ∃ Y : Finset M.Atom, D.precedesCut Y A ∧ n' ∈ Y

/-- "`n'` is an atom in a molecule `Y` with `Y <cut X` (Definition 8.16), and
`e'` is a free end or bond at `n'`", where `X` is the piece `A` being cut. -/
def PriorFreeEndOrBond (M : RawIncidence) {d : ℕ} (D : M.SplittingData d)
    (A : Finset M.Atom) (n' : M.Atom) (p' : M.Port) : Prop :=
  ∃ Y : Finset M.Atom, D.precedesCut Y A ∧ n' ∈ Y ∧
    M.portAtom p' = n' ∧ D.freeEndOrBondIn Y p'

/-! ## Definition 9.4(3): the good molecules -/

/-- **Definition 9.4(3a).**

> "Any `{3}` molecule `X = {n}` with fixed end `e1`, where either the extra
> restriction includes one of the following conditions:
>   `|t_n - t_n'| <= e^v` or `|v_ei - v_ej| <= e^v` or
>   `|x_e - x_e'| <= e^(1-v)` or `|x_ei - x_ej| <= e^(1-v)`          (9.46)
> or `(ei, ej) in L`, or `(e, e') in L` ...
>     Here in (9.46) we assume that (i) `n'` is an atom in a molecule `Y` with
> `Y <cut X` (Definition 8.16), and `e'` is a free end or bond at `n'`;
> (ii) `e` is a free end at `n` and `ei != ej` are two ends at `n`; (iii) if
> `n` is O-atom, then `e'` is not serial with `e1`, and `ei` not serial with
> `ej`."

The six alternatives are listed in the printed order: the time condition, the
velocity condition, the two position conditions, and the two initial links.

Clause (iii) is attached to the ends it constrains.  For the two alternatives
that pair two ends `ei != ej` of `X`, it is "`ei` not serial with `ej`".  For
the two alternatives that pair the free end `e` at `n` with the fixed
variable `x_e'` of an earlier component, it is both halves described in the
module header: the printed "`e'` not serial with `e1`", and the "`j != 3`
when `M` is an O-atom" of Proposition 9.2(1), which constrains the end of `X`
that is being paired, namely the free end `e` at `n`.  Only the second half
has content, because `e'` sits at an atom of an earlier component while `e1`
sits at `n`. -/
def GoodThree (M : RawIncidence) (S A : Finset M.Atom) {d : ℕ}
    (D : M.SplittingData d) : Prop :=
  ∃ n : M.Atom, A = {n} ∧ M.pieceDegree S A n = 3 ∧
    ∃ p₁ : M.Port, M.PieceFixedEndAt S A n p₁ ∧
      ((∃ n' : M.Atom, M.PriorAtom D A n' ∧
          |D.t n - D.t n'| ≤ D.epsUpsilon) ∨
        (∃ pI pJ : M.Port, M.PieceEndAt S A n pI ∧ M.PieceEndAt S A n pJ ∧
          M.portEdge pI ≠ M.portEdge pJ ∧
          (M.atomKind n = .O → ¬ M.SerialPortsAt pI pJ) ∧
          dist (D.v (M.portEdge pI)) (D.v (M.portEdge pJ)) ≤
            D.epsUpsilon) ∨
        (∃ p : M.Port, M.PieceFreeEndAt S A n p ∧
          ∃ n' : M.Atom, ∃ p' : M.Port, M.PriorFreeEndOrBond D A n' p' ∧
            (M.atomKind n = .O →
              ¬ M.SerialPortsAt p p₁ ∧ ¬ M.SerialPortsAt p' p₁) ∧
            dist (D.x (M.portEdge p)) (D.x (M.portEdge p')) ≤
              D.epsOneMinusUpsilon) ∨
        (∃ pI pJ : M.Port, M.PieceEndAt S A n pI ∧ M.PieceEndAt S A n pJ ∧
          M.portEdge pI ≠ M.portEdge pJ ∧
          (M.atomKind n = .O → ¬ M.SerialPortsAt pI pJ) ∧
          dist (D.x (M.portEdge pI)) (D.x (M.portEdge pJ)) ≤
            D.epsOneMinusUpsilon) ∨
        (∃ pI pJ : M.Port, M.PieceEndAt S A n pI ∧ M.PieceEndAt S A n pJ ∧
          M.portEdge pI ≠ M.portEdge pJ ∧
          (M.atomKind n = .O → ¬ M.SerialPortsAt pI pJ) ∧
          D.initialLink (M.portEdge pI) (M.portEdge pJ)) ∨
        (∃ p : M.Port, M.PieceFreeEndAt S A n p ∧
          ∃ n' : M.Atom, ∃ p' : M.Port, M.PriorFreeEndOrBond D A n' p' ∧
            (M.atomKind n = .O →
              ¬ M.SerialPortsAt p p₁ ∧ ¬ M.SerialPortsAt p' p₁) ∧
            D.initialLink (M.portEdge p) (M.portEdge p')))

/-- **Definition 9.4(3b).**

> "Any `{33A}` molecule `X = {n1, n2}` with fixed ends `(e1, e7)`, where
> either the extra restriction includes one of the following conditions:
>   `|x_e1 - x_e7| >= e^(1-v)` or `|v_e1 - v_e7| >= e^(1-v)` or
>   `|t_n1 - t_n2| >= e^v`,                                          (9.47)
> or `l[n1] != l[n2]`.  In this case `X` is good as a `{33A}` molecule without
> strong degeneracy." -/
def GoodThirtyThreeA (M : RawIncidence) (S A : Finset M.Atom) {d : ℕ}
    (D : M.SplittingData d) : Prop :=
  M.PieceIsThirtyThreeA S A ∧
    ∃ n₁ n₂ : M.Atom, n₁ ≠ n₂ ∧ A = {n₁, n₂} ∧
      ∃ p₁ p₇ : M.Port, M.PieceFixedEndAt S A n₁ p₁ ∧
        M.PieceFixedEndAt S A n₂ p₇ ∧
        (D.epsOneMinusUpsilon ≤
            dist (D.x (M.portEdge p₁)) (D.x (M.portEdge p₇)) ∨
          D.epsOneMinusUpsilon ≤
            dist (D.v (M.portEdge p₁)) (D.v (M.portEdge p₇)) ∨
          D.epsUpsilon ≤ |D.t n₁ - D.t n₂| ∨
          D.layer n₁ ≠ D.layer n₂)

/-- **Definition 9.4(3c).**

> "Any `{33B}` molecule `X = {n1, n2}` of two C-atoms with fixed ends
> `(e1, e7)`, where the extra restriction includes both of the following
> conditions:
>   `|v_ei - v_ej| >= e^v`  and  `|t_n1 - t_n2| >= e^v`.             (9.48)
> Here `(ei, ej)` are two different ends at the same atom (`n1` or `n2`).  In
> this case `X` is good as a `{33B}` molecule without weak degeneracy." -/
def GoodThirtyThreeB (M : RawIncidence) (S A : Finset M.Atom) {d : ℕ}
    (D : M.SplittingData d) : Prop :=
  M.PieceIsThirtyThreeB S A ∧
    ∃ n₁ n₂ : M.Atom, n₁ ≠ n₂ ∧ A = {n₁, n₂} ∧
      M.atomKind n₁ = .C ∧ M.atomKind n₂ = .C ∧
      (∃ m : M.Atom, (m = n₁ ∨ m = n₂) ∧
        ∃ pI pJ : M.Port, M.PieceEndAt S A m pI ∧ M.PieceEndAt S A m pJ ∧
          M.portEdge pI ≠ M.portEdge pJ ∧
          D.epsUpsilon ≤
            dist (D.v (M.portEdge pI)) (D.v (M.portEdge pJ))) ∧
      D.epsUpsilon ≤ |D.t n₁ - D.t n₂|

/-- **Definition 9.4(3d), the naming convention for `(e1, e7)`.**

> "Here `(e1, e7)` are two free ends at `n1` and `n2` respectively, such that
> `M` becomes a `{33A}` molecule after turning these two free ends into fixed
> ends."

Turning the two free ends of a `{44}` molecule into fixed ends drops both
degrees from 4 to 3, so the result is a `{33}` molecule; by Definition
8.11(4) it is a `{33A}` molecule exactly when one atom can be cut as free so
that the other becomes a `{2}` molecule.  Cutting `n1` as free leaves `n2`
carrying the fixed ends of the piece `{n2}` cut out of `S.erase n1`, together
with the end `e7` that has just been turned into a fixed end; the `{2}`
conditions of Definition 8.11(1) are then read on that enlarged set. -/
def IsThirtyThreeAAfterFixing (M : RawIncidence) (S : Finset M.Atom)
    (n₁ n₂ : M.Atom) (p₇ : M.Port) : Prop :=
  M.pieceDegree (S.erase n₁) {n₂} n₂ = 3 ∧
    M.piecePortForm (S.erase n₁) {n₂} p₇ ≠ .nonemptyEnd .fixed ∧
    (M.atomKind n₂ = .C →
      (∀ p ∈ insert p₇ (M.fixedPiecePortsAt (S.erase n₁) {n₂} n₂),
          M.portSide p = .top) ∨
        (∀ p ∈ insert p₇ (M.fixedPiecePortsAt (S.erase n₁) {n₂} n₂),
          M.portSide p = .bottom)) ∧
    (M.atomKind n₂ = .O →
      ∀ p ∈ insert p₇ (M.fixedPiecePortsAt (S.erase n₁) {n₂} n₂),
        ∀ q ∈ insert p₇ (M.fixedPiecePortsAt (S.erase n₁) {n₂} n₂),
          p ≠ q → ¬ M.SerialPortsAt p q)

/-- **Definition 9.4(3d).**

> "Any `{44}` molecule `X = {n1, n2}`, where the extra restriction includes
> both of the following conditions:
>   `|x_e1 - x_e7| <= e^(1-v)`  and  `|v_e1 - v_e7| <= e^(1-v)`.     (9.49)
> Here `(e1, e7)` are two free ends at `n1` and `n2` respectively, such that
> `M` becomes a `{33A}` molecule after turning these two free ends into fixed
> ends.  In this case the strong extra restrictions (9.49) makes `X` good." -/
def GoodFortyFour (M : RawIncidence) (S A : Finset M.Atom) {d : ℕ}
    (D : M.SplittingData d) : Prop :=
  M.PieceIsFortyFour S A ∧
    ∃ n₁ n₂ : M.Atom, n₁ ≠ n₂ ∧ A = {n₁, n₂} ∧
      ∃ p₁ p₇ : M.Port, M.PieceFreeEndAt S A n₁ p₁ ∧
        M.PieceFreeEndAt S A n₂ p₇ ∧
        M.IsThirtyThreeAAfterFixing S n₁ n₂ p₇ ∧
        dist (D.x (M.portEdge p₁)) (D.x (M.portEdge p₇)) ≤
          D.epsOneMinusUpsilon ∧
        dist (D.v (M.portEdge p₁)) (D.v (M.portEdge p₇)) ≤
          D.epsOneMinusUpsilon

/-- **Definition 9.4(3e).**

> "Any `{4}` molecule `X = {n}`, where either the extra restriction includes
> one of the following conditions:
>   `|v_ei - v_ej| <= e^v` or `|x_e - x_e'| <= e^(1-v)` or
>   `|x_ei - x_ej| <= e^(1-v)`,                                      (9.50)
> or `(ei, ej) in L`, or `(e, e') in L` ...
>     Here in (9.50) we assume that (i) `n'` is an atom in a molecule `Y` with
> `Y <cut X` (Definition 8.16), and `e'` is a free end or bond at `n'`;
> (ii) `e` is a free end at `n`; (iii) `(ei, ej)` are two different ends at
> `n`, and are non-serial when `n` is O-atom."

Clause (iii) here constrains only the pairs `(ei, ej)` of ends of `X`, and
says nothing about the free end `e` of the alternatives that pair `e` with
`x_e'`.  That is Proposition 9.2(2), printed page 77, which for the same
alternatives requires `i != j` and `{i, j} != {1, 3}, {2, 4}` at an O-atom
and imposes no condition in the case `|x_i - x*| <= e^(1-v)`: a `{4}`
molecule has no fixed end, so there is no `e1` for `e` to avoid. -/
def GoodFour (M : RawIncidence) (S A : Finset M.Atom) {d : ℕ}
    (D : M.SplittingData d) : Prop :=
  ∃ n : M.Atom, A = {n} ∧ M.pieceDegree S A n = 4 ∧
    ((∃ pI pJ : M.Port, M.PieceEndAt S A n pI ∧ M.PieceEndAt S A n pJ ∧
        M.portEdge pI ≠ M.portEdge pJ ∧
        (M.atomKind n = .O → ¬ M.SerialPortsAt pI pJ) ∧
        dist (D.v (M.portEdge pI)) (D.v (M.portEdge pJ)) ≤
          D.epsUpsilon) ∨
      (∃ p : M.Port, M.PieceFreeEndAt S A n p ∧
        ∃ n' : M.Atom, ∃ p' : M.Port, M.PriorFreeEndOrBond D A n' p' ∧
          dist (D.x (M.portEdge p)) (D.x (M.portEdge p')) ≤
            D.epsOneMinusUpsilon) ∨
      (∃ pI pJ : M.Port, M.PieceEndAt S A n pI ∧ M.PieceEndAt S A n pJ ∧
        M.portEdge pI ≠ M.portEdge pJ ∧
        (M.atomKind n = .O → ¬ M.SerialPortsAt pI pJ) ∧
        dist (D.x (M.portEdge pI)) (D.x (M.portEdge pJ)) ≤
          D.epsOneMinusUpsilon) ∨
      (∃ pI pJ : M.Port, M.PieceEndAt S A n pI ∧ M.PieceEndAt S A n pJ ∧
        M.portEdge pI ≠ M.portEdge pJ ∧
        (M.atomKind n = .O → ¬ M.SerialPortsAt pI pJ) ∧
        D.initialLink (M.portEdge pI) (M.portEdge pJ)) ∨
      (∃ p : M.Port, M.PieceFreeEndAt S A n p ∧
        ∃ n' : M.Atom, ∃ p' : M.Port, M.PriorFreeEndOrBond D A n' p' ∧
          D.initialLink (M.portEdge p) (M.portEdge p')))

/-- **Definition 9.4(3f).**

> "Finally, by convention, we also view an empty end `e` as good, if
> `(e, e') in L` for some `e'`, i.e. `e` is involved in some initial link.  In
> this case the initial link condition (see the `1_eL` factor in Definition
> 7.3) will ensure the gain and thus we view `e` as good."

The links of Definition 3.1(3) are unordered pairs, which is the field
`SplittingData.initialLink_symm`, so "`e` is involved in some initial link"
may be read in one order; `isGoodEmptyEnd_iff_initialLink_either` says that
reading it in both orders gives the same notion. -/
def IsGoodEmptyEnd (M : RawIncidence) {d : ℕ} (D : M.SplittingData d)
    (e : M.Edge) : Prop :=
  M.edgeForm e = .emptyEnd ∧ ∃ e' : M.Edge, D.initialLink e e'

/-- Clause (3f) read in both orders is clause (3f): an empty end involved in
some initial link, named in either order, is good. -/
theorem isGoodEmptyEnd_iff_initialLink_either {d : ℕ}
    (D : M.SplittingData d) (e : M.Edge) :
    M.IsGoodEmptyEnd D e ↔
      M.edgeForm e = .emptyEnd ∧
        ∃ e' : M.Edge, D.initialLink e e' ∨ D.initialLink e' e := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e', he'⟩ := h
    exact ⟨e', Or.inl he'⟩
  · obtain ⟨e', he' | he'⟩ := h
    · exact ⟨e', he'⟩
    · exact ⟨e', D.initialLink_symm e' e he'⟩

/-- **Definition 9.4(3).**  A piece cut off as free is a good molecule when it
is covered by one of clauses (3a)--(3e).  Clause (3f) is about an empty end
rather than a molecule and is `IsGoodEmptyEnd`. -/
def IsGoodPiece (M : RawIncidence) (S A : Finset M.Atom) {d : ℕ}
    (D : M.SplittingData d) : Prop :=
  M.GoodThree S A D ∨ M.GoodThirtyThreeA S A D ∨
    M.GoodThirtyThreeB S A D ∨ M.GoodFortyFour S A D ∨ M.GoodFour S A D

/-! ## Definition 9.4(2): the bad molecules -/

/-- **Definition 9.4(2a).**  "Any `{4}` molecule."

Clause (2b), "by convention, we also view any empty end as bad", is about an
empty end rather than a molecule and is `IsBadEmptyEnd`. -/
def IsBadPiece (M : RawIncidence) (S A : Finset M.Atom) : Prop :=
  M.PieceIsFour S A

/-- **Definition 9.4(2b).**  "By convention, we also view any empty end as
bad." -/
def IsBadEmptyEnd (M : RawIncidence) (e : M.Edge) : Prop :=
  M.edgeForm e = .emptyEnd

/-! ## Definition 9.4(1): the normal molecules -/

/-- **Definition 9.4(1).**

> "(a) Any `{2}` molecule.
>  (b) Any `{3}` molecule, except those described in (3a) below.
>  (c) Any `{33A}` molecule, except those described in (3b) below." -/
def IsNormalPiece (M : RawIncidence) (S A : Finset M.Atom) {d : ℕ}
    (D : M.SplittingData d) : Prop :=
  M.PieceIsTwo S A ∨
    (M.PieceIsThree S A ∧ ¬ M.GoodThree S A D) ∨
    (M.PieceIsThirtyThreeA S A ∧ ¬ M.GoodThirtyThreeA S A D)

/-! ## The shape underlying each clause -/

/-- A piece consisting of one atom of a prescribed degree: the shape shared by
Definition 8.11(1), (2) and (3). -/
def PieceIsSingleOfDegree (M : RawIncidence) (S A : Finset M.Atom) (k : ℕ) :
    Prop :=
  ∃ n : M.Atom, A = {n} ∧ M.pieceDegree S A n = k

/-- A piece consisting of two distinct atoms of a prescribed degree: the shape
shared by Definition 8.11(4) and (5). -/
def PieceIsPairOfDegree (M : RawIncidence) (S A : Finset M.Atom) (k : ℕ) :
    Prop :=
  ∃ m n : M.Atom, m ≠ n ∧ A = {m, n} ∧
    M.pieceDegree S A m = k ∧ M.pieceDegree S A n = k

/-- A `{2}` molecule is a one-atom piece of degree 2. -/
theorem pieceIsSingleOfDegree_of_pieceIsTwo {S A : Finset M.Atom}
    (h : M.PieceIsTwo S A) : M.PieceIsSingleOfDegree S A 2 := by
  obtain ⟨n, hA, htwo⟩ := h
  exact ⟨n, hA, htwo.1⟩

/-- A `{3}` molecule is a one-atom piece of degree 3. -/
theorem pieceIsSingleOfDegree_of_pieceIsThree {S A : Finset M.Atom}
    (h : M.PieceIsThree S A) : M.PieceIsSingleOfDegree S A 3 := by
  obtain ⟨n, hA, hdeg⟩ := h
  exact ⟨n, hA, hdeg⟩

/-- A `{4}` molecule is a one-atom piece of degree 4. -/
theorem pieceIsSingleOfDegree_of_pieceIsFour {S A : Finset M.Atom}
    (h : M.PieceIsFour S A) : M.PieceIsSingleOfDegree S A 4 := by
  obtain ⟨n, hA, hdeg⟩ := h
  exact ⟨n, hA, hdeg⟩

/-- A `{33}` molecule is a two-atom piece of degree 3. -/
theorem pieceIsPairOfDegree_of_pieceIsThirtyThree {S A : Finset M.Atom}
    (h : M.PieceIsThirtyThree S A) : M.PieceIsPairOfDegree S A 3 := by
  obtain ⟨m, n, hmn, hA, -, hm, hn⟩ := h
  exact ⟨m, n, hmn, hA, hm, hn⟩

/-- A `{44}` molecule is a two-atom piece of degree 4. -/
theorem pieceIsPairOfDegree_of_pieceIsFortyFour {S A : Finset M.Atom}
    (h : M.PieceIsFortyFour S A) : M.PieceIsPairOfDegree S A 4 := by
  obtain ⟨m, n, hmn, hA, -, hm, hn⟩ := h
  exact ⟨m, n, hmn, hA, hm, hn⟩

/-- One piece cannot be a one-atom piece of two different degrees. -/
theorem false_of_pieceIsSingleOfDegree {S A : Finset M.Atom} {j k : ℕ}
    (hj : M.PieceIsSingleOfDegree S A j)
    (hk : M.PieceIsSingleOfDegree S A k) (hne : j ≠ k) : False := by
  obtain ⟨n, hA, hn⟩ := hj
  obtain ⟨m, hA', hm⟩ := hk
  have hnm : n = m := by
    have hsing : ({n} : Finset M.Atom) = {m} := by rw [← hA, hA']
    exact Finset.singleton_inj.mp hsing
  subst hnm
  omega

/-- One piece cannot be both a one-atom piece and a two-atom piece. -/
theorem false_of_pieceIsSinglePair {S A : Finset M.Atom} {j k : ℕ}
    (hj : M.PieceIsSingleOfDegree S A j)
    (hk : M.PieceIsPairOfDegree S A k) : False := by
  obtain ⟨n, hA, -⟩ := hj
  obtain ⟨a, b, hab, hA', -, -⟩ := hk
  have h1 : A.card = 1 := by rw [hA]; exact Finset.card_singleton n
  have h2 : A.card = 2 := by rw [hA']; exact Finset.card_pair hab
  omega

/-- One piece cannot be a two-atom piece of two different degrees. -/
theorem false_of_pieceIsPairOfDegree {S A : Finset M.Atom} {j k : ℕ}
    (hj : M.PieceIsPairOfDegree S A j)
    (hk : M.PieceIsPairOfDegree S A k) (hne : j ≠ k) : False := by
  obtain ⟨a, b, -, hA, ha, hb⟩ := hj
  obtain ⟨c, _d, -, hA', hc, -⟩ := hk
  have hmem : c ∈ A := by rw [hA']; exact Finset.mem_insert_self c {_d}
  rw [hA] at hmem
  rcases Finset.mem_insert.mp hmem with h | h
  · subst h; omega
  · rw [Finset.mem_singleton] at h
    subst h; omega

/-! ## The shape of each clause of Definition 9.4 -/

/-- A good molecule of clause (3a) is a `{3}` molecule. -/
theorem pieceIsThree_of_goodThree {S A : Finset M.Atom} {d : ℕ}
    {D : M.SplittingData d} (h : M.GoodThree S A D) :
    M.PieceIsThree S A := by
  obtain ⟨n, hA, hdeg, -⟩ := h
  exact ⟨n, hA, hdeg⟩

/-- A good molecule of clause (3e) is a `{4}` molecule. -/
theorem pieceIsFour_of_goodFour {S A : Finset M.Atom} {d : ℕ}
    {D : M.SplittingData d} (h : M.GoodFour S A D) :
    M.PieceIsFour S A := by
  obtain ⟨n, hA, hdeg, -⟩ := h
  exact ⟨n, hA, hdeg⟩

/-- Every good molecule is elementary in the sense of Definition 8.11. -/
theorem pieceIsElementary_of_isGoodPiece {S A : Finset M.Atom} {d : ℕ}
    {D : M.SplittingData d} (h : M.IsGoodPiece S A D) :
    M.PieceIsElementary S A := by
  rcases h with hg | hg | hg | hg | hg
  · exact M.pieceIsElementary_of_pieceIsThree (pieceIsThree_of_goodThree hg)
  · exact M.pieceIsElementary_of_pieceIsThirtyThree hg.1.1
  · exact M.pieceIsElementary_of_pieceIsThirtyThree hg.1.1
  · exact Or.inr (Or.inr (Or.inr (Or.inr hg.1)))
  · exact M.pieceIsElementary_of_pieceIsFour (pieceIsFour_of_goodFour hg)

/-- Every normal molecule is elementary in the sense of Definition 8.11. -/
theorem pieceIsElementary_of_isNormalPiece {S A : Finset M.Atom} {d : ℕ}
    {D : M.SplittingData d} (h : M.IsNormalPiece S A D) :
    M.PieceIsElementary S A := by
  rcases h with hn | hn | hn
  · exact M.pieceIsElementary_of_pieceIsTwo hn
  · exact M.pieceIsElementary_of_pieceIsThree hn.1
  · exact M.pieceIsElementary_of_pieceIsThirtyThreeA hn.1

/-- Every bad molecule is elementary in the sense of Definition 8.11. -/
theorem pieceIsElementary_of_isBadPiece {S A : Finset M.Atom}
    (h : M.IsBadPiece S A) : M.PieceIsElementary S A :=
  M.pieceIsElementary_of_pieceIsFour h

/-! ## Remark 9.5(1): which classes overlap -/

/-- No molecule is both good and normal.  Clauses (1b) and (1c) exclude
exactly the molecules of clauses (3a) and (3b), and the remaining good clauses
name shapes that no normal clause names. -/
theorem not_isNormalPiece_of_isGoodPiece {S A : Finset M.Atom} {d : ℕ}
    {D : M.SplittingData d} (hgood : M.IsGoodPiece S A D) :
    ¬ M.IsNormalPiece S A D := by
  intro hnormal
  rcases hgood with hg | hg | hg | hg | hg
  · rcases hnormal with hn | hn | hn
    · exact false_of_pieceIsSingleOfDegree
        (pieceIsSingleOfDegree_of_pieceIsTwo hn)
        (pieceIsSingleOfDegree_of_pieceIsThree
          (pieceIsThree_of_goodThree hg)) (by decide)
    · exact hn.2 hg
    · exact false_of_pieceIsSinglePair
        (pieceIsSingleOfDegree_of_pieceIsThree
          (pieceIsThree_of_goodThree hg))
        (pieceIsPairOfDegree_of_pieceIsThirtyThree hn.1.1)
  · rcases hnormal with hn | hn | hn
    · exact false_of_pieceIsSinglePair
        (pieceIsSingleOfDegree_of_pieceIsTwo hn)
        (pieceIsPairOfDegree_of_pieceIsThirtyThree hg.1.1)
    · exact false_of_pieceIsSinglePair
        (pieceIsSingleOfDegree_of_pieceIsThree hn.1)
        (pieceIsPairOfDegree_of_pieceIsThirtyThree hg.1.1)
    · exact hn.2 hg
  · rcases hnormal with hn | hn | hn
    · exact false_of_pieceIsSinglePair
        (pieceIsSingleOfDegree_of_pieceIsTwo hn)
        (pieceIsPairOfDegree_of_pieceIsThirtyThree hg.1.1)
    · exact false_of_pieceIsSinglePair
        (pieceIsSingleOfDegree_of_pieceIsThree hn.1)
        (pieceIsPairOfDegree_of_pieceIsThirtyThree hg.1.1)
    · exact hg.1.2 hn.1
  · rcases hnormal with hn | hn | hn
    · exact false_of_pieceIsSinglePair
        (pieceIsSingleOfDegree_of_pieceIsTwo hn)
        (pieceIsPairOfDegree_of_pieceIsFortyFour hg.1)
    · exact false_of_pieceIsSinglePair
        (pieceIsSingleOfDegree_of_pieceIsThree hn.1)
        (pieceIsPairOfDegree_of_pieceIsFortyFour hg.1)
    · exact false_of_pieceIsPairOfDegree
        (pieceIsPairOfDegree_of_pieceIsThirtyThree hn.1.1)
        (pieceIsPairOfDegree_of_pieceIsFortyFour hg.1) (by decide)
  · rcases hnormal with hn | hn | hn
    · exact false_of_pieceIsSingleOfDegree
        (pieceIsSingleOfDegree_of_pieceIsTwo hn)
        (pieceIsSingleOfDegree_of_pieceIsFour
          (pieceIsFour_of_goodFour hg)) (by decide)
    · exact false_of_pieceIsSingleOfDegree
        (pieceIsSingleOfDegree_of_pieceIsThree hn.1)
        (pieceIsSingleOfDegree_of_pieceIsFour
          (pieceIsFour_of_goodFour hg)) (by decide)
    · exact false_of_pieceIsSinglePair
        (pieceIsSingleOfDegree_of_pieceIsFour
          (pieceIsFour_of_goodFour hg))
        (pieceIsPairOfDegree_of_pieceIsThirtyThree hn.1.1)

/-- No molecule is both normal and bad: clause (2a) names the `{4}` shape,
which none of the normal clauses names. -/
theorem not_isBadPiece_of_isNormalPiece {S A : Finset M.Atom} {d : ℕ}
    {D : M.SplittingData d} (hnormal : M.IsNormalPiece S A D) :
    ¬ M.IsBadPiece S A := by
  intro hbad
  rcases hnormal with hn | hn | hn
  · exact false_of_pieceIsSingleOfDegree
      (pieceIsSingleOfDegree_of_pieceIsTwo hn)
      (pieceIsSingleOfDegree_of_pieceIsFour hbad) (by decide)
  · exact false_of_pieceIsSingleOfDegree
      (pieceIsSingleOfDegree_of_pieceIsThree hn.1)
      (pieceIsSingleOfDegree_of_pieceIsFour hbad) (by decide)
  · exact false_of_pieceIsSinglePair
      (pieceIsSingleOfDegree_of_pieceIsFour hbad)
      (pieceIsPairOfDegree_of_pieceIsThirtyThree hn.1.1)

/-- **Remark 9.5(1), first half.**  "Definition 9.4 allows for some `{4}`
molecules ... to be both good and bad": a molecule good by clause (3e) is bad
by clause (2a). -/
theorem isBadPiece_of_goodFour {S A : Finset M.Atom} {d : ℕ}
    {D : M.SplittingData d} (h : M.GoodFour S A D) : M.IsBadPiece S A :=
  pieceIsFour_of_goodFour h

/-- **Remark 9.5(1), second half.**  "Definition 9.4 allows for some ... empty
ends to be both good and bad": an empty end good by clause (3f) is bad by
clause (2b). -/
theorem isBadEmptyEnd_of_isGoodEmptyEnd {d : ℕ} {D : M.SplittingData d}
    {e : M.Edge} (h : M.IsGoodEmptyEnd D e) : M.IsBadEmptyEnd e :=
  h.1

end RawIncidence

end Boltzmann.Molecule
