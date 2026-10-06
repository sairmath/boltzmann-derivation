module

public import Boltzmann.Molecule.Cutting.Definition128
public import Boltzmann.Molecule.Cutting.LayerSelection
public import Boltzmann.Molecule.Cutting.PLAscentRecursion
public import Boltzmann.Molecule.Cutting.PLExceptions
public import Boltzmann.Molecule.Cutting.Section122
public import Mathlib.Tactic.NormNum

/-!
# Proposition 12.11: the combinatorial core

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), printed pages 140-142.

## Proposition 12.11 and the plan of its proof, printed page 140, verbatim

> "**Proposition 12.11.**  Proposition 9.7 is true, if the total number of
> cyclic clusters `R >= (C10*)^{-1} rho`.
>
> *Proof.*  In this proof we may assume that `|H| <= (C12*)^{-1} rho`, and
> restrict that `M` contains at most `(C12*)^{-1} rho` disjoint strongly
> degenerate primitive pairs ... Recall our goal is to prove (12.11) (see
> Reduction 1), which we repeat here as
>
>     (v/2) . #good - d . #{4} >= (C11*)^{-1} . rho,                  (12.14)
>
> where we also treat all `{33A}` molecules as good.
>    In the proof, we fix a layer `l1` such that `R_l1 >~ R >~ rho` and
> `R_l1 >> R_l'` for each `l' > l1` (see (12.15) below), then the number of
> cyclic cluster in `M_l1` is at least `>= Gamma^{-1} . R_l1 >~ rho` as each
> cyclic cluster contributes at most `Gamma` to `rho(M_l')`.  We could exploit
> the `>~ rho` cyclic clusters in `M_l1` using Proposition 12.2 (4), except
> when these cyclic clusters belong to many different components in `M_l1`.
> In the latter case, we start from `M_l1` and keep going up to include more
> layers, until these cyclic clusters are almost connected to each other ...
> Then, at the layer of transition, the relevant molecule will be a union
> `MU u MD`, where `MD` is the union of thin layers before the transition, and
> `MU` is the newly included thin layer (which is a forest).  We are then in
> the situation of Proposition 12.10, so applying it leads to an acceptable
> upper bound on `#{4}` and lower bound on `#{33}`.
>    To start, we hoose a maximal `l1 in [1 : l]` (which always exists because
> `R >= (C10*)^{-1} rho`), such that
>
>     R_l1 > (C6*)^{-l1} . (C10*)^{-1} rho ;
>     R_l' <= (C6*)^{-l'} . (C10*)^{-1} rho < (C6*)^{-1} . R_l1,
>                                              for all l1 < l' <= l.   (12.15)
>
> Note that, since each cyclic cluster `W subset M_l1` satisfies
> `rho(W) <= Gamma` and thus contribute at most `Gamma` to `rho(M_l1)`, and
> joining the clusters by O-atoms does not create new independent cycles (and
> thus does not increase `rho(M_l1)`), we know that the number of cyclic
> clusters in `M_l1` is at least `Gamma^{-1} . R_l1`.
>    Consider all the components of `M_l1` (i.e. layer `l1`) that contain at
> least one cyclic cluster, let them be `X_j` (`1 <= j <= N`) where `N` is the
> total number of such components, and let their union be `X`.  If
> `N < (C5*)^{-1} . R_l1` (which includes when `l1 = l`, because in this case
> `N <= |H|` by repeating the (PL) argument in the proof of Proposition 12.3,
> and note also that `C12* >> C10*`), then we
>    (i) Cut `X` as free, then cut `M_>l1` as free from `M\X` and cut it into
>        elementary molecules using UP;
>   (ii) Then cut `M_<l1 u (M_l1 \ X)` into elementary molecules using DOWN."

## The two cases, printed page 141, verbatim

> "It is easy to see that this can always be done, and the contribution of
> these steps to `#{4}` is at most `2|H|` by repeating the (PL) argument as
> above ...  The same proof of Proposition 12.5 implies that each cyclic
> cluster provides one good molecule, so for the contribution of the cuttings
> involving `X` we have `#good >= Gamma^{-1} . R_l1` and `#{4} <= N`, which
> easily implies (12.14), in view of `N < (C5*)^{-1} . R_l1`, and (12.15) and
> that `|H| <= (C12*)^{-1} . rho`.
>    Now assume `N >= (C5*)^{-1} R_l1` (in particular we must have `l1 < l`).
> We then perform layer refining (Definition 12.8) for each layer
> `l1 < l' <= l`.  After that, for each thin layer `z >= (l1, 0)` (where we
> identify the unrefined layer `l1` with `(l1, 0)`), define
>
>     N_z := number of components of M~_[(l1,0):z] that contains some X_j
>            (1 <= j <= N).                                            (12.16)
>
> Note that for `z = (l1, 0)` we have `N_z = N`, and for `z` being the highest
> thin layer of `M`, we have
>
>     N_z <= |H| + (2 Gamma + 4) sum_{l' > l1} R_l' < C2* (C6*)^{-1} . R_l1;
>                                                                      (12.17)
>
> this is proved by repeating the (PL) argument in the proof of Proposition
> 12.3 but using Proposition 12.9 (3), (6) and (7).  In fact, start from any
> component `Z` in `M~_[(l1,0):z]`; by dividing each layer `l' > l1` into thin
> layers and using Proposition 12.9 (3), with at most
> `(Gamma + 1) sum_{l' > l1} R_l'` exceptions, we may assume `Z` contains a
> component of `M~_(l',0)` for some `l' >= l1` (note that the layer `l1` or
> `(l1, 0)` is unrefined).  Then by Proposition 12.9 (6) and Proposition
> 10.4 (5), this `Z` must intersect a particle line
> `p in r(M_l') subset p(M_{l'+1})`.  By Proposition 12.9 (7), with at most
> `2 R_{l'+1}` exceptions, this `p` must either intersect a component of
> `M~_(l'+1,0)` (in which case this component must be contained in `Z`, as `p`
> can intersect at most one component of `M~_[(l1,0):z]`, see Remark 10.5), or
> intersect a component of `M~_(l'+1,k)` (`k >= 1`) (in which case this
> component must be contained in `Z`, leading to at most `(Gamma + 1) R_{l'+1}`
> choices for `Z` due to Proposition 12.9 (3)), or belong to `r(M_{l'+1})`.
> In any case, by excluding the `2 R_{l'+1} + (Gamma + 1) R_{l'+1}` exceptions,
> this `Z` must intersect a particle line `p' in r(M_{l'+1})` ...  Repeating
> this process until reaching `r(M_l) = H` (at which time `Z` will intersect
> one of the `|H|` particle lines, leading to at most `|H|` choices) will then
> lead to at most
>
>     |H| + (Gamma + 1) sum_{l' > l1} R_l'
>           + sum_{l' >= l1} (2 R_{l'+1} + (Gamma + 1) R_{l'+1})
>
> choices for `Z`, which proves (12.17).
>    Now, using (12.17), we see that there exists a (maximal) thin layer
> `z >= (l1, 0)`, which is not the highest thin layer of `M`, such that
>
>     N_z >= (C5*)^{n((l1,0)) - n(z) - 1} . R_l1 ;
>     N_z' < (C5*)^{n((l1,0)) - n(z') - 1} . R_l1 <= (C5*)^{-1} . N_z,
>                                                 for all z' > z,      (12.18)
>
> where `n(z)` is the number of thin layers below or equal to `z`; see Figure
> 50.  Let `z+` be the lowest thin layer above `z`, then define `Y` to be the
> union of all components of `M~_[(l1,0):z+]` that contains some `X_j`
> (`1 <= j <= N`), and write it as `Y = YU u YD`, where `YU = Y n M~_z+` and
> `YD = Y n M~_[(l1,0):z]`.  It is easy to verify that the assumptions of
> Proposition 12.10 are satisfied, and that
>
>     #comp(Y) <= N_{z+},          #cyc.comp(YD) >= N_z                (12.19)
>
> (note that each `X_j` already contains a cycle, and so does any component
> that contains some `X_j`; therefore each of the `N_z` components of
> `M~_[(l1,0):z]` containing some `X_j` will contribute to `#cyc.comp(YD)`).
>    Then, as above, we
>    (i) Cut `Y` as free, then cut `M~_>z+` as free from `M\Y` and subsequently
>        cut it using UP;
>   (ii) Then cut `M~_<(l1,0) u (M~_[(l1,0):z+] \ Y)` into elementary molecules
>        using DOWN."

## The conclusion, printed page 142, verbatim

> "It is easy to see that this can always be done (as there is no bond between
> `Y` and `M~_[(l1,0):z+] \ Y`), and the contribution of these steps to `#{4}`
> is at most
>
>     2|H| + 8(Gamma + 1) sum_{l' > l1} R_l' < C2* (C6*)^{-1} . R_l1;  (12.20)
>
> this follows from the upper bounds on the number of components of `M~_>z+`
> and `M`, which is proved by repeating the above (PL) arguments (as in the
> proof of (12.17)) which uses Proposition 12.9 (3), (6) and (7).  Finally we
> cut `Y` into elementary molecules using UP, and by Proposition 12.10, for the
> contribution of the cuttings involving `Y`, we have
>
>     #{33A} >= N_z / 4,          #{4} <= N_{z+}.                      (12.21)
>
> By putting together (12.15), (12.18), (12.20) and (12.21), and recall that
> all `{33A}` molecules are treated as good (Reduction 1), we get
>
>     (v/2) . (#good) - d . (#{4}) >= (v/8) . N_z
>            - d . (N_{z+} + C2* (C6*)^{-1} . R_l1)
>            >= (v/16) . N_z >= (C10*)^{-2} . rho,                     (12.22)
>
> which proves (12.14).  The proof is now complete."

## Proposition 12.10, printed page 139, verbatim

> "**Proposition 12.10.**  Suppose `M` is a full molecule divided into two
> subsets `MU` and `MD`, such that (i) `MU` is a forest, and (ii) no atom in
> `MD` is parent of atom in `MU`.  Define `#comp(M)` to be the number of
> components of `M`, and define `#cyc.comp(MD)` to be the number of components
> of `MD` that contains a cycle within this component.  Then, see Figure 48,
> after applying the algorithm UP, we have that `#{33B} = #{44} = 0`, and
>
>     #{4} <= #comp(M),     and     #{33A} >= #cyc.comp(MD) / 4."     (12.13)

## Proposition 10.4(4), (5), (7), (9) and Remark 10.5, printed pages 96-97

> "(4) For any cluster `Q` in each layer `M_l'`, we have that
>     `rho(Q) <= Gamma` (Definition 3.13).  Recall that a cluster `Q` or
>     component is cyclic (or recollisional) if `rho(Q) > 0`, i.e. if it
>     contains a cycle.
>  (5) Each particle line `p` must belong to some `p(M_l')` for some `l'`.  If
>     `p` intersects `M_l'` (Definition 3.19), then `p in p(M_l')`.  If `p`
>     contains an atom in both `M_l1` and `M_l2`, then `p in p(M_l')` for all
>     `l' in [l1 : l2]`.
>  (7) For `1 <= l' <= l`, each component of `M_l'` must intersect a particle
>     line in `r(M_l')`.  Each particle line in `p(M_l')` is either connected
>     to a particle line in `r(M_l')` via `M_l'`, or belongs to `r(M_l')`.
>  (9) For each `1 <= l' <= l`, and any particle line `p in r(M_l')`, this `p`
>     is either connected to another particle line `p' in r(M_l')` via
>     `M_[1:l']`, or connected to a cycle within `M_[1:l']`, or forms an
>     initial link within `M_[1:l']`."

> "**Remark 10.5.**  Let `A` be a layer interval `M_[l1:l2]` (Definition 10.3),
> or any union of connected components of a layer interval, or the same for
> thin layers ...  This implies that (i) any particle line `p` can intersect
> at most one component of `A`, and (ii) if two particle lines `p1`, `p2` are
> both connected to a particle line `p` via `A` ..."

## What this file contains

Every printed step of the combinatorial core is a proved theorem here.

* `p1211_exists_layerOne` is (12.15), with the third inequality derived from
  the first in `p1211_layerOne_chain`, exactly the idiom that
  `LayerSelection` uses for (12.23), (12.24) and (12.25).
* `p1211_cyclicClusterCount_ge` is "the number of cyclic clusters in `M_l1` is
  at least `Gamma^{-1} . R_l1`", from Proposition 10.4(4) and the cluster
  decomposition of `rho(M_l1)`, both named hypotheses.
* `p1211ComponentNumber` is (12.16)'s `N_z`, and `p1211_case_dichotomy` is the
  printed split into `N < (C5*)^{-1} R_l1` and `N >= (C5*)^{-1} R_l1`.
* `p1211_thinTop_printed_sum` is (12.17)'s printed sum, obtained from the
  post-refining (PL) ascent of `PLExceptions`, `p1211_printed_sum_eq` turns
  that sum into the printed `|H| + (2 Gamma + 4) sum_{l' > l1} R_l'`, and
  `p1211_thinTop_lt` is the printed consequence `< C2* (C6*)^{-1} R_l1`.
* `wirP1211_1217_ofAscent` is (12.17) again, with the ascent itself PROVED
  rather than assumed.  It reaches the same two conclusions as `p1211_1217`
  from the recursion of
  `Boltzmann/Molecule/Cutting/PLAscentRecursion.lean`, and so carries none
  of the five named hypotheses `hmem`, `hinj`, `htop`, `hexc`, `hbad` that
  the `PLExceptions` route needs.  `wirP1211ThinTopLeOfAscent` is its first
  half, `wirComponentNumberIoc_le` and `wirNatCardMissingIoc_le` are the
  component count and the exception count behind it, and `wirSumShiftIoc_le`
  is the reindexing that keeps the printed range `l' > l1`.
* `p1211_exists_thinZeta` is (12.18), again by the largest-element idiom, with
  `p1211_thinDepth_chain` deriving its companion bound from its first.
* `p1211_comp_le`, `p1211_cyc_ge`, `p1211_yUp_isForest` and
  `p1211_yDown_not_parent_yUp` are (12.19) together with the verification of
  the two hypotheses of Proposition 12.10 for `Y`.
* `p1211_isForestIn_of_subset` and `p1211_isCyclic_of_superset` are the two
  uses this file makes of Remark 3.14: a subset of a forest is a forest, and
  a superset of a cyclic set is cyclic.  Both come from the circuit-rank
  monotonicity `def128_recollisionNumber_subset_le` of
  `Boltzmann/Molecule/Cutting/Definition128.lean`, together with the
  nonnegativity `recollisionNumber_nonneg`; neither is assumed.
* `p1211_1220`, `p1211_1221` and `p1211_1222` are the final arithmetic.

## What is NOT proved here

* Proposition 12.10 itself is a named hypothesis (`hprop1210` of
  `p1211_1221`); it is a separate published proposition.  Three obstructions
  keep `Boltzmann/Molecule/Cutting/Proposition1210.lean` from discharging it.
  First, the two clauses that `hprop1210` asserts are exactly the two clauses
  that `p1210_conclusion` itself assumes: `#{4} <= #comp(M)` through its
  hypothesis `hfours` and `#cyc.comp(MD) <= 4 . #{33A}` through its
  hypothesis `hprintedCount`, whose gap list says of the latter that it "is
  NOT proved, and nothing here presents it as proved".  Importing that file
  would move the assumption, not remove it.  Secondly, the hypothesis record
  `p1210Hypotheses` contains an `UpDownSplit`, whose fields `full` and
  `cover : MU u MD = M.atomFinset` make `MU u MD` the whole atom set of a
  full molecule, whereas Proposition 12.11 applies Proposition 12.10 to `Y`,
  a proper subset of an already cut molecule; restricting a `RawIncidence` to
  `Y` is not available here, and for the same reason
  `proposition1210Conclusion.four_le_componentNumber` bounds `#{4}` by
  `#comp` of `M.atomFinset` and not by `#comp(Y)`, which is what `hprop1210`
  states.  Thirdly, `#{4}` and `#{33A}` are free reals in `p1211_1221`, while
  in `p1210_conclusion` they are the cardinalities `p1210FourAtoms` and
  `p1210ShapedPieces` of one indexed execution of UP, which this file never
  runs.
* `p1211CyclicComponentNumber` counts the cyclic components of a set as the
  `Nat.card` of a subtype, while `RefinedLayers.cyclicComponentNumber`, the
  count used by `proposition1210Conclusion`, is a `Finset.filter` card; the
  two agree but no bridge between them is proved here.
* Proposition 12.2(4), Proposition 12.5's "each cyclic cluster provides one
  good molecule", and Proposition 10.4(4) enter only as named hypotheses, as
  allowed.
* The post-refining (PL) ascent of (12.17) is no longer assumed.  On the
  `wirP1211_1217_ofAscent` route the five hypotheses `hmem`, `hinj`, `htop`,
  `hexc` and `hbad` are all gone: the recursion of
  `Boltzmann/Molecule/Cutting/PLAscentRecursion.lean` builds the particle
  line each component has reached at each level, so `hmem` and `hinj` become
  Proposition 12.9(6) with Remark 10.5(i) applied to the component-to-line
  map, `hbad` becomes `ascNatCardNeverEnters_le`, `hexc` becomes the two
  printed counts `2 R_l'` of Proposition 12.9(7) and `(Gamma + 1) R_l'` of
  Proposition 12.9(3), and `htop` disappears because `|H|` is read off as
  `(C.rline C.hi).card`, the lines of the top level itself.  What remains
  assumed there are the fields of `ascContext`: Proposition 12.9(3), (6),
  (7), Proposition 10.4(5), (7) and Remark 10.5(i), none of which this file
  ever claimed to prove.  The older `p1211_1217` is kept unchanged.
* `wirP1211_1217_ofAscent` needs one printed sentence as the hypothesis
  `hunrefined`: "note that the layer `l1` or `(l1, 0)` is unrefined", read
  as `C.posThin C.lo = ∅`.  Without it the recursion's exception sum runs
  over `Finset.Icc l1 l` and so includes `R_l1`, which (12.15) does not
  control; with it the sum runs over the printed `Finset.Ioc l1 l`.
* The purely numerical comparisons between the printed constants (the paper's
  `>>` and `>~`) are named hypotheses in each statement that needs one:
  `hconstTwo`, `hconstFour`, `hconstA`, `hconstB` and `hconstBottom`.  The
  paper never records the constant hierarchy it uses.
* The cutting algorithms UP and DOWN are not run; `#good`, `#{4}` and
  `#{33A}` enter `p1211_1222` as real numbers constrained by the printed
  bounds (12.20) and (12.21).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## The printed constants of Proposition 12.11 -/

/-- The named constants occurring in the proof of Proposition 12.11:
`C2*`, `C5*`, `C6*`, `C10*` and `C12*` of (12.15)-(12.22), the cluster bound
`Gamma` of Proposition 10.4(4), the power gain `v` and the dimensional
constant `d` of (12.14). -/
structure P1211Constants where
  /-- The constant `C2*` of (12.17) and (12.20). -/
  cTwo : ℝ
  /-- The constant `C5*` of (12.16)'s dichotomy and of (12.18). -/
  cFive : ℝ
  /-- The constant `C6*` of (12.15). -/
  cSix : ℝ
  /-- The constant `C10*` of (12.15) and (12.22). -/
  cTen : ℝ
  /-- The constant `C12*` of Reduction 1's bound on `|H|`. -/
  cTwelve : ℝ
  /-- Proposition 10.4(4)'s cluster bound `Gamma`. -/
  gamma : ℕ
  /-- The power gain `v` of (12.14). -/
  upsilon : ℝ
  /-- The dimensional constant `d` of (12.14). -/
  dConst : ℝ
  /-- `C2*` is a large constant. -/
  one_le_cTwo : 1 ≤ cTwo
  /-- `C5*` is a large constant. -/
  one_le_cFive : 1 ≤ cFive
  /-- `C6*` is a large constant. -/
  one_le_cSix : 1 ≤ cSix
  /-- `C10*` is a large constant. -/
  one_le_cTen : 1 ≤ cTen
  /-- `C12*` is a large constant. -/
  one_le_cTwelve : 1 ≤ cTwelve
  /-- `Gamma` is at least one. -/
  one_le_gamma : 1 ≤ gamma
  /-- The power gain is nonnegative. -/
  upsilon_nonneg : 0 ≤ upsilon
  /-- The dimensional constant is nonnegative. -/
  dConst_nonneg : 0 ≤ dConst

/-- `(C5*)^{-1}` is nonnegative. -/
theorem p1211_cFive_inv_nonneg (K : P1211Constants) : (0 : ℝ) ≤ K.cFive⁻¹ :=
  LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cFive

/-- `(C5*)^{-1}` is strictly positive. -/
theorem p1211_cFive_inv_pos (K : P1211Constants) : (0 : ℝ) < K.cFive⁻¹ :=
  inv_pos.mpr (lt_of_lt_of_le zero_lt_one K.one_le_cFive)

/-- `(C6*)^{-1}` is strictly positive. -/
theorem p1211_cSix_inv_pos (K : P1211Constants) : (0 : ℝ) < K.cSix⁻¹ :=
  inv_pos.mpr (lt_of_lt_of_le zero_lt_one K.one_le_cSix)

/-- `(C6*)^{-1}` is nonnegative. -/
theorem p1211_cSix_inv_nonneg (K : P1211Constants) : (0 : ℝ) ≤ K.cSix⁻¹ :=
  le_of_lt (p1211_cSix_inv_pos K)

/-- `(C10*)^{-1}` is nonnegative. -/
theorem p1211_cTen_inv_nonneg (K : P1211Constants) : (0 : ℝ) ≤ K.cTen⁻¹ :=
  LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cTen

/-- `Gamma` is a strictly positive real number. -/
theorem p1211_gamma_pos (K : P1211Constants) : (0 : ℝ) < (K.gamma : ℝ) := by
  have hone : 0 < K.gamma := K.one_le_gamma
  exact_mod_cast hone

/-! ## (12.15): the choice of the layer `l1` -/

/-- **(12.15), third inequality from the first.**

`(C6*)^{-l'} . (C10*)^{-1} rho < (C6*)^{-1} . R_l1` for every layer
`l' > l1`, given only the printed first inequality at `l1`.  This is the same
derivation as `definition1212_crossing_chain` for (12.23). -/
theorem p1211_layerOne_chain {bounds : LayerBounds} (K : P1211Constants)
    (R : AtomLayer bounds → ℕ) (rho : ℝ) (hrho : 0 ≤ rho)
    {layerOne : AtomLayer bounds}
    (hge : K.cSix⁻¹ ^ layerOne.1 * (K.cTen⁻¹ * rho) < (R layerOne : ℝ))
    (layer : AtomLayer bounds) (hlayer : layerOne.1 < layer.1) :
    K.cSix⁻¹ ^ layer.1 * (K.cTen⁻¹ * rho) < K.cSix⁻¹ * (R layerOne : ℝ) := by
  have hprod : (0 : ℝ) ≤ K.cTen⁻¹ * rho :=
    mul_nonneg (p1211_cTen_inv_nonneg K) hrho
  have hstep : K.cSix⁻¹ ^ layer.1 ≤ K.cSix⁻¹ ^ (layerOne.1 + 1) :=
    layerSelection_inv_pow_le K.one_le_cSix (by omega)
  calc K.cSix⁻¹ ^ layer.1 * (K.cTen⁻¹ * rho)
      ≤ K.cSix⁻¹ ^ (layerOne.1 + 1) * (K.cTen⁻¹ * rho) :=
        mul_le_mul_of_nonneg_right hstep hprod
    _ = K.cSix⁻¹ * (K.cSix⁻¹ ^ layerOne.1 * (K.cTen⁻¹ * rho)) := by
        rw [pow_succ', mul_assoc]
    _ < K.cSix⁻¹ * (R layerOne : ℝ) :=
        mul_lt_mul_of_pos_left hge (p1211_cSix_inv_pos K)

/-- **(12.15).**  "To start, we hoose a maximal `l1 in [1 : l]` (which always
exists because `R >= (C10*)^{-1} rho`), such that
`R_l1 > (C6*)^{-l1} . (C10*)^{-1} rho`;
`R_l' <= (C6*)^{-l'} . (C10*)^{-1} rho < (C6*)^{-1} . R_l1` for all
`l1 < l' <= l`."

`l1` is the largest element of the explicit candidate set of layers meeting
the first printed inequality, exactly as in
`definition1212_exists_layerBelow`.  The printed parenthetical "which always
exists because `R >= (C10*)^{-1} rho`" is the named hypothesis `hnonempty`:
the paper reads it off from `R = sum_l' R_l'` and a constant comparison it
does not record. -/
theorem p1211_exists_layerOne {bounds : LayerBounds} (K : P1211Constants)
    (R : AtomLayer bounds → ℕ) (rho : ℝ) (hrho : 0 ≤ rho)
    (hnonempty : ∃ layer : AtomLayer bounds,
      K.cSix⁻¹ ^ layer.1 * (K.cTen⁻¹ * rho) < (R layer : ℝ)) :
    ∃ layerOne : AtomLayer bounds,
      K.cSix⁻¹ ^ layerOne.1 * (K.cTen⁻¹ * rho) < (R layerOne : ℝ) ∧
        ∀ layer : AtomLayer bounds, layerOne.1 < layer.1 →
          (R layer : ℝ) ≤ K.cSix⁻¹ ^ layer.1 * (K.cTen⁻¹ * rho) ∧
            K.cSix⁻¹ ^ layer.1 * (K.cTen⁻¹ * rho) <
              K.cSix⁻¹ * (R layerOne : ℝ) := by
  classical
  obtain ⟨witness, hwitness⟩ := hnonempty
  set cand : Finset (AtomLayer bounds) :=
    Finset.univ.filter (fun layer : AtomLayer bounds =>
      K.cSix⁻¹ ^ layer.1 * (K.cTen⁻¹ * rho) < (R layer : ℝ)) with hcand
  have hne : cand.Nonempty :=
    ⟨witness, by rw [hcand, Finset.mem_filter]
                 exact ⟨Finset.mem_univ _, hwitness⟩⟩
  obtain ⟨best, hbest, hmax⟩ :=
    Finset.exists_max_image cand (fun layer : AtomLayer bounds => layer.1) hne
  rw [hcand, Finset.mem_filter] at hbest
  refine ⟨best, hbest.2, ?_⟩
  intro layer hlayer
  refine ⟨?_, p1211_layerOne_chain K R rho hrho hbest.2 layer hlayer⟩
  by_contra hcontra
  rw [not_le] at hcontra
  have hmem : layer ∈ cand := by
    rw [hcand, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hcontra⟩
  have hle := hmax layer hmem
  omega

/-! ## The number of cyclic clusters in `M_l1` -/

/-- **"The number of cyclic clusters in `M_l1` is at least
`Gamma^{-1} . R_l1`."**

The printed reason is quoted in the module docstring: "since each cyclic
cluster `W subset M_l1` satisfies `rho(W) <= Gamma` and thus contribute at
most `Gamma` to `rho(M_l1)`, and joining the clusters by O-atoms does not
create new independent cycles (and thus does not increase `rho(M_l1)`)".

`clusters` is the family of all clusters of `M_l1` and `rhoOf` is their
circuit rank, so that a cluster is cyclic exactly when `0 < rhoOf W`
(Proposition 10.4(4): "a cluster `Q` or component is cyclic (or recollisional)
if `rho(Q) > 0`").  The conclusion counts the cyclic ones.

`hcluster` is Proposition 10.4(4), `rho(W) <= Gamma` for every cluster, and
`hdecomp` is the cluster decomposition together with the printed remark about
O-atoms: the circuit rank of the layer is at most the sum of the circuit ranks
of its clusters.  The acyclic clusters contribute nothing to that sum, which
is the step `Finset.sum_filter_of_ne` performs here. -/
theorem p1211_cyclicClusterCount_ge {iota : Type*} (K : P1211Constants)
    (clusters : Finset iota) (rhoOf : iota → ℕ) (Rl1 : ℕ)
    (hcluster : ∀ W ∈ clusters, rhoOf W ≤ K.gamma)
    (hdecomp : Rl1 ≤ ∑ W ∈ clusters, rhoOf W) :
    Rl1 ≤ K.gamma * (clusters.filter fun W => 0 < rhoOf W).card ∧
      (K.gamma : ℝ)⁻¹ * (Rl1 : ℝ) ≤
        ((clusters.filter fun W => 0 < rhoOf W).card : ℝ) := by
  have hsumEq : ∑ W ∈ clusters.filter (fun W => 0 < rhoOf W), rhoOf W =
      ∑ W ∈ clusters, rhoOf W :=
    Finset.sum_filter_of_ne fun W _ hW => Nat.pos_of_ne_zero hW
  have hsum : ∑ W ∈ clusters.filter (fun W => 0 < rhoOf W), rhoOf W ≤
      ∑ _W ∈ clusters.filter (fun W => 0 < rhoOf W), K.gamma :=
    Finset.sum_le_sum fun W hW => hcluster W (Finset.mem_filter.mp hW).1
  have hconst : ∑ _W ∈ clusters.filter (fun W => 0 < rhoOf W), K.gamma =
      (clusters.filter fun W => 0 < rhoOf W).card * K.gamma := by
    rw [Finset.sum_const, smul_eq_mul]
  have hstep :
      Rl1 ≤ (clusters.filter fun W => 0 < rhoOf W).card * K.gamma :=
    calc Rl1 ≤ ∑ W ∈ clusters, rhoOf W := hdecomp
      _ = ∑ W ∈ clusters.filter (fun W => 0 < rhoOf W), rhoOf W := hsumEq.symm
      _ ≤ ∑ _W ∈ clusters.filter (fun W => 0 < rhoOf W), K.gamma := hsum
      _ = (clusters.filter fun W => 0 < rhoOf W).card * K.gamma := hconst
  have hnat :
      Rl1 ≤ K.gamma * (clusters.filter fun W => 0 < rhoOf W).card := by
    rw [Nat.mul_comm]
    exact hstep
  refine ⟨hnat, ?_⟩
  have hcast : (Rl1 : ℝ) ≤
      (K.gamma : ℝ) * ((clusters.filter fun W => 0 < rhoOf W).card : ℝ) := by
    exact_mod_cast hnat
  have hgpos : (0 : ℝ) < (K.gamma : ℝ) := p1211_gamma_pos K
  calc (K.gamma : ℝ)⁻¹ * (Rl1 : ℝ)
      ≤ (K.gamma : ℝ)⁻¹ *
          ((K.gamma : ℝ) *
            ((clusters.filter fun W => 0 < rhoOf W).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hcast (le_of_lt (inv_pos.mpr hgpos))
    _ = ((clusters.filter fun W => 0 < rhoOf W).card : ℝ) :=
        inv_mul_cancel_left₀ (ne_of_gt hgpos) _

/-! ## (12.16): the count `N_z`, and the printed dichotomy -/

/-- **(12.16).**  `N_z := number of components of `M~_[(l1,0):z]` that
contains some `X_j` (`1 <= j <= N)`.

`A` is the refined range `M~_[(l1,0):z]` and `X` is the family of the
components `X_j` of `M_l1` that carry a cyclic cluster.  A component of `A`
is counted exactly when it contains one of the `X_j`. -/
noncomputable def p1211ComponentNumber (M : RawIncidence) (A : Finset M.Atom)
    {J : Type*} (X : J → Finset M.Atom) : ℕ :=
  Nat.card {c : M.BondComponent A // ∃ j : J, X j ⊆ M.componentOfClass A c}

/-- The printed first case, `N < (C5*)^{-1} . R_l1`. -/
def p1211SmallCase (K : P1211Constants) (N : ℕ) (Rl1 : ℝ) : Prop :=
  (N : ℝ) < K.cFive⁻¹ * Rl1

/-- The printed second case, `N >= (C5*)^{-1} . R_l1`. -/
def p1211LargeCase (K : P1211Constants) (N : ℕ) (Rl1 : ℝ) : Prop :=
  K.cFive⁻¹ * Rl1 ≤ (N : ℝ)

/-- **The printed dichotomy of Proposition 12.11.**  "If
`N < (C5*)^{-1} . R_l1` ... then we (i) ... (ii) ...  Now assume
`N >= (C5*)^{-1} R_l1`."  The two printed cases are exhaustive. -/
theorem p1211_case_dichotomy (K : P1211Constants) (N : ℕ) (Rl1 : ℝ) :
    p1211SmallCase K N Rl1 ∨ p1211LargeCase K N Rl1 := by
  unfold p1211SmallCase p1211LargeCase
  exact lt_or_ge _ _

/-! ## The first printed case: `N < (C5*)^{-1} . R_l1` -/

/-- Halving a printed coefficient: `u/4 + u/4 = u/2`. -/
theorem p1211_half_four (u : ℝ) : u / 4 + u / 4 = u / 2 := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add]
  norm_num

/-- Regrouping three printed summands. -/
theorem p1211_regroup (a b c : ℝ) : a + (b + c) = a + c + b := by
  rw [add_comm b c, ← add_assoc]

/-- Expanding the printed first-case bound on `#{4}`:
`d . ((C5*)^{-1} R_l1 + 2 (C12*)^{-1} rho)` in the two shapes the printed
comparison of constants needs. -/
theorem p1211_smallCase_expand (d c5 r c12 rho : ℝ) :
    d * (c5 * r + 2 * (c12 * rho)) = d * c5 * r + 2 * (d * c12) * rho := by
  calc d * (c5 * r + 2 * (c12 * rho))
      = d * (c5 * r) + d * (2 * (c12 * rho)) := mul_add _ _ _
    _ = d * c5 * r + d * (2 * (c12 * rho)) := by rw [← mul_assoc d c5 r]
    _ = d * c5 * r + 2 * (d * (c12 * rho)) := by
        rw [mul_left_comm d 2 (c12 * rho)]
    _ = d * c5 * r + 2 * (d * c12 * rho) := by rw [← mul_assoc d c12 rho]
    _ = d * c5 * r + 2 * (d * c12) * rho := by
        rw [mul_assoc 2 (d * c12) rho]

/-- Moving `rho` inside the printed product `(C6*)^{-l1} . (C10*)^{-1}`, so
that (12.15)'s first inequality can be applied to it. -/
theorem p1211_smallCase_shift (u g q c rho : ℝ) :
    u * (g * (q * c)) * rho = u * (g * (q * (c * rho))) := by
  calc u * (g * (q * c)) * rho
      = u * (g * (q * c) * rho) := mul_assoc _ _ _
    _ = u * (g * (q * c * rho)) := by rw [mul_assoc g (q * c) rho]
    _ = u * (g * (q * (c * rho))) := by rw [mul_assoc q c rho]

/-- **"The same proof of Proposition 12.5 implies that each cyclic cluster
provides one good molecule, so for the contribution of the cuttings involving
`X` we have `#good >= Gamma^{-1} . R_l1`."**

`hprop125` is that printed sentence, as a named hypothesis: the cuttings
involving `X` produce at least one good molecule per cyclic cluster of
`M_l1`, so `#good` is at least the number of cyclic clusters.  Combining it
with `p1211_cyclicClusterCount_ge` gives the printed lower bound on `#good`.
Proposition 12.5 itself is not proved here, and UP and DOWN are not run, so
`good` is a free real number bounded below by the cyclic cluster count. -/
theorem p1211_smallCase_good_ge {iota : Type*} (K : P1211Constants)
    (clusters : Finset iota) (rhoOf : iota → ℕ) (Rl1 : ℕ) (good : ℝ)
    (hcluster : ∀ W ∈ clusters, rhoOf W ≤ K.gamma)
    (hdecomp : Rl1 ≤ ∑ W ∈ clusters, rhoOf W)
    (hprop125 : ((clusters.filter fun W => 0 < rhoOf W).card : ℝ) ≤ good) :
    (K.gamma : ℝ)⁻¹ * (Rl1 : ℝ) ≤ good :=
  le_trans
    (p1211_cyclicClusterCount_ge K clusters rhoOf Rl1 hcluster hdecomp).2
    hprop125

/-- **The printed parenthetical of the first case**, page 140:

> "(which includes when `l1 = l`, because in this case `N <= |H|` by repeating
> the (PL) argument in the proof of Proposition 12.3, and note also that
> `C12* >> C10*`)"

`hN` is the printed `N <= |H|`, a named hypothesis because the (PL) argument
in the proof of Proposition 12.3 is not available here; `hH` is Reduction 1's
`|H| <= (C12*)^{-1} rho`; `hRl1Gt` is (12.15)'s first inequality; and
`hconstTwelve` is the printed `C12* >> C10*`, made explicit as the comparison
`(C12*)^{-1} <= (C5*)^{-1} (C6*)^{-l1} (C10*)^{-1}` that the argument
actually uses. -/
theorem p1211_smallCase_of_layerTop (K : P1211Constants) (N Hcard l1 : ℕ)
    (rho Rl1 : ℝ) (hrho : 0 ≤ rho)
    (hN : (N : ℝ) ≤ (Hcard : ℝ))
    (hH : (Hcard : ℝ) ≤ K.cTwelve⁻¹ * rho)
    (hRl1Gt : K.cSix⁻¹ ^ l1 * (K.cTen⁻¹ * rho) < Rl1)
    (hconstTwelve : K.cTwelve⁻¹ ≤ K.cFive⁻¹ * (K.cSix⁻¹ ^ l1 * K.cTen⁻¹)) :
    p1211SmallCase K N Rl1 := by
  unfold p1211SmallCase
  calc (N : ℝ) ≤ (Hcard : ℝ) := hN
    _ ≤ K.cTwelve⁻¹ * rho := hH
    _ ≤ K.cFive⁻¹ * (K.cSix⁻¹ ^ l1 * K.cTen⁻¹) * rho :=
        mul_le_mul_of_nonneg_right hconstTwelve hrho
    _ = K.cFive⁻¹ * (K.cSix⁻¹ ^ l1 * (K.cTen⁻¹ * rho)) := by
        rw [mul_assoc, mul_assoc]
    _ < K.cFive⁻¹ * Rl1 :=
        mul_lt_mul_of_pos_left hRl1Gt (p1211_cFive_inv_pos K)

/-- **The first printed case of Proposition 12.11**, page 141:

> "for the contribution of the cuttings involving `X` we have
> `#good >= Gamma^{-1} . R_l1` and `#{4} <= N`, which easily implies (12.14),
> in view of `N < (C5*)^{-1} . R_l1`, and (12.15) and that
> `|H| <= (C12*)^{-1} . rho`."

`hgood` is the printed `#good >= Gamma^{-1} R_l1`, which
`p1211_smallCase_good_ge` supplies from Proposition 12.5; `hfour` is the
printed `#{4} <= N` together with the printed "the contribution of these
steps to `#{4}` is at most `2|H|` by repeating the (PL) argument as above".
Both are named hypotheses because UP and DOWN are not run here.  `hsmall` is
the case assumption, `hH` is Reduction 1's bound on `|H|`, `hRl1Ge` is
(12.15)'s first inequality, and `hconstSmallA`, `hconstSmallB` are the two
purely numerical comparisons the paper leaves to its constant hierarchy.

As in (12.22), the bound delivered is `(C10*)^{-2} . rho` and not the printed
`(C11*)^{-1} . rho`; see the module header. -/
theorem p1211_smallCase_1214 (K : P1211Constants) (N Hcard l1 : ℕ)
    (good four Rl1 rho : ℝ) (hRl1 : 0 ≤ Rl1) (hrho : 0 ≤ rho)
    (hgood : (K.gamma : ℝ)⁻¹ * Rl1 ≤ good)
    (hfour : four ≤ (N : ℝ) + 2 * (Hcard : ℝ))
    (hsmall : p1211SmallCase K N Rl1)
    (hH : (Hcard : ℝ) ≤ K.cTwelve⁻¹ * rho)
    (hRl1Ge : K.cSix⁻¹ ^ l1 * (K.cTen⁻¹ * rho) ≤ Rl1)
    (hconstSmallA : K.dConst * K.cFive⁻¹ ≤ K.upsilon / 4 * (K.gamma : ℝ)⁻¹)
    (hconstSmallB : K.cTen⁻¹ * K.cTen⁻¹ + 2 * (K.dConst * K.cTwelve⁻¹) ≤
      K.upsilon / 4 * ((K.gamma : ℝ)⁻¹ * (K.cSix⁻¹ ^ l1 * K.cTen⁻¹))) :
    K.cTen⁻¹ * K.cTen⁻¹ * rho ≤ K.upsilon / 2 * good - K.dConst * four := by
  have hsmall' : (N : ℝ) < K.cFive⁻¹ * Rl1 := hsmall
  have hgammaInv : (0 : ℝ) ≤ (K.gamma : ℝ)⁻¹ :=
    le_of_lt (inv_pos.mpr (p1211_gamma_pos K))
  have hu4 : (0 : ℝ) ≤ K.upsilon / 4 :=
    div_nonneg K.upsilon_nonneg (by norm_num)
  have hu2 : (0 : ℝ) ≤ K.upsilon / 2 :=
    div_nonneg K.upsilon_nonneg (by norm_num)
  have hstep : (N : ℝ) + 2 * (Hcard : ℝ) ≤
      K.cFive⁻¹ * Rl1 + 2 * (K.cTwelve⁻¹ * rho) :=
    add_le_add (le_of_lt hsmall')
      (mul_le_mul_of_nonneg_left hH (by norm_num))
  have hfourBound : K.dConst * four ≤
      K.upsilon / 4 * ((K.gamma : ℝ)⁻¹ * Rl1) +
        2 * (K.dConst * K.cTwelve⁻¹) * rho :=
    calc K.dConst * four
        ≤ K.dConst * ((N : ℝ) + 2 * (Hcard : ℝ)) :=
          mul_le_mul_of_nonneg_left hfour K.dConst_nonneg
      _ ≤ K.dConst * (K.cFive⁻¹ * Rl1 + 2 * (K.cTwelve⁻¹ * rho)) :=
          mul_le_mul_of_nonneg_left hstep K.dConst_nonneg
      _ = K.dConst * K.cFive⁻¹ * Rl1 +
            2 * (K.dConst * K.cTwelve⁻¹) * rho :=
          p1211_smallCase_expand K.dConst K.cFive⁻¹ Rl1 K.cTwelve⁻¹ rho
      _ ≤ K.upsilon / 4 * (K.gamma : ℝ)⁻¹ * Rl1 +
            2 * (K.dConst * K.cTwelve⁻¹) * rho :=
          add_le_add (mul_le_mul_of_nonneg_right hconstSmallA hRl1)
            (le_refl _)
      _ = K.upsilon / 4 * ((K.gamma : ℝ)⁻¹ * Rl1) +
            2 * (K.dConst * K.cTwelve⁻¹) * rho := by
          rw [mul_assoc (K.upsilon / 4) (K.gamma : ℝ)⁻¹ Rl1]
  refine le_sub_iff_add_le.mpr ?_
  calc K.cTen⁻¹ * K.cTen⁻¹ * rho + K.dConst * four
      ≤ K.cTen⁻¹ * K.cTen⁻¹ * rho +
          (K.upsilon / 4 * ((K.gamma : ℝ)⁻¹ * Rl1) +
            2 * (K.dConst * K.cTwelve⁻¹) * rho) :=
        add_le_add (le_refl _) hfourBound
    _ = K.cTen⁻¹ * K.cTen⁻¹ * rho +
          2 * (K.dConst * K.cTwelve⁻¹) * rho +
          K.upsilon / 4 * ((K.gamma : ℝ)⁻¹ * Rl1) :=
        p1211_regroup _ _ _
    _ = (K.cTen⁻¹ * K.cTen⁻¹ + 2 * (K.dConst * K.cTwelve⁻¹)) * rho +
          K.upsilon / 4 * ((K.gamma : ℝ)⁻¹ * Rl1) := by
        rw [add_mul (K.cTen⁻¹ * K.cTen⁻¹)
          (2 * (K.dConst * K.cTwelve⁻¹)) rho]
    _ ≤ K.upsilon / 4 * ((K.gamma : ℝ)⁻¹ * (K.cSix⁻¹ ^ l1 * K.cTen⁻¹)) *
            rho +
          K.upsilon / 4 * ((K.gamma : ℝ)⁻¹ * Rl1) :=
        add_le_add (mul_le_mul_of_nonneg_right hconstSmallB hrho)
          (le_refl _)
    _ = K.upsilon / 4 *
            ((K.gamma : ℝ)⁻¹ * (K.cSix⁻¹ ^ l1 * (K.cTen⁻¹ * rho))) +
          K.upsilon / 4 * ((K.gamma : ℝ)⁻¹ * Rl1) := by
        rw [p1211_smallCase_shift (K.upsilon / 4) (K.gamma : ℝ)⁻¹
          (K.cSix⁻¹ ^ l1) K.cTen⁻¹ rho]
    _ ≤ K.upsilon / 4 * ((K.gamma : ℝ)⁻¹ * Rl1) +
          K.upsilon / 4 * ((K.gamma : ℝ)⁻¹ * Rl1) :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hRl1Ge hgammaInv) hu4) (le_refl _)
    _ = K.upsilon / 2 * ((K.gamma : ℝ)⁻¹ * Rl1) := by
        rw [← add_mul, p1211_half_four]
    _ ≤ K.upsilon / 2 * good := mul_le_mul_of_nonneg_left hgood hu2

/-! ## (12.17): the post-refining (PL) bound on `N_z` for the highest thin
layer -/

/-- Every counted component of (12.16) is a component, so `N_z` never exceeds
Definition 3.13's `#comp`. -/
theorem p1211_componentNumber_le_comp (M : RawIncidence) (A : Finset M.Atom)
    {J : Type*} (X : J → Finset M.Atom) :
    p1211ComponentNumber M A X ≤ M.bondComponentNumber A := by
  classical
  have hcard : M.bondComponentNumber A = Nat.card (M.BondComponent A) := by
    rw [bondComponentNumber, Nat.card_eq_fintype_card]
  rw [hcard, p1211ComponentNumber]
  exact Nat.card_le_card_of_injective (fun c => c.1) Subtype.val_injective

/-- Reindexing `sum_{l' >= l1} g(l' + 1)` as `sum_{l' > l1} g(l')`, the step
that turns the printed sum of (12.17) into its printed value. -/
theorem p1211_sum_shift (g : ℕ → ℕ) (a b : ℕ) :
    ∑ j ∈ Finset.Ico a b, g (j + 1) = ∑ l' ∈ Finset.Ioc a b, g l' := by
  have hset : Finset.Ioc a b = (Finset.Ico a b).image (· + 1) := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨hlo, hhi⟩
      exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨y, ⟨hlo, hhi⟩, rfl⟩
      exact ⟨by omega, by omega⟩
  rw [hset, Finset.sum_image (by intro x _ y _ hxy; simpa using hxy)]

/-- **The printed sum of (12.17) equals its printed value.**

> "`|H| + (Gamma + 1) sum_{l' > l1} R_l'
>    + sum_{l' >= l1} (2 R_{l'+1} + (Gamma + 1) R_{l'+1})`"

is exactly `|H| + (2 Gamma + 4) sum_{l' > l1} R_l'`. -/
theorem p1211_printed_sum_eq (gamma a b Hcard : ℕ) (Rl : ℕ → ℕ) :
    Hcard + (gamma + 1) * (∑ l' ∈ Finset.Ioc a b, Rl l') +
        ∑ j ∈ Finset.Ico a b,
          (2 * Rl (j + 1) + (gamma + 1) * Rl (j + 1)) =
      Hcard + (2 * gamma + 4) * ∑ l' ∈ Finset.Ioc a b, Rl l' := by
  have hshift : ∑ j ∈ Finset.Ico a b,
      (2 * Rl (j + 1) + (gamma + 1) * Rl (j + 1)) =
        ∑ l' ∈ Finset.Ioc a b, (2 * Rl l' + (gamma + 1) * Rl l') :=
    p1211_sum_shift (fun n => 2 * Rl n + (gamma + 1) * Rl n) a b
  have hpoint : ∀ x : ℕ, 2 * x + (gamma + 1) * x = (gamma + 3) * x := by
    intro x
    rw [← Nat.add_mul]
    have hcoef : 2 + (gamma + 1) = gamma + 3 := by omega
    rw [hcoef]
  have hfun : ∑ l' ∈ Finset.Ioc a b, (2 * Rl l' + (gamma + 1) * Rl l') =
      (gamma + 3) * ∑ l' ∈ Finset.Ioc a b, Rl l' := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l' _ => hpoint (Rl l')
  have hkey : (gamma + 1) * (∑ l' ∈ Finset.Ioc a b, Rl l') +
      (gamma + 3) * (∑ l' ∈ Finset.Ioc a b, Rl l') =
        (2 * gamma + 4) * ∑ l' ∈ Finset.Ioc a b, Rl l' := by
    rw [← Nat.add_mul]
    have hcoef : gamma + 1 + (gamma + 3) = 2 * gamma + 4 := by omega
    rw [hcoef]
  rw [hshift, hfun]
  omega

/-- **(12.17), the printed sum.**

"Repeating this process until reaching `r(M_l) = H` (at which time `Z` will
intersect one of the `|H|` particle lines, leading to at most `|H|` choices)
will then lead to at most
`|H| + (Gamma + 1) sum_{l' > l1} R_l' + sum_{l' >= l1} (2 R_{l'+1} +
(Gamma + 1) R_{l'+1})` choices for `Z`."

`D` is the post-refining ascent of `PLExceptions`: `D.tgt l'` is the set of
particle lines still in play at layer `l'` and `D.exc l'` is the set of
exceptions at that layer.  `hexc` is the printed per-layer exception count
`2 R_{l'+1} + (Gamma + 1) R_{l'+1}`, which the paper reads off from
Proposition 12.9(7) and Proposition 12.9(3); `htop` is Proposition 10.4(6)'s
`r(M_l) = H`; `hmem` and `hinj` are "this `Z` must intersect a particle line
`p in r(M_l')`" from Proposition 12.9(6) and Proposition 10.4(5), together
with Remark 10.5's "`p` can intersect at most one component"; and `hbad` is
the printed "with at most `(Gamma + 1) sum_{l' > l1} R_l'` exceptions, we may
assume `Z` contains a component of `M~_(l',0)`", from Proposition 12.9(3). -/
theorem p1211_thinTop_printed_sum (M : RawIncidence) (A : Finset M.Atom)
    {J : Type*} (X : J → Finset M.Atom) (gamma l1 ellHi : ℕ) (Rl : ℕ → ℕ)
    (H : Finset M.Line) (D : PLAscentData M.Line ellHi)
    (Good : M.BondComponent A → Prop) (f : M.BondComponent A → M.Line)
    (hl1 : l1 ≤ ellHi)
    (hmem : ∀ c, Good c → f c ∈ D.tgt l1)
    (hinj : ∀ c₁ c₂, Good c₁ → Good c₂ → f c₁ = f c₂ → c₁ = c₂)
    (htop : D.tgt ellHi = H)
    (hexc : ∀ j, (D.exc j).card ≤ 2 * Rl (j + 1) + (gamma + 1) * Rl (j + 1))
    (hbad : Nat.card {c : M.BondComponent A // ¬ Good c} ≤
      (gamma + 1) * ∑ l' ∈ Finset.Ioc l1 ellHi, Rl l') :
    p1211ComponentNumber M A X ≤
      H.card + (gamma + 1) * (∑ l' ∈ Finset.Ioc l1 ellHi, Rl l') +
        ∑ j ∈ Finset.Ico l1 ellHi,
          (2 * Rl (j + 1) + (gamma + 1) * Rl (j + 1)) := by
  have hcount := M.p1211_componentNumber_le_comp A X
  have hstep := M.plexcComponentNumber_le A Good f (D.tgt l1) hmem hinj
  have hasc := plexcAscent D l1 hl1
  rw [htop] at hasc
  have hsum : ∑ j ∈ Finset.Ico l1 ellHi, (D.exc j).card ≤
      ∑ j ∈ Finset.Ico l1 ellHi,
        (2 * Rl (j + 1) + (gamma + 1) * Rl (j + 1)) :=
    Finset.sum_le_sum fun j _ => hexc j
  omega

/-- **(12.17), first half.**  `N_z <= |H| + (2 Gamma + 4) sum_{l' > l1} R_l'`
for `z` the highest thin layer of `M`. -/
theorem p1211_thinTop_le (M : RawIncidence) (A : Finset M.Atom)
    {J : Type*} (X : J → Finset M.Atom) (gamma l1 ellHi : ℕ) (Rl : ℕ → ℕ)
    (H : Finset M.Line) (D : PLAscentData M.Line ellHi)
    (Good : M.BondComponent A → Prop) (f : M.BondComponent A → M.Line)
    (hl1 : l1 ≤ ellHi)
    (hmem : ∀ c, Good c → f c ∈ D.tgt l1)
    (hinj : ∀ c₁ c₂, Good c₁ → Good c₂ → f c₁ = f c₂ → c₁ = c₂)
    (htop : D.tgt ellHi = H)
    (hexc : ∀ j, (D.exc j).card ≤ 2 * Rl (j + 1) + (gamma + 1) * Rl (j + 1))
    (hbad : Nat.card {c : M.BondComponent A // ¬ Good c} ≤
      (gamma + 1) * ∑ l' ∈ Finset.Ioc l1 ellHi, Rl l') :
    p1211ComponentNumber M A X ≤
      H.card + (2 * gamma + 4) * ∑ l' ∈ Finset.Ioc l1 ellHi, Rl l' := by
  have hsum := M.p1211_thinTop_printed_sum A X gamma l1 ellHi Rl H D Good f
    hl1 hmem hinj htop hexc hbad
  rw [p1211_printed_sum_eq gamma l1 ellHi H.card Rl] at hsum
  exact hsum

/-- **(12.15) bounds the tail sum of (12.17).**  Each `R_l'` with `l' > l1` is
at most `(C6*)^{-1} . R_l1` by (12.15), so the whole tail sum is at most
`(l - l1) . (C6*)^{-1} . R_l1`. -/
theorem p1211_tail_sum_le (K : P1211Constants) (Rl : ℕ → ℕ) (l1 ellHi : ℕ)
    (Rl1 : ℝ)
    (hbound : ∀ l' ∈ Finset.Ioc l1 ellHi,
      (Rl l' : ℝ) ≤ K.cSix⁻¹ * Rl1) :
    ((∑ l' ∈ Finset.Ioc l1 ellHi, Rl l' : ℕ) : ℝ) ≤
      ((ellHi - l1 : ℕ) : ℝ) * (K.cSix⁻¹ * Rl1) := by
  calc ((∑ l' ∈ Finset.Ioc l1 ellHi, Rl l' : ℕ) : ℝ)
      = ∑ l' ∈ Finset.Ioc l1 ellHi, (Rl l' : ℝ) := by
        rw [Nat.cast_sum]
    _ ≤ ∑ _l' ∈ Finset.Ioc l1 ellHi, K.cSix⁻¹ * Rl1 :=
        Finset.sum_le_sum hbound
    _ = ((Finset.Ioc l1 ellHi).card : ℝ) * (K.cSix⁻¹ * Rl1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((ellHi - l1 : ℕ) : ℝ) * (K.cSix⁻¹ * Rl1) := by
        rw [Nat.card_Ioc]

/-- **(12.17), second half.**
`|H| + (2 Gamma + 4) sum_{l' > l1} R_l' < C2* (C6*)^{-1} . R_l1`.

`hH` is Reduction 1's `|H| <= (C12*)^{-1} rho`, `hS` is the tail bound of
`p1211_tail_sum_le`, and `hconstTwo` is the purely numerical comparison the
paper leaves to its constant hierarchy. -/
theorem p1211_thinTop_lt (K : P1211Constants) (Hcard S L : ℕ)
    (rho Rl1 : ℝ)
    (hH : (Hcard : ℝ) ≤ K.cTwelve⁻¹ * rho)
    (hS : (S : ℝ) ≤ (L : ℝ) * (K.cSix⁻¹ * Rl1))
    (hconstTwo : K.cTwelve⁻¹ * rho +
        (2 * (K.gamma : ℝ) + 4) * ((L : ℝ) * (K.cSix⁻¹ * Rl1)) <
      K.cTwo * (K.cSix⁻¹ * Rl1)) :
    (Hcard : ℝ) + (2 * (K.gamma : ℝ) + 4) * (S : ℝ) <
      K.cTwo * (K.cSix⁻¹ * Rl1) := by
  have hcoef : (0 : ℝ) ≤ 2 * (K.gamma : ℝ) + 4 := by
    have hg : (0 : ℝ) ≤ (K.gamma : ℝ) := le_of_lt (p1211_gamma_pos K)
    positivity
  have hterm : (2 * (K.gamma : ℝ) + 4) * (S : ℝ) ≤
      (2 * (K.gamma : ℝ) + 4) * ((L : ℝ) * (K.cSix⁻¹ * Rl1)) :=
    mul_le_mul_of_nonneg_left hS hcoef
  exact lt_of_le_of_lt (add_le_add hH hterm) hconstTwo

/-! ## (12.17) from the printed recursion of `PLAscentRecursion`

`Boltzmann/Molecule/Cutting/PLAscentRecursion.lean` carries out the printed
ascent as a recursion that holds the component fixed and moves only the
particle line it has reached, so that the only injectivity it uses is Remark
10.5(i), the component-to-line injectivity the paper actually states.  The
statements below feed that recursion into (12.17), replacing the five named
hypotheses `hmem`, `hinj`, `htop`, `hexc` and `hbad` of
`p1211_thinTop_printed_sum`.

The recursion's own bound runs over the levels `Finset.Icc l1 l`.  The
printed (12.17) runs over `l' > l1` only, and the printed reason is "note
that the layer `l1` or `(l1, 0)` is unrefined": the thin layers
`M~_(l1,j)` with `j >= 1` are empty, so the level `l1` contributes nothing.
That printed sentence is the hypothesis `hunrefined` below, and it is what
sharpens `Finset.Icc l1 l` to `Finset.Ioc l1 l`, which is the range
(12.15) controls. -/

/-- A closed range of natural numbers is its left endpoint together with the
corresponding half-open range. -/
theorem wirIccEqInsertIoc (a b : ℕ) (hab : a ≤ b) :
    Finset.Icc a b = insert a (Finset.Ioc a b) := by
  ext k
  rw [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.eq_or_lt_of_le h1 with heq | hlt
    · exact Or.inl heq.symm
    · exact Or.inr ⟨hlt, h2⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨le_refl _, hab⟩
    · exact ⟨le_of_lt h1, h2⟩

/-- The left endpoint is outside the half-open range. -/
theorem wirNotMemIoc (a b : ℕ) : a ∉ Finset.Ioc a b := by
  intro h
  rw [Finset.mem_Ioc] at h
  omega

/-- The step exceptions of the recursion sit at the levels `l1 + 1, ..., l`,
so their sum is bounded by a sum over `Finset.Ioc l1 l`, sharpening
`ascSumShift_le`, which enlarges the same range to `Finset.Icc l1 l`. -/
theorem wirSumShiftIoc_le (lo hi : ℕ) (F : ℕ → ℕ) :
    ∑ d ∈ Finset.range (hi - lo), F (lo + d + 1) ≤
      ∑ k ∈ Finset.Ioc lo hi, F k := by
  classical
  have hmem : ∀ d ∈ Finset.range (hi - lo),
      lo + d + 1 ∈ Finset.Ioc lo hi := by
    intro d hd
    rw [Finset.mem_range] at hd
    rw [Finset.mem_Ioc]
    omega
  have hinj : ∀ d₁ ∈ Finset.range (hi - lo),
      ∀ d₂ ∈ Finset.range (hi - lo),
        lo + d₁ + 1 = lo + d₂ + 1 → d₁ = d₂ := by
    intro d₁ _ d₂ _ heq
    omega
  calc ∑ d ∈ Finset.range (hi - lo), F (lo + d + 1)
      = ∑ k ∈ (Finset.range (hi - lo)).image (fun d => lo + d + 1), F k :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ k ∈ Finset.Ioc lo hi, F k :=
        Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmem)

/-- **The printed exception count of (12.17), over the printed range.**

The components of `ascContext.ground` reaching no particle line of the top
level number at most the printed total of exceptions summed over
`l1 < l' <= l`.  This is `ascNatCardMissing_le` with its range sharpened
from `Finset.Icc l1 l` to `Finset.Ioc l1 l`, which the printed "the layer
`l1` or `(l1, 0)` is unrefined" licenses: the start exceptions of the level
`l1` are counted by the components of the thin layers `M~_(l1,j)` with
`j >= 1`, and there are none. -/
theorem wirNatCardMissingIoc_le (C : M.ascContext)
    (hunrefined : C.posThin C.lo = ∅) :
    Nat.card {c : M.BondComponent C.ground //
        ∀ p ∈ C.rline C.hi,
          ¬ M.LineIntersectsAtomSet (M.componentOfClass C.ground c) p} ≤
      ∑ k ∈ Finset.Ioc C.lo C.hi,
        ((C.lineExc k).card + 2 * M.bondComponentNumber (C.posThin k)) := by
  classical
  have hsplit := ascNatCardLeAdd
    (fun c : M.BondComponent C.ground => ∀ p ∈ C.rline C.hi,
      ¬ M.LineIntersectsAtomSet (M.componentOfClass C.ground c) p)
    (ascNeverEnters C)
    (fun c => ∃ d ∈ Finset.range (C.hi - C.lo), ascDrops C d c)
    (ascMissing_cover C)
  have hdrop : Nat.card {c : M.BondComponent C.ground //
      ∃ d ∈ Finset.range (C.hi - C.lo), ascDrops C d c} ≤
      ∑ d ∈ Finset.range (C.hi - C.lo),
        Nat.card {c : M.BondComponent C.ground // ascDrops C d c} :=
    ascNatCardLeSum _ _ _ fun _ hcc => hcc
  have hdrop2 : ∑ d ∈ Finset.range (C.hi - C.lo),
      Nat.card {c : M.BondComponent C.ground // ascDrops C d c} ≤
      ∑ d ∈ Finset.range (C.hi - C.lo),
        ((C.lineExc (C.lo + d + 1)).card +
          M.bondComponentNumber (C.posThin (C.lo + d + 1))) := by
    refine Finset.sum_le_sum fun d hd => ?_
    rw [Finset.mem_range] at hd
    exact ascNatCardDrops_le C d (by omega)
  have hshift : ∑ d ∈ Finset.range (C.hi - C.lo),
      ((C.lineExc (C.lo + d + 1)).card +
        M.bondComponentNumber (C.posThin (C.lo + d + 1))) ≤
      ∑ k ∈ Finset.Ioc C.lo C.hi,
        ((C.lineExc k).card + M.bondComponentNumber (C.posThin k)) :=
    wirSumShiftIoc_le C.lo C.hi
      (fun m => (C.lineExc m).card + M.bondComponentNumber (C.posThin m))
  have hzero : M.bondComponentNumber (C.posThin C.lo) = 0 := by
    rw [hunrefined]
    exact M.b1213BondComponentNumber_empty
  have hnv : Nat.card {c : M.BondComponent C.ground // ascNeverEnters C c} ≤
      ∑ k ∈ Finset.Ioc C.lo C.hi,
        M.bondComponentNumber (C.posThin k) := by
    refine le_trans (ascNatCardNeverEnters_le C) (le_of_eq ?_)
    rw [wirIccEqInsertIoc C.lo C.hi C.lo_le_hi,
      Finset.sum_insert (wirNotMemIoc C.lo C.hi), hzero, Nat.zero_add]
  have hsum : ∑ k ∈ Finset.Ioc C.lo C.hi,
        M.bondComponentNumber (C.posThin k) +
      ∑ k ∈ Finset.Ioc C.lo C.hi,
        ((C.lineExc k).card + M.bondComponentNumber (C.posThin k)) =
      ∑ k ∈ Finset.Ioc C.lo C.hi,
        ((C.lineExc k).card + 2 * M.bondComponentNumber (C.posThin k)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by omega
  omega

/-- **(12.17) itself, over the printed range.**  The number of components of
`ascContext.ground` is at most `|H|` plus the printed total of exceptions
summed over `l1 < l' <= l`, where `|H|` is the number of particle lines of
the top level.

The `|H|` half is Remark 10.5(i) alone, through
`RawIncidence.b1213NatCardMeetsLine_le`. -/
theorem wirComponentNumberIoc_le (C : M.ascContext)
    (hunrefined : C.posThin C.lo = ∅) :
    M.bondComponentNumber C.ground ≤
      (C.rline C.hi).card +
        ∑ k ∈ Finset.Ioc C.lo C.hi,
          ((C.lineExc k).card +
            2 * M.bondComponentNumber (C.posThin k)) := by
  classical
  rw [M.b1213BondComponentNumber_eq C.ground]
  have hsplit := ascNatCardLeAdd (fun _ : M.BondComponent C.ground => True)
    (fun c => ∃ p ∈ C.rline C.hi,
      M.LineIntersectsAtomSet (M.componentOfClass C.ground c) p)
    (fun c => ∀ p ∈ C.rline C.hi,
      ¬ M.LineIntersectsAtomSet (M.componentOfClass C.ground c) p)
    (fun c _ => by
      by_cases hcc : ∃ p ∈ C.rline C.hi,
          M.LineIntersectsAtomSet (M.componentOfClass C.ground c) p
      · exact Or.inl hcc
      · refine Or.inr ?_
        push Not at hcc
        exact hcc)
  have htriv : Nat.card {_c : M.BondComponent C.ground // True} =
      Nat.card (M.BondComponent C.ground) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)
  have hlines := M.b1213NatCardMeetsLine_le C.ground (C.rline C.hi)
    C.remark105
  have hmiss := wirNatCardMissingIoc_le C hunrefined
  omega

/-- **(12.17), first half, from the printed recursion.**

`N_z <= |H| + (2 Gamma + 4) sum_{l' > l1} R_l'` for `z` the highest thin
layer of `M`, with the same conclusion as `p1211_thinTop_le` but none of its
five named hypotheses: `hmem`, `hinj`, `htop`, `hexc` and `hbad` are all
supplied by the recursion of `PLAscentRecursion`, whose own inputs are the
fields of `ascContext`.

`hexcCard` is Proposition 12.9(7)'s printed `2 R_l'` and `hposCard` is
Proposition 12.9(3)'s printed `(Gamma + 1) R_l'`; together they are the
whole content of the old `hexc`.  `hunrefined` is the printed "the layer
`l1` or `(l1, 0)` is unrefined". -/
theorem wirP1211ThinTopLeOfAscent (C : M.ascContext) {J : Type*}
    (X : J → Finset M.Atom) (gamma : ℕ) (Rl : ℕ → ℕ)
    (hunrefined : C.posThin C.lo = ∅)
    (hexcCard : ∀ k, (C.lineExc k).card ≤ 2 * Rl k)
    (hposCard : ∀ k,
      M.bondComponentNumber (C.posThin k) ≤ (gamma + 1) * Rl k) :
    p1211ComponentNumber M C.ground X ≤
      (C.rline C.hi).card +
        (2 * gamma + 4) * ∑ l' ∈ Finset.Ioc C.lo C.hi, Rl l' := by
  classical
  have hcount := M.p1211_componentNumber_le_comp C.ground X
  have hcomp := wirComponentNumberIoc_le C hunrefined
  have hbound : ∑ k ∈ Finset.Ioc C.lo C.hi,
      ((C.lineExc k).card + 2 * M.bondComponentNumber (C.posThin k)) ≤
      (2 * gamma + 4) * ∑ l' ∈ Finset.Ioc C.lo C.hi, Rl l' := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := hexcCard k
    have h2 := hposCard k
    have h3 : (2 * gamma + 4) * Rl k = 2 * (gamma * Rl k) + 4 * Rl k := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have h4 : (gamma + 1) * Rl k = gamma * Rl k + Rl k := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  omega

/-- **(12.17) in full, from the printed recursion.**

`N_z <= |H| + (2 Gamma + 4) sum_{l' > l1} R_l' < C2* (C6*)^{-1} . R_l1` for
`z` the highest thin layer of `M`: the same conclusion as `p1211_1217`, with
the ascent supplied by `PLAscentRecursion` instead of by the five named
hypotheses `hmem`, `hinj`, `htop`, `hexc` and `hbad`.

Here `|H|` is `(C.rline C.hi).card`, the number of particle lines of the top
level of the ascent, which Proposition 10.4(6)'s `r(M_l) = H` identifies with
`|H|`; the old `htop` asserted that identification instead. -/
theorem wirP1211_1217_ofAscent (C : M.ascContext) {J : Type*}
    (X : J → Finset M.Atom) (K : P1211Constants) (Rl : ℕ → ℕ)
    (rho Rl1 : ℝ)
    (hunrefined : C.posThin C.lo = ∅)
    (hexcCard : ∀ k, (C.lineExc k).card ≤ 2 * Rl k)
    (hposCard : ∀ k,
      M.bondComponentNumber (C.posThin k) ≤ (K.gamma + 1) * Rl k)
    (hH : (((C.rline C.hi).card : ℕ) : ℝ) ≤ K.cTwelve⁻¹ * rho)
    (hRbound : ∀ l' ∈ Finset.Ioc C.lo C.hi, (Rl l' : ℝ) ≤ K.cSix⁻¹ * Rl1)
    (hconstTwo : K.cTwelve⁻¹ * rho +
        (2 * (K.gamma : ℝ) + 4) *
          (((C.hi - C.lo : ℕ) : ℝ) * (K.cSix⁻¹ * Rl1)) <
      K.cTwo * (K.cSix⁻¹ * Rl1)) :
    p1211ComponentNumber M C.ground X ≤
        (C.rline C.hi).card +
          (2 * K.gamma + 4) * ∑ l' ∈ Finset.Ioc C.lo C.hi, Rl l' ∧
      (p1211ComponentNumber M C.ground X : ℝ) <
        K.cTwo * (K.cSix⁻¹ * Rl1) := by
  have hnat := wirP1211ThinTopLeOfAscent C X K.gamma Rl hunrefined hexcCard
    hposCard
  refine ⟨hnat, ?_⟩
  have hreal : (p1211ComponentNumber M C.ground X : ℝ) ≤
      (((C.rline C.hi).card : ℕ) : ℝ) + (2 * (K.gamma : ℝ) + 4) *
        ((∑ l' ∈ Finset.Ioc C.lo C.hi, Rl l' : ℕ) : ℝ) := by
    exact_mod_cast hnat
  refine lt_of_le_of_lt hreal ?_
  exact p1211_thinTop_lt K (C.rline C.hi).card
    (∑ l' ∈ Finset.Ioc C.lo C.hi, Rl l') (C.hi - C.lo) rho Rl1 hH
    (p1211_tail_sum_le K Rl C.lo C.hi Rl1 hRbound) hconstTwo

/-! ## (12.18): the choice of the thin layer `z` -/

/-- The printed exponent of (12.18), `n(z) - n((l1,0)) + 1`, so that
`(C5*)^{n((l1,0)) - n(z) - 1} = ((C5*)^{-1})^{p1211ThinDepth}`.

Since `z >= (l1, 0)` throughout (12.18), `n((l1,0)) <= n(z)` and the truncated
subtraction here is the honest one. -/
def p1211ThinDepth (bounds : LayerBounds) (gamma : ℕ)
    (zetaBot zeta : ThinLayer bounds) : ℕ :=
  layerSelectionThinCount bounds gamma zeta + 1 -
    layerSelectionThinCount bounds gamma zetaBot

/-- At the bottom thin layer `(l1, 0)` the printed exponent is `1`, so the
printed bound there reads `N_{(l1,0)} >= (C5*)^{-1} . R_l1`. -/
theorem p1211_thinDepth_self (bounds : LayerBounds) (gamma : ℕ)
    (zetaBot : ThinLayer bounds) :
    p1211ThinDepth bounds gamma zetaBot zetaBot = 1 := by
  unfold p1211ThinDepth
  omega

/-- A thin layer below or equal to another, and different from it, is
strictly below it. -/
theorem p1211_thin_lt_of_le_of_ne {bounds : LayerBounds}
    {zeta xi : ThinLayer bounds} (hle : zeta.Le xi) (hne : zeta ≠ xi) :
    zeta.Lt xi := by
  have hne' : ¬ (zeta.layer.1 = xi.layer.1 ∧ zeta.index = xi.index) := by
    intro hcon
    exact hne ((ThinLayer.ext_iff' zeta xi).mpr hcon)
  simp only [ThinLayer.Le] at hle
  simp only [ThinLayer.Lt]
  omega

/-- **(12.18), the companion bound from the first.**

`(C5*)^{n((l1,0)) - n(z') - 1} . R_l1 <= (C5*)^{-1} . N_z` for every thin
layer `z' > z`, given only the printed first inequality at `z`.  This is the
derivation that `definition1212_v_chain` performs for (12.25). -/
theorem p1211_thinDepth_chain {bounds : LayerBounds} (K : P1211Constants)
    (gamma : ℕ) (zetaBot zeta xi : ThinLayer bounds) (Rl1 Nzeta : ℝ)
    (hRl1 : 0 ≤ Rl1) (hbot : zetaBot.Le zeta) (hlt : zeta.Lt xi)
    (hxi : xi.index < gamma + 2)
    (hge : K.cFive⁻¹ ^ p1211ThinDepth bounds gamma zetaBot zeta * Rl1 ≤
      Nzeta) :
    K.cFive⁻¹ ^ p1211ThinDepth bounds gamma zetaBot xi * Rl1 ≤
      K.cFive⁻¹ * Nzeta := by
  have hcount := layerSelectionThinCount_lt bounds gamma hlt hxi
  have hmono := layerSelectionThinCount_mono bounds gamma hbot
  have hdepth : p1211ThinDepth bounds gamma zetaBot zeta + 1 ≤
      p1211ThinDepth bounds gamma zetaBot xi := by
    unfold p1211ThinDepth
    omega
  have hstep : K.cFive⁻¹ ^ p1211ThinDepth bounds gamma zetaBot xi ≤
      K.cFive⁻¹ ^ (p1211ThinDepth bounds gamma zetaBot zeta + 1) :=
    layerSelection_inv_pow_le K.one_le_cFive hdepth
  calc K.cFive⁻¹ ^ p1211ThinDepth bounds gamma zetaBot xi * Rl1
      ≤ K.cFive⁻¹ ^ (p1211ThinDepth bounds gamma zetaBot zeta + 1) * Rl1 :=
        mul_le_mul_of_nonneg_right hstep hRl1
    _ = K.cFive⁻¹ *
          (K.cFive⁻¹ ^ p1211ThinDepth bounds gamma zetaBot zeta * Rl1) := by
        rw [pow_succ', mul_assoc]
    _ ≤ K.cFive⁻¹ * Nzeta :=
        mul_le_mul_of_nonneg_left hge (p1211_cFive_inv_nonneg K)

/-- **(12.18).**  "Now, using (12.17), we see that there exists a (maximal)
thin layer `z >= (l1, 0)`, which is not the highest thin layer of `M`, such
that `N_z >= (C5*)^{n((l1,0)) - n(z) - 1} . R_l1`;
`N_z' < (C5*)^{n((l1,0)) - n(z') - 1} . R_l1 <= (C5*)^{-1} . N_z` for all
`z' > z`."

`z` is the largest element of the explicit candidate set of thin layers
meeting the first printed inequality, exactly the idiom of
`definition1212_exists_zetaD`.  The candidate set is nonempty outright,
because at `(l1, 0)` the printed exponent is `1` and the printed bound is the
second case `N >= (C5*)^{-1} R_l1` itself, which is the hypothesis `hlarge`.
The hypothesis `htop` is what (12.17) supplies at the highest thin layer, and
it is exactly what forces `z` not to be that highest thin layer. -/
theorem p1211_exists_thinZeta {bounds : LayerBounds} (K : P1211Constants)
    (gamma : ℕ) (zetaBot zetaMax : ThinLayer bounds)
    (Nz : ThinLayer bounds → ℕ) (Rl1 : ℝ) (hRl1 : 0 ≤ Rl1)
    (hbotAdm : zetaBot.index < gamma + 2) (hbotLe : zetaBot.Le zetaMax)
    (hlarge : K.cFive⁻¹ * Rl1 ≤ (Nz zetaBot : ℝ))
    (htop : (Nz zetaMax : ℝ) <
      K.cFive⁻¹ ^ p1211ThinDepth bounds gamma zetaBot zetaMax * Rl1) :
    ∃ zeta : ThinLayer bounds, zeta.index < gamma + 2 ∧ zetaBot.Le zeta ∧
      zeta.Lt zetaMax ∧
      K.cFive⁻¹ ^ p1211ThinDepth bounds gamma zetaBot zeta * Rl1 ≤
        (Nz zeta : ℝ) ∧
      ∀ xi : ThinLayer bounds, xi.index < gamma + 2 → zeta.Lt xi →
        xi.Le zetaMax →
          (Nz xi : ℝ) <
              K.cFive⁻¹ ^ p1211ThinDepth bounds gamma zetaBot xi * Rl1 ∧
            K.cFive⁻¹ ^ p1211ThinDepth bounds gamma zetaBot xi * Rl1 ≤
              K.cFive⁻¹ * (Nz zeta : ℝ) := by
  classical
  set cand : Finset (ThinLayer bounds) :=
    (layerSelectionAdmissibleThin bounds gamma).filter (fun z =>
      zetaBot.Le z ∧ z.Le zetaMax ∧
        K.cFive⁻¹ ^ p1211ThinDepth bounds gamma zetaBot z * Rl1 ≤
          (Nz z : ℝ)) with hcand
  have hbotMem : zetaBot ∈ cand := by
    rw [hcand, Finset.mem_filter]
    refine ⟨(layerSelection_mem_admissibleThin bounds gamma _).mpr hbotAdm,
      ThinLayer.le_refl _, hbotLe, ?_⟩
    rw [p1211_thinDepth_self bounds gamma zetaBot, pow_one]
    exact hlarge
  obtain ⟨best, hbest, hmax⟩ :=
    Finset.exists_max_image cand
      (fun xi : ThinLayer bounds =>
        layerSelectionThinCount bounds gamma xi) ⟨zetaBot, hbotMem⟩
  rw [hcand, Finset.mem_filter] at hbest
  have hbestAdm : best.index < gamma + 2 :=
    (layerSelection_mem_admissibleThin bounds gamma best).mp hbest.1
  have hne : best ≠ zetaMax := by
    intro hEq
    rw [hEq] at hbest
    exact absurd hbest.2.2.2 (not_le.mpr htop)
  refine ⟨best, hbestAdm, hbest.2.1,
    p1211_thin_lt_of_le_of_ne hbest.2.2.1 hne, hbest.2.2.2, ?_⟩
  intro xi hxiAdm hxiLt hxiLe
  refine ⟨?_, p1211_thinDepth_chain K gamma zetaBot best xi Rl1 (Nz best : ℝ)
    hRl1 hbest.2.1 hxiLt hxiAdm hbest.2.2.2⟩
  by_contra hcontra
  rw [not_lt] at hcontra
  have hmem : xi ∈ cand := by
    rw [hcand, Finset.mem_filter]
    exact ⟨(layerSelection_mem_admissibleThin bounds gamma xi).mpr hxiAdm,
      ThinLayer.le_trans hbest.2.1 (ThinLayer.le_of_lt hxiLt), hxiLe,
      hcontra⟩
  have hle := hmax xi hmem
  have hlt := layerSelectionThinCount_lt bounds gamma hxiLt hxiAdm
  omega

/-! ## (12.19): the set `Y`, its components, and Proposition 12.10's
hypotheses -/

/-- A selected subset is closed in an ambient selected set when no bond of the
ambient set leaves it.  Remark 10.5's "any union of connected components of a
layer interval" is exactly a closed subset in this sense, and `Y` of (12.19)
is one. -/
def p1211ClosedIn (M : RawIncidence) (B A : Finset M.Atom) : Prop :=
  ∀ u ∈ B, ∀ v ∈ A, M.BondAdjacent u v → v ∈ B

/-- **Connectivity descends to a closed subset.**  A path of the ambient set
that has one endpoint in a closed subset stays inside that subset, so its two
endpoints are already connected there. -/
theorem p1211_same_of_closed (M : RawIncidence) {B A : Finset M.Atom}
    (hclosed : p1211ClosedIn M B A) {u v : M.AtomIn A}
    (h : M.SameBondComponentWithin A u v) :
    (∀ hu : u.1 ∈ B, ∃ hv : v.1 ∈ B,
        M.SameBondComponentWithin B ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∧
      (∀ hv : v.1 ∈ B, ∃ hu : u.1 ∈ B,
        M.SameBondComponentWithin B ⟨v.1, hv⟩ ⟨u.1, hu⟩) := by
  induction h with
  | rel a b hab =>
      refine ⟨fun ha => ?_, fun hb => ?_⟩
      · have hbB : b.1 ∈ B := hclosed a.1 ha b.1 b.2 hab
        exact ⟨hbB, Relation.EqvGen.rel _ _ hab⟩
      · have haB : a.1 ∈ B :=
          hclosed b.1 hb a.1 a.2 (M.bondAdjacent_symm hab)
        exact ⟨haB, Relation.EqvGen.rel _ _ (M.bondAdjacent_symm hab)⟩
  | refl a =>
      exact ⟨fun ha => ⟨ha, Relation.EqvGen.refl _⟩,
        fun ha => ⟨ha, Relation.EqvGen.refl _⟩⟩
  | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ _ _ _ ihone ihtwo =>
      refine ⟨fun ha => ?_, fun hc => ?_⟩
      · obtain ⟨hb, hab⟩ := ihone.1 ha
        obtain ⟨hcB, hbc⟩ := ihtwo.1 hb
        exact ⟨hcB, Relation.EqvGen.trans _ _ _ hab hbc⟩
      · obtain ⟨hb, hcb⟩ := ihtwo.2 hc
        obtain ⟨haB, hba⟩ := ihone.2 hb
        exact ⟨haB, Relation.EqvGen.trans _ _ _ hcb hba⟩

/-- Connected atoms of a selected set have the same component. -/
theorem p1211_componentOfAtomIn_eq_of_same (M : RawIncidence)
    (A : Finset M.Atom) {a b : M.AtomIn A}
    (h : M.SameBondComponentWithin A a b) :
    M.componentOfAtomIn A a = M.componentOfAtomIn A b := by
  show M.componentOfClass A (M.atomBondComponent A a) =
    M.componentOfClass A (M.atomBondComponent A b)
  congr 1
  exact (M.bondComponentMk_eq_iff A a b).mpr h

/-- **A closed subset has the same components as the ambient set.** -/
theorem p1211_componentOfAtomIn_eq_of_closed (M : RawIncidence)
    {B A : Finset M.Atom} (hBA : B ⊆ A) (hclosed : p1211ClosedIn M B A)
    {x : M.Atom} (hx : x ∈ B) :
    M.componentOfAtomIn B ⟨x, hx⟩ = M.componentOfAtomIn A ⟨x, hBA hx⟩ := by
  ext y
  rw [M.mem_componentOfAtomIn, M.mem_componentOfAtomIn]
  constructor
  · rintro ⟨hyB, hsame⟩
    exact ⟨hBA hyB, M.lemma127_sameBondComponentWithin_mono hBA hsame⟩
  · rintro ⟨hyA, hsame⟩
    obtain ⟨hyB, hsameB⟩ := (M.p1211_same_of_closed hclosed hsame).2 hx
    exact ⟨hyB, Relation.EqvGen.symm _ _ hsameB⟩

/-- The component of a class is the component of its chosen representative. -/
theorem p1211_componentOfAtomIn_out (M : RawIncidence) (B : Finset M.Atom)
    (c : M.BondComponent B) :
    M.componentOfAtomIn B (Quotient.out c) = M.componentOfClass B c := by
  show M.componentOfClass B (M.atomBondComponent B (Quotient.out c)) =
    M.componentOfClass B c
  congr 1
  exact Quotient.out_eq c

/-- **(12.19)'s set `Y`.**  "Define `Y` to be the union of all components of
`M~_[(l1,0):z+]` that contains some `X_j` (`1 <= j <= N`)."

`A` is the refined range `M~_[(l1,0):z+]`, and an atom of `A` belongs to `Y`
exactly when its own component of `A` contains one of the `X_j`. -/
noncomputable def p1211MarkedUnion (M : RawIncidence) (A : Finset M.Atom)
    {J : Type*} (X : J → Finset M.Atom) : Finset M.Atom := by
  classical
  exact A.filter fun x => ∃ hx : x ∈ A, ∃ j : J,
    X j ⊆ M.componentOfAtomIn A ⟨x, hx⟩

/-- Membership in `Y`. -/
theorem p1211_mem_markedUnion (M : RawIncidence) (A : Finset M.Atom)
    {J : Type*} (X : J → Finset M.Atom) (x : M.Atom) :
    x ∈ p1211MarkedUnion M A X ↔
      ∃ hx : x ∈ A, ∃ j : J, X j ⊆ M.componentOfAtomIn A ⟨x, hx⟩ := by
  classical
  rw [p1211MarkedUnion, Finset.mem_filter]
  constructor
  · rintro ⟨-, hmark⟩
    exact hmark
  · rintro ⟨hx, hmark⟩
    exact ⟨hx, hx, hmark⟩

/-- `Y` is part of the refined range it was cut out of. -/
theorem p1211_markedUnion_subset (M : RawIncidence) (A : Finset M.Atom)
    {J : Type*} (X : J → Finset M.Atom) : p1211MarkedUnion M A X ⊆ A := by
  intro x hx
  exact ((M.p1211_mem_markedUnion A X x).mp hx).choose

/-- **`Y` is a union of whole components**, so no bond of the refined range
leaves it.  This is the printed "there is no bond between `Y` and
`M~_[(l1,0):z+] \ Y`" of page 142. -/
theorem p1211_markedUnion_closed (M : RawIncidence) (A : Finset M.Atom)
    {J : Type*} (X : J → Finset M.Atom) :
    p1211ClosedIn M (p1211MarkedUnion M A X) A := by
  intro u hu v hv hadj
  obtain ⟨huA, j, hj⟩ := (M.p1211_mem_markedUnion A X u).mp hu
  refine (M.p1211_mem_markedUnion A X v).mpr ⟨hv, j, ?_⟩
  have heq : M.componentOfAtomIn A ⟨u, huA⟩ = M.componentOfAtomIn A ⟨v, hv⟩ :=
    M.p1211_componentOfAtomIn_eq_of_same A
      (Relation.EqvGen.rel (⟨u, huA⟩ : M.AtomIn A) ⟨v, hv⟩ hadj)
  rw [← heq]
  exact hj

/-! ## Remark 3.14's circuit-rank monotonicity, as used below -/

/-- A subset of a forest is a forest.  The circuit rank of Definition 3.13 is
monotone under inclusion (`def128_recollisionNumber_subset_le`, Remark 3.14)
and nonnegative (`recollisionNumber_nonneg`, Remark 3.14), so it vanishes on
every subset of a set on which it vanishes. -/
theorem p1211_isForestIn_of_subset (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed)
    {S T : Finset M.Atom} (hST : S ⊆ T) (hT : M.IsForestIn hbond T) :
    M.IsForestIn hbond S := by
  have hle := M.def128_recollisionNumber_subset_le hbond hST
  have hnn := M.recollisionNumber_nonneg hbond S
  unfold IsForestIn at hT ⊢
  omega

/-- A superset of a cyclic set is cyclic; this is the printed "each `X_j`
already contains a cycle, and so does any component that contains some
`X_j`".  The step is Remark 3.14's circuit-rank monotonicity, proved as
`def128_recollisionNumber_subset_le`. -/
theorem p1211_isCyclic_of_superset (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed)
    {S T : Finset M.Atom} (hST : S ⊆ T) (hS : M.IsCyclic hbond S) :
    M.IsCyclic hbond T :=
  lt_of_lt_of_le hS (M.def128_recollisionNumber_subset_le hbond hST)

/-! ## The two hypotheses of Proposition 12.10, verified for `Y` -/

/-- **Proposition 12.10(i) for `Y`: `YU` is a forest.**

`YU = Y n M~_z+` is part of the single thin layer `M~_z+`, which is a forest
by Proposition 12.9(3)-(4), recorded in `Refinement.WellFormed.forest`.  This
is the printed "the new thin layer we include at each time is a forest" of
page 140. -/
theorem p1211_yUp_isForest {data : LayerData M} (Rf : data.Refinement)
    (hbond : M.BondOrientationWellFormed) (gamma : ℕ)
    (hwf : Rf.WellFormed hbond gamma)
    (Y : Finset M.Atom) (zetaPlus : ThinLayer data.bounds) :
    M.IsForestIn hbond (Y ∩ Rf.atomsAtThin zetaPlus) :=
  M.p1211_isForestIn_of_subset hbond Finset.inter_subset_right
    (hwf.isForestIn_atomsAtThin zetaPlus)

/-- **Proposition 12.10(ii) for `Y`: no atom in `YD` is parent of an atom in
`YU`.**

`YD = Y n M~_[(l1,0):z]` lies in thin layers at most `z`, while
`YU = Y n M~_z+` lies in the strictly higher thin layer `z+`; a parent never
sits in a strictly lower thin layer, which is Proposition 12.9(5) in the form
`Refinement.WellFormed.thinLayer_le_of_parent`. -/
theorem p1211_yDown_not_parent_yUp {data : LayerData M} (Rf : data.Refinement)
    (hbond : M.BondOrientationWellFormed) (gamma : ℕ)
    (hwf : Rf.WellFormed hbond gamma) (hmono : data.ParentLayersMonotone)
    (Y : Finset M.Atom) (zetaBot zeta zetaPlus : ThinLayer data.bounds)
    (hlt : zeta.Lt zetaPlus) :
    ∀ a ∈ Y ∩ Rf.atomsThinIcc zetaBot zeta,
      ∀ b ∈ Y ∩ Rf.atomsAtThin zetaPlus, ¬ M.Parent a b := by
  intro a ha b hb hparent
  have haT := (Finset.mem_inter.mp ha).2
  have hbT := (Finset.mem_inter.mp hb).2
  rw [Rf.mem_atomsThinIcc] at haT
  rw [Rf.mem_atomsAtThin] at hbT
  have hle := hwf.thinLayer_le_of_parent hmono
    ((Rf.mem_survivors a).mpr haT.1) ((Rf.mem_survivors b).mpr hbT.1) hparent
  rw [hbT.2] at hle
  exact ((ThinLayer.not_lt_iff_le zeta zetaPlus).mpr
    (ThinLayer.le_trans hle haT.2.2)) hlt

/-- Proposition 12.10's `#cyc.comp(MD)`, "the number of components of `MD`
that contains a cycle within this component". -/
noncomputable def p1211CyclicComponentNumber (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (B : Finset M.Atom) : ℕ :=
  Nat.card {c : M.BondComponent B //
    M.IsCyclic hbond (M.componentOfClass B c)}

/-- **(12.19), first half: `#comp(Y) <= N_{z+}`.**

Each component of `Y` sits inside a component of the refined range
`M~_[(l1,0):z+]` that contains one of the `X_j`, and distinct components of
`Y` sit inside distinct ones, because `Y` is a union of whole components. -/
theorem p1211_comp_le (M : RawIncidence) (A : Finset M.Atom)
    {J : Type*} (X : J → Finset M.Atom) :
    M.bondComponentNumber (p1211MarkedUnion M A X) ≤
      p1211ComponentNumber M A X := by
  classical
  have hYA : p1211MarkedUnion M A X ⊆ A := M.p1211_markedUnion_subset A X
  have hclosed : p1211ClosedIn M (p1211MarkedUnion M A X) A :=
    M.p1211_markedUnion_closed A X
  have hmark : ∀ (z : M.Atom) (hz : z ∈ p1211MarkedUnion M A X),
      ∃ j : J, X j ⊆ M.componentOfClass A
        (M.atomBondComponent A ⟨z, hYA hz⟩) := by
    intro z hz
    obtain ⟨_, j, hj⟩ := (M.p1211_mem_markedUnion A X z).mp hz
    exact ⟨j, hj⟩
  have hcard : M.bondComponentNumber (p1211MarkedUnion M A X) =
      Nat.card (M.BondComponent (p1211MarkedUnion M A X)) := by
    rw [bondComponentNumber, Nat.card_eq_fintype_card]
  rw [hcard, p1211ComponentNumber]
  refine Nat.card_le_card_of_injective
    (fun c : M.BondComponent (p1211MarkedUnion M A X) =>
      (⟨M.atomBondComponent A
          ⟨(Quotient.out c).1, hYA (Quotient.out c).2⟩,
        hmark (Quotient.out c).1 (Quotient.out c).2⟩ :
        {c : M.BondComponent A //
          ∃ j : J, X j ⊆ M.componentOfClass A c})) ?_
  intro c1 c2 hEq
  have hval := congrArg Subtype.val hEq
  have hsameA := (M.bondComponentMk_eq_iff A
    ⟨(Quotient.out c1).1, hYA (Quotient.out c1).2⟩
    ⟨(Quotient.out c2).1, hYA (Quotient.out c2).2⟩).mp hval
  obtain ⟨_, hsameY⟩ :=
    (M.p1211_same_of_closed hclosed hsameA).1 (Quotient.out c1).2
  have hcls : M.atomBondComponent (p1211MarkedUnion M A X) (Quotient.out c1) =
      M.atomBondComponent (p1211MarkedUnion M A X) (Quotient.out c2) :=
    (M.bondComponentMk_eq_iff (p1211MarkedUnion M A X) _ _).mpr hsameY
  calc c1 = M.atomBondComponent (p1211MarkedUnion M A X) (Quotient.out c1) :=
        (Quotient.out_eq c1).symm
    _ = M.atomBondComponent (p1211MarkedUnion M A X) (Quotient.out c2) := hcls
    _ = c2 := Quotient.out_eq c2

/-- A component of a lower refined range that contains one of the `X_j` lies
entirely inside `Y n B`.  This is why the `N_z` marked components of
`M~_[(l1,0):z]` are components of `YD`. -/
theorem p1211_markedComponent_subset (M : RawIncidence) (A B : Finset M.Atom)
    {J : Type*} (X : J → Finset M.Atom) (hBA : B ⊆ A)
    {c : M.BondComponent B} {j : J} (hj : X j ⊆ M.componentOfClass B c) :
    M.componentOfClass B c ⊆ p1211MarkedUnion M A X ∩ B := by
  intro z hz
  obtain ⟨hzB, hzcls⟩ := (M.mem_componentOfClass B c z).mp hz
  refine Finset.mem_inter.mpr ⟨?_, hzB⟩
  refine (M.p1211_mem_markedUnion A X z).mpr ⟨hBA hzB, j, ?_⟩
  intro w hw
  obtain ⟨hwB, hwcls⟩ := (M.mem_componentOfClass B c w).mp (hj hw)
  have hEqcls : M.atomBondComponent B ⟨w, hwB⟩ =
      M.atomBondComponent B ⟨z, hzB⟩ := by
    rw [hwcls, hzcls]
  have hsameB : M.SameBondComponentWithin B ⟨w, hwB⟩ ⟨z, hzB⟩ :=
    (M.bondComponentMk_eq_iff B ⟨w, hwB⟩ ⟨z, hzB⟩).mp hEqcls
  rw [M.mem_componentOfAtomIn]
  exact ⟨hBA hwB, M.lemma127_sameBondComponentWithin_mono hBA hsameB⟩

/-- The chosen representative of a component belongs to it. -/
theorem p1211_out_mem_componentOfClass (M : RawIncidence)
    (B : Finset M.Atom) (c : M.BondComponent B) :
    (Quotient.out c).1 ∈ M.componentOfClass B c := by
  rw [← M.p1211_componentOfAtomIn_out B c, M.mem_componentOfAtomIn]
  exact ⟨(Quotient.out c).2, Relation.EqvGen.refl _⟩

/-- **(12.19), second half: `#cyc.comp(YD) >= N_z`.**

"Note that each `X_j` already contains a cycle, and so does any component
that contains some `X_j`; therefore each of the `N_z` components of
`M~_[(l1,0):z]` containing some `X_j` will contribute to `#cyc.comp(YD)`."

`hXcyclic` is "each `X_j` already contains a cycle"; what turns it into "and
so does any component that contains some `X_j`" is Remark 3.14's circuit-rank
monotonicity, through `p1211_isCyclic_of_superset`. -/
theorem p1211_cyc_ge (M : RawIncidence) (hbond : M.BondOrientationWellFormed)
    (A B : Finset M.Atom) {J : Type*} (X : J → Finset M.Atom)
    (hBA : B ⊆ A) (hXcyclic : ∀ j : J, M.IsCyclic hbond (X j)) :
    p1211ComponentNumber M B X ≤
      p1211CyclicComponentNumber M hbond (p1211MarkedUnion M A X ∩ B) := by
  classical
  have hYDB : p1211MarkedUnion M A X ∩ B ⊆ B := Finset.inter_subset_right
  have hclosedYD : p1211ClosedIn M (p1211MarkedUnion M A X ∩ B) B := by
    intro u hu v hv hadj
    exact Finset.mem_inter.mpr
      ⟨M.p1211_markedUnion_closed A X u (Finset.mem_inter.mp hu).1 v
        (hBA hv) hadj, hv⟩
  have hmemYD : ∀ c : {c : M.BondComponent B //
      ∃ j : J, X j ⊆ M.componentOfClass B c},
      (Quotient.out c.1).1 ∈ p1211MarkedUnion M A X ∩ B := by
    intro c
    exact M.p1211_markedComponent_subset A B X hBA c.2.choose_spec
      (M.p1211_out_mem_componentOfClass B c.1)
  have hcyc : ∀ c : {c : M.BondComponent B //
      ∃ j : J, X j ⊆ M.componentOfClass B c},
      M.IsCyclic hbond (M.componentOfClass (p1211MarkedUnion M A X ∩ B)
        (M.atomBondComponent (p1211MarkedUnion M A X ∩ B)
          ⟨(Quotient.out c.1).1, hmemYD c⟩)) := by
    intro c
    have hcompEq : M.componentOfAtomIn (p1211MarkedUnion M A X ∩ B)
          ⟨(Quotient.out c.1).1, hmemYD c⟩ =
        M.componentOfAtomIn B ⟨(Quotient.out c.1).1, hYDB (hmemYD c)⟩ :=
      M.p1211_componentOfAtomIn_eq_of_closed hYDB hclosedYD (hmemYD c)
    have hout : M.componentOfAtomIn B
        ⟨(Quotient.out c.1).1, hYDB (hmemYD c)⟩ =
          M.componentOfClass B c.1 := M.p1211_componentOfAtomIn_out B c.1
    have hsub : X c.2.choose ⊆
        M.componentOfClass (p1211MarkedUnion M A X ∩ B)
          (M.atomBondComponent (p1211MarkedUnion M A X ∩ B)
            ⟨(Quotient.out c.1).1, hmemYD c⟩) := by
      show X c.2.choose ⊆
        M.componentOfAtomIn (p1211MarkedUnion M A X ∩ B)
          ⟨(Quotient.out c.1).1, hmemYD c⟩
      rw [hcompEq, hout]
      exact c.2.choose_spec
    exact M.p1211_isCyclic_of_superset hbond hsub (hXcyclic _)
  rw [p1211ComponentNumber, p1211CyclicComponentNumber]
  refine Nat.card_le_card_of_injective
    (fun c => (⟨M.atomBondComponent (p1211MarkedUnion M A X ∩ B)
      ⟨(Quotient.out c.1).1, hmemYD c⟩, hcyc c⟩ :
      {c : M.BondComponent (p1211MarkedUnion M A X ∩ B) //
        M.IsCyclic hbond
          (M.componentOfClass (p1211MarkedUnion M A X ∩ B) c)})) ?_
  intro c1 c2 hEq
  have hval := congrArg Subtype.val hEq
  have hsameYD := (M.bondComponentMk_eq_iff (p1211MarkedUnion M A X ∩ B)
    ⟨(Quotient.out c1.1).1, hmemYD c1⟩
    ⟨(Quotient.out c2.1).1, hmemYD c2⟩).mp hval
  have hsameB := M.lemma127_sameBondComponentWithin_mono hYDB hsameYD
  have hcls : M.atomBondComponent B (Quotient.out c1.1) =
      M.atomBondComponent B (Quotient.out c2.1) :=
    (M.bondComponentMk_eq_iff B _ _).mpr hsameB
  refine Subtype.ext ?_
  calc c1.1 = M.atomBondComponent B (Quotient.out c1.1) :=
        (Quotient.out_eq c1.1).symm
    _ = M.atomBondComponent B (Quotient.out c2.1) := hcls
    _ = c2.1 := Quotient.out_eq c2.1

/-! ## (12.20), (12.21) and (12.22): the final arithmetic -/

/-- Halving a printed coefficient: `u/32 + u/32 = u/16`. -/
theorem p1211_half_thirtyTwo (u : ℝ) : u / 32 + u / 32 = u / 16 := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add]
  norm_num

/-- Halving a printed coefficient: `u/16 + u/16 = u/8`. -/
theorem p1211_half_sixteen (u : ℝ) : u / 16 + u / 16 = u / 8 := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add]
  norm_num

/-- The printed passage from `(v/2) . (N_z/4)` to `(v/8) . N_z`. -/
theorem p1211_quarter_shift (u n : ℝ) : u / 2 * (n / 4) = u / 8 * n := by
  rw [div_mul_div_comm, div_mul_eq_mul_div]
  norm_num

/-- **(12.20).**  "the contribution of these steps to `#{4}` is at most
`2|H| + 8(Gamma + 1) sum_{l' > l1} R_l' < C2* (C6*)^{-1} . R_l1`."

`hH` is Reduction 1's `|H| <= (C12*)^{-1} rho`, `hS` is the tail bound of
`p1211_tail_sum_le` coming from (12.15), and `hconstFour` is the purely
numerical comparison the paper leaves to its constant hierarchy. -/
theorem p1211_1220 (K : P1211Constants) (Hcard S L : ℕ) (rho Rl1 : ℝ)
    (hH : (Hcard : ℝ) ≤ K.cTwelve⁻¹ * rho)
    (hS : (S : ℝ) ≤ (L : ℝ) * (K.cSix⁻¹ * Rl1))
    (hconstFour : 2 * (K.cTwelve⁻¹ * rho) +
        8 * ((K.gamma : ℝ) + 1) * ((L : ℝ) * (K.cSix⁻¹ * Rl1)) <
      K.cTwo * (K.cSix⁻¹ * Rl1)) :
    2 * (Hcard : ℝ) + 8 * ((K.gamma : ℝ) + 1) * (S : ℝ) <
      K.cTwo * (K.cSix⁻¹ * Rl1) := by
  have hcoef : (0 : ℝ) ≤ 8 * ((K.gamma : ℝ) + 1) := by positivity
  have hterm := mul_le_mul_of_nonneg_left hS hcoef
  have hHterm : 2 * (Hcard : ℝ) ≤ 2 * (K.cTwelve⁻¹ * rho) :=
    mul_le_mul_of_nonneg_left hH (by norm_num)
  exact lt_of_le_of_lt (add_le_add hHterm hterm) hconstFour

/-- **The printed splitting `Y = YU u YD`.**

"Let `z+` be the lowest thin layer above `z`, then define `Y` to be the union
of all components of `M~_[(l1,0):z+]` that contains some `X_j`, and write it
as `Y = YU u YD`, where `YU = Y n M~_z+` and `YD = Y n M~_[(l1,0):z]`."

The hypothesis `hsplit` is the printed fact that `z+` is the lowest thin layer
above `z`, so that the refined range `M~_[(l1,0):z+]` is the union of the thin
layer `M~_z+` with the refined range `M~_[(l1,0):z]`. -/
theorem p1211_markedUnion_split {data : LayerData M} (Rf : data.Refinement)
    (A : Finset M.Atom) {J : Type*} (X : J → Finset M.Atom)
    (zetaBot zeta zetaPlus : ThinLayer data.bounds)
    (hsplit : A =
      Rf.atomsAtThin zetaPlus ∪ Rf.atomsThinIcc zetaBot zeta) :
    p1211MarkedUnion M A X =
      p1211MarkedUnion M A X ∩ Rf.atomsAtThin zetaPlus ∪
        p1211MarkedUnion M A X ∩ Rf.atomsThinIcc zetaBot zeta := by
  rw [← Finset.inter_union_distrib_left, ← hsplit,
    Finset.inter_eq_left.mpr (M.p1211_markedUnion_subset A X)]

/-- **(12.21).**  "Finally we cut `Y` into elementary molecules using UP, and
by Proposition 12.10, for the contribution of the cuttings involving `Y`, we
have `#{33A} >= N_z / 4`, `#{4} <= N_{z+}`."

Proposition 12.10 itself is the named hypothesis `hprop1210`: it is a separate
published proposition, and its two printed hypotheses are supplied to it here
as `hforest` (verified by `p1211_yUp_isForest`) and `hparent` (verified by
`p1211_yDown_not_parent_yUp`).  Its two printed conclusions are then combined
with (12.19), namely `p1211_comp_le` and `p1211_cyc_ge`, to give the two
printed bounds of (12.21).

The formalization of Proposition 12.10 in
`Boltzmann/Molecule/Cutting/Proposition1210.lean` cannot be substituted for
`hprop1210`: its own `p1210_conclusion` assumes both of the two clauses at
issue, and it states them for a full molecule whose atoms are all of
`M.atomFinset`, not for the subset `Y` to which Proposition 12.11 applies
them.  The module header lists the three obstructions in detail. -/
theorem p1211_1221 (M : RawIncidence) (hbond : M.BondOrientationWellFormed)
    (A B YU : Finset M.Atom) {J : Type*} (X : J → Finset M.Atom)
    (hBA : B ⊆ A) (hXcyclic : ∀ j : J, M.IsCyclic hbond (X j))
    (hsplit : p1211MarkedUnion M A X = YU ∪ p1211MarkedUnion M A X ∩ B)
    (fourCount thirtyThreeA : ℝ)
    (hforest : M.IsForestIn hbond YU)
    (hparent : ∀ a ∈ p1211MarkedUnion M A X ∩ B, ∀ b ∈ YU, ¬ M.Parent a b)
    (hprop1210 : M.IsForestIn hbond YU →
      (∀ a ∈ p1211MarkedUnion M A X ∩ B, ∀ b ∈ YU, ¬ M.Parent a b) →
      fourCount ≤
          (M.bondComponentNumber (YU ∪ p1211MarkedUnion M A X ∩ B) : ℝ) ∧
        (p1211CyclicComponentNumber M hbond
            (p1211MarkedUnion M A X ∩ B) : ℝ) / 4 ≤ thirtyThreeA) :
    fourCount ≤ (p1211ComponentNumber M A X : ℝ) ∧
      (p1211ComponentNumber M B X : ℝ) / 4 ≤ thirtyThreeA := by
  obtain ⟨hfour, hthree⟩ := hprop1210 hforest hparent
  rw [← hsplit] at hfour
  refine ⟨le_trans hfour ?_, le_trans ?_ hthree⟩
  · exact_mod_cast M.p1211_comp_le A X
  · have hcast : (p1211ComponentNumber M B X : ℝ) ≤
        (p1211CyclicComponentNumber M hbond
          (p1211MarkedUnion M A X ∩ B) : ℝ) := by
      exact_mod_cast M.p1211_cyc_ge hbond A B X hBA hXcyclic
    gcongr

/-- **(12.22), first link.**
`(v/2) . #good - d . #{4} >= (v/8) . N_z - d . (N_{z+} + C2*(C6*)^{-1} R_l1)`,
from the two bounds of (12.21) and (12.20). -/
theorem p1211_1222_first (K : P1211Constants) (good four Nzeta Z : ℝ)
    (hgood : Nzeta / 4 ≤ good) (hfour : four ≤ Z) :
    K.upsilon / 8 * Nzeta - K.dConst * Z ≤
      K.upsilon / 2 * good - K.dConst * four := by
  have hup : (0 : ℝ) ≤ K.upsilon / 2 :=
    div_nonneg K.upsilon_nonneg (by norm_num)
  have hleft : K.upsilon / 8 * Nzeta ≤ K.upsilon / 2 * good := by
    rw [← p1211_quarter_shift K.upsilon Nzeta]
    exact mul_le_mul_of_nonneg_left hgood hup
  have hright : K.dConst * four ≤ K.dConst * Z :=
    mul_le_mul_of_nonneg_left hfour K.dConst_nonneg
  calc K.upsilon / 8 * Nzeta - K.dConst * Z
      ≤ K.upsilon / 2 * good - K.dConst * Z := sub_le_sub_right hleft _
    _ ≤ K.upsilon / 2 * good - K.dConst * four := sub_le_sub_left hright _

/-- **(12.22), second link.**
`(v/8) . N_z - d . (N_{z+} + C2*(C6*)^{-1} R_l1) >= (v/16) . N_z`.

`hNplus` is (12.18) at the thin layer `z+`, `hNzetaGe` is (12.18) at `z`, and
`hconstA` and `hconstB` are the two purely numerical comparisons the paper
leaves to its constant hierarchy. -/
theorem p1211_1222_second (K : P1211Constants) (Nzeta NzetaPlus Rl1 : ℝ)
    (m : ℕ) (hNzeta : 0 ≤ Nzeta) (hRl1 : 0 ≤ Rl1)
    (hNplus : NzetaPlus ≤ K.cFive⁻¹ * Nzeta)
    (hNzetaGe : K.cFive⁻¹ ^ m * Rl1 ≤ Nzeta)
    (hconstA : K.dConst * K.cFive⁻¹ ≤ K.upsilon / 32)
    (hconstB : K.dConst * (K.cTwo * K.cSix⁻¹) ≤
      K.upsilon / 32 * K.cFive⁻¹ ^ m) :
    K.upsilon / 16 * Nzeta ≤
      K.upsilon / 8 * Nzeta -
        K.dConst * (NzetaPlus + K.cTwo * (K.cSix⁻¹ * Rl1)) := by
  have hupThirty : (0 : ℝ) ≤ K.upsilon / 32 :=
    div_nonneg K.upsilon_nonneg (by norm_num)
  have hterm1 : K.dConst * NzetaPlus ≤ K.upsilon / 32 * Nzeta := by
    calc K.dConst * NzetaPlus
        ≤ K.dConst * (K.cFive⁻¹ * Nzeta) :=
          mul_le_mul_of_nonneg_left hNplus K.dConst_nonneg
      _ = K.dConst * K.cFive⁻¹ * Nzeta := by rw [mul_assoc]
      _ ≤ K.upsilon / 32 * Nzeta :=
          mul_le_mul_of_nonneg_right hconstA hNzeta
  have hterm2 : K.dConst * (K.cTwo * (K.cSix⁻¹ * Rl1)) ≤
      K.upsilon / 32 * Nzeta := by
    calc K.dConst * (K.cTwo * (K.cSix⁻¹ * Rl1))
        = K.dConst * (K.cTwo * K.cSix⁻¹) * Rl1 := by
          rw [mul_assoc, mul_assoc]
      _ ≤ K.upsilon / 32 * K.cFive⁻¹ ^ m * Rl1 :=
          mul_le_mul_of_nonneg_right hconstB hRl1
      _ = K.upsilon / 32 * (K.cFive⁻¹ ^ m * Rl1) := mul_assoc _ _ _
      _ ≤ K.upsilon / 32 * Nzeta :=
          mul_le_mul_of_nonneg_left hNzetaGe hupThirty
  have hsum : K.dConst * (NzetaPlus + K.cTwo * (K.cSix⁻¹ * Rl1)) ≤
      K.upsilon / 16 * Nzeta := by
    rw [mul_add]
    calc K.dConst * NzetaPlus + K.dConst * (K.cTwo * (K.cSix⁻¹ * Rl1))
        ≤ K.upsilon / 32 * Nzeta + K.upsilon / 32 * Nzeta :=
          add_le_add hterm1 hterm2
      _ = K.upsilon / 16 * Nzeta := by
          rw [← add_mul, p1211_half_thirtyTwo]
  refine le_sub_iff_add_le.mpr ?_
  calc K.upsilon / 16 * Nzeta +
        K.dConst * (NzetaPlus + K.cTwo * (K.cSix⁻¹ * Rl1))
      ≤ K.upsilon / 16 * Nzeta + K.upsilon / 16 * Nzeta :=
        add_le_add (le_refl (K.upsilon / 16 * Nzeta)) hsum
    _ = K.upsilon / 8 * Nzeta := by
        rw [← add_mul, p1211_half_sixteen]

/-- **(12.22), third link.**  `(v/16) . N_z >= (C10*)^{-2} . rho`.

`hNzetaGe` is (12.18) at `z`, `hRl1Ge` is (12.15)'s first inequality, and
`hconstBottom` is the purely numerical comparison the paper leaves to its
constant hierarchy. -/
theorem p1211_1222_third (K : P1211Constants) (Nzeta Rl1 rho : ℝ) (m l1 : ℕ)
    (hrho : 0 ≤ rho)
    (hNzetaGe : K.cFive⁻¹ ^ m * Rl1 ≤ Nzeta)
    (hRl1Ge : K.cSix⁻¹ ^ l1 * (K.cTen⁻¹ * rho) ≤ Rl1)
    (hconstBottom : K.cTen⁻¹ * K.cTen⁻¹ ≤
      K.upsilon / 16 * (K.cFive⁻¹ ^ m * (K.cSix⁻¹ ^ l1 * K.cTen⁻¹))) :
    K.cTen⁻¹ * K.cTen⁻¹ * rho ≤ K.upsilon / 16 * Nzeta := by
  have hupSixteen : (0 : ℝ) ≤ K.upsilon / 16 :=
    div_nonneg K.upsilon_nonneg (by norm_num)
  have hfive : (0 : ℝ) ≤ K.cFive⁻¹ ^ m :=
    pow_nonneg (p1211_cFive_inv_nonneg K) m
  calc K.cTen⁻¹ * K.cTen⁻¹ * rho
      ≤ K.upsilon / 16 *
          (K.cFive⁻¹ ^ m * (K.cSix⁻¹ ^ l1 * K.cTen⁻¹)) * rho :=
        mul_le_mul_of_nonneg_right hconstBottom hrho
    _ = K.upsilon / 16 *
          (K.cFive⁻¹ ^ m * (K.cSix⁻¹ ^ l1 * (K.cTen⁻¹ * rho))) := by
        rw [mul_assoc, mul_assoc, mul_assoc]
    _ ≤ K.upsilon / 16 * (K.cFive⁻¹ ^ m * Rl1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hRl1Ge hfive) hupSixteen
    _ ≤ K.upsilon / 16 * Nzeta :=
        mul_le_mul_of_nonneg_left hNzetaGe hupSixteen

/-- **(12.22), the printed chain.**

> "`(v/2) . (#good) - d . (#{4}) >= (v/8) . N_z
>    - d . (N_{z+} + C2* (C6*)^{-1} . R_l1) >= (v/16) . N_z
>    >= (C10*)^{-2} . rho`."

All three links at once, in the printed order. -/
theorem p1211_1222 (K : P1211Constants)
    (good four Nzeta NzetaPlus Rl1 rho : ℝ) (m l1 : ℕ)
    (hNzeta : 0 ≤ Nzeta) (hRl1 : 0 ≤ Rl1) (hrho : 0 ≤ rho)
    (hgood : Nzeta / 4 ≤ good)
    (hfour : four ≤ NzetaPlus + K.cTwo * (K.cSix⁻¹ * Rl1))
    (hNplus : NzetaPlus ≤ K.cFive⁻¹ * Nzeta)
    (hNzetaGe : K.cFive⁻¹ ^ m * Rl1 ≤ Nzeta)
    (hRl1Ge : K.cSix⁻¹ ^ l1 * (K.cTen⁻¹ * rho) ≤ Rl1)
    (hconstA : K.dConst * K.cFive⁻¹ ≤ K.upsilon / 32)
    (hconstB : K.dConst * (K.cTwo * K.cSix⁻¹) ≤
      K.upsilon / 32 * K.cFive⁻¹ ^ m)
    (hconstBottom : K.cTen⁻¹ * K.cTen⁻¹ ≤
      K.upsilon / 16 * (K.cFive⁻¹ ^ m * (K.cSix⁻¹ ^ l1 * K.cTen⁻¹))) :
    K.upsilon / 8 * Nzeta -
          K.dConst * (NzetaPlus + K.cTwo * (K.cSix⁻¹ * Rl1)) ≤
        K.upsilon / 2 * good - K.dConst * four ∧
      K.upsilon / 16 * Nzeta ≤
          K.upsilon / 8 * Nzeta -
            K.dConst * (NzetaPlus + K.cTwo * (K.cSix⁻¹ * Rl1)) ∧
        K.cTen⁻¹ * K.cTen⁻¹ * rho ≤ K.upsilon / 16 * Nzeta :=
  ⟨p1211_1222_first K good four Nzeta
      (NzetaPlus + K.cTwo * (K.cSix⁻¹ * Rl1)) hgood hfour,
    p1211_1222_second K Nzeta NzetaPlus Rl1 m hNzeta hRl1 hNplus hNzetaGe
      hconstA hconstB,
    p1211_1222_third K Nzeta Rl1 rho m l1 hrho hNzetaGe hRl1Ge hconstBottom⟩

/-- **(12.14), the goal of Proposition 12.11**, as (12.22) delivers it:
`(v/2) . #good - d . #{4} >= (C10*)^{-2} . rho`. -/
theorem p1211_1214 (K : P1211Constants)
    (good four Nzeta NzetaPlus Rl1 rho : ℝ) (m l1 : ℕ)
    (hNzeta : 0 ≤ Nzeta) (hRl1 : 0 ≤ Rl1) (hrho : 0 ≤ rho)
    (hgood : Nzeta / 4 ≤ good)
    (hfour : four ≤ NzetaPlus + K.cTwo * (K.cSix⁻¹ * Rl1))
    (hNplus : NzetaPlus ≤ K.cFive⁻¹ * Nzeta)
    (hNzetaGe : K.cFive⁻¹ ^ m * Rl1 ≤ Nzeta)
    (hRl1Ge : K.cSix⁻¹ ^ l1 * (K.cTen⁻¹ * rho) ≤ Rl1)
    (hconstA : K.dConst * K.cFive⁻¹ ≤ K.upsilon / 32)
    (hconstB : K.dConst * (K.cTwo * K.cSix⁻¹) ≤
      K.upsilon / 32 * K.cFive⁻¹ ^ m)
    (hconstBottom : K.cTen⁻¹ * K.cTen⁻¹ ≤
      K.upsilon / 16 * (K.cFive⁻¹ ^ m * (K.cSix⁻¹ ^ l1 * K.cTen⁻¹))) :
    K.cTen⁻¹ * K.cTen⁻¹ * rho ≤ K.upsilon / 2 * good - K.dConst * four := by
  obtain ⟨hone, htwo, hthree⟩ :=
    p1211_1222 K good four Nzeta NzetaPlus Rl1 rho m l1 hNzeta hRl1 hrho
      hgood hfour hNplus hNzetaGe hRl1Ge hconstA hconstB hconstBottom
  exact le_trans hthree (le_trans htwo hone)

/-! ## The printed statements at the refined ranges of Proposition 12.11 -/

/-- **(12.16) at the refined ranges of Proposition 12.11.**
`N_z` is `p1211ComponentNumber` taken at the refined range
`M~_[(l1,0):z]` of Definition 12.8. -/
noncomputable def p1211NThin {data : LayerData M} (Rf : data.Refinement)
    (zetaBot zeta : ThinLayer data.bounds) {J : Type*}
    (X : J → Finset M.Atom) : ℕ :=
  p1211ComponentNumber M (Rf.atomsThinIcc zetaBot zeta) X

/-- `N_z` at the refined range is the component count of (12.16). -/
theorem p1211_NThin_eq {data : LayerData M} (Rf : data.Refinement)
    (zetaBot zeta : ThinLayer data.bounds) {J : Type*}
    (X : J → Finset M.Atom) :
    p1211NThin Rf zetaBot zeta X =
      p1211ComponentNumber M (Rf.atomsThinIcc zetaBot zeta) X := rfl

/-- **(12.17) in full.**

`N_z <= |H| + (2 Gamma + 4) sum_{l' > l1} R_l' < C2* (C6*)^{-1} . R_l1` for
`z` the highest thin layer of `M`: the (PL) ascent bound of
`p1211_thinTop_le` followed by the numerical comparison of
`p1211_thinTop_lt`. -/
theorem p1211_1217 (M : RawIncidence) (A : Finset M.Atom)
    {J : Type*} (X : J → Finset M.Atom) (K : P1211Constants)
    (l1 ellHi : ℕ) (Rl : ℕ → ℕ) (H : Finset M.Line)
    (D : PLAscentData M.Line ellHi)
    (Good : M.BondComponent A → Prop) (f : M.BondComponent A → M.Line)
    (rho Rl1 : ℝ) (hl1 : l1 ≤ ellHi)
    (hmem : ∀ c, Good c → f c ∈ D.tgt l1)
    (hinj : ∀ c₁ c₂, Good c₁ → Good c₂ → f c₁ = f c₂ → c₁ = c₂)
    (htop : D.tgt ellHi = H)
    (hexc : ∀ j, (D.exc j).card ≤
      2 * Rl (j + 1) + (K.gamma + 1) * Rl (j + 1))
    (hbad : Nat.card {c : M.BondComponent A // ¬ Good c} ≤
      (K.gamma + 1) * ∑ l' ∈ Finset.Ioc l1 ellHi, Rl l')
    (hH : (H.card : ℝ) ≤ K.cTwelve⁻¹ * rho)
    (hRbound : ∀ l' ∈ Finset.Ioc l1 ellHi, (Rl l' : ℝ) ≤ K.cSix⁻¹ * Rl1)
    (hconstTwo : K.cTwelve⁻¹ * rho +
        (2 * (K.gamma : ℝ) + 4) *
          (((ellHi - l1 : ℕ) : ℝ) * (K.cSix⁻¹ * Rl1)) <
      K.cTwo * (K.cSix⁻¹ * Rl1)) :
    p1211ComponentNumber M A X ≤
        H.card + (2 * K.gamma + 4) * ∑ l' ∈ Finset.Ioc l1 ellHi, Rl l' ∧
      (p1211ComponentNumber M A X : ℝ) < K.cTwo * (K.cSix⁻¹ * Rl1) := by
  have hnat := M.p1211_thinTop_le A X K.gamma l1 ellHi Rl H D Good f hl1 hmem
    hinj htop hexc hbad
  refine ⟨hnat, ?_⟩
  have hreal : (p1211ComponentNumber M A X : ℝ) ≤
      (H.card : ℝ) + (2 * (K.gamma : ℝ) + 4) *
        ((∑ l' ∈ Finset.Ioc l1 ellHi, Rl l' : ℕ) : ℝ) := by
    exact_mod_cast hnat
  refine lt_of_le_of_lt hreal ?_
  exact p1211_thinTop_lt K H.card (∑ l' ∈ Finset.Ioc l1 ellHi, Rl l')
    (ellHi - l1) rho Rl1 hH (p1211_tail_sum_le K Rl l1 ellHi Rl1 hRbound)
    hconstTwo

/-- **(12.19) in full, together with the two hypotheses of Proposition
12.10.**

For `Y` the union of the components of `M~_[(l1,0):z+]` containing some
`X_j`, `YU = Y n M~_z+` and `YD = Y n M~_[(l1,0):z]`, the four printed facts
are: `YU` is a forest, no atom of `YD` is a parent of an atom of `YU`,
`#comp(Y) <= N_{z+}` and `#cyc.comp(YD) >= N_z`. -/
theorem p1211_1219 {data : LayerData M} (Rf : data.Refinement)
    (hbond : M.BondOrientationWellFormed) (gamma : ℕ)
    (hwf : Rf.WellFormed hbond gamma) (hmonoL : data.ParentLayersMonotone)
    {J : Type*} (X : J → Finset M.Atom)
    (hXcyclic : ∀ j : J, M.IsCyclic hbond (X j))
    (zetaBot zeta zetaPlus : ThinLayer data.bounds)
    (hlt : zeta.Lt zetaPlus) :
    M.IsForestIn hbond
        (p1211MarkedUnion M (Rf.atomsThinIcc zetaBot zetaPlus) X ∩
          Rf.atomsAtThin zetaPlus) ∧
      (∀ a ∈ p1211MarkedUnion M (Rf.atomsThinIcc zetaBot zetaPlus) X ∩
          Rf.atomsThinIcc zetaBot zeta,
        ∀ b ∈ p1211MarkedUnion M (Rf.atomsThinIcc zetaBot zetaPlus) X ∩
          Rf.atomsAtThin zetaPlus, ¬ M.Parent a b) ∧
      M.bondComponentNumber
          (p1211MarkedUnion M (Rf.atomsThinIcc zetaBot zetaPlus) X) ≤
        p1211NThin Rf zetaBot zetaPlus X ∧
      p1211NThin Rf zetaBot zeta X ≤
        p1211CyclicComponentNumber M hbond
          (p1211MarkedUnion M (Rf.atomsThinIcc zetaBot zetaPlus) X ∩
            Rf.atomsThinIcc zetaBot zeta) := by
  have hsub : Rf.atomsThinIcc zetaBot zeta ⊆
      Rf.atomsThinIcc zetaBot zetaPlus :=
    Rf.atomsThinIcc_subset_atomsThinIcc (ThinLayer.le_refl zetaBot)
      (ThinLayer.le_of_lt hlt)
  exact ⟨p1211_yUp_isForest Rf hbond gamma hwf
      (p1211MarkedUnion M (Rf.atomsThinIcc zetaBot zetaPlus) X) zetaPlus,
    p1211_yDown_not_parent_yUp Rf hbond gamma hwf hmonoL
      (p1211MarkedUnion M (Rf.atomsThinIcc zetaBot zetaPlus) X) zetaBot zeta
      zetaPlus hlt,
    M.p1211_comp_le (Rf.atomsThinIcc zetaBot zetaPlus) X,
    M.p1211_cyc_ge hbond (Rf.atomsThinIcc zetaBot zetaPlus)
      (Rf.atomsThinIcc zetaBot zeta) X hsub hXcyclic⟩

end RawIncidence

end Boltzmann.Molecule
