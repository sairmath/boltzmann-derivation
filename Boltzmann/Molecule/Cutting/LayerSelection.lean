module

public import Boltzmann.Molecule.Connections
public import Boltzmann.Molecule.Cutting.RefinedLayers

/-!
# Section 12.4: layer selection (Definition 12.12 and Proposition 12.13)

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), printed pages 142-146.

## The text of Section 12.4, printed page 142, verbatim

> "12.4. Layer selection and weak degeneracies.  From now on we will focus on
> proving (12.11) under the assumptions in Reduction 1.  The goal of this
> subsection is to reduce this result to Proposition 12.18 (and prove
> Proposition 12.17 which contains the simple cases of initial cumulant and
> weak degeneracies), by applying the procedure of layer selection (discussed
> in Section 11.6).
>    The full layer selection process, defined in Definition 12.12 below, is
> essentially the same as the toy version in Definition 11.23 in Section 11.
> The only difference is that we need to perform layer refining for layers
> `M_l'` (`l' <= l1`), which leads to an extra step of picking a thin layer
> `zU` within layer `M_l1`, see Definition 12.12 (2).  The rest is the same as
> in Definition 11.23, except that `v*_z` in Definition 12.12 (2) is defined
> for thin layers instead of layers, and the `zD` we pick is also a thin layer
> (following the same rule as in Definition 11.23)."

## Definition 12.12, printed pages 142-143, verbatim

> "**Definition 12.12 (Layer selection).**  Let `M` be a molecule as in
> Proposition 10.4.  Assume that `|H| <= (C12*)^{-1} rho` and
> `R <= (C10*)^{-1} rho` as in Reduction 1.  Then we will perform the following
> steps to determine the values of two thin layers `zU` and `zD` (in one case
> it is possible that `zD` is absent and we only determine `zU`), see Figure
> 51.  Recall that `r(M_l) = H` and `r(M_0) = H0`, and that we denote
> `s_l = |r(M_l')|`.
>   (1) Choose `1 <= l1 <= l` such that
>
>         s_{l1-1} >= (C7*)^{-(l1-1)} . rho ;
>         s_{l'} < (C7*)^{-l'} . rho <= (C7*)^{-1} . s_{l1-1},
>                                              for all l1 <= l' <= l,   (12.23)
>
>       and refine layer `M_l1` as in Definition 12.8.  Define also
>       `s_{l1-1} := rho'`.
>   (2) After refining, consider all particle lines `p` in `r(M_{l1-1})` (there
>       are `rho'` of them), for any `0 <= g <= Gamma + 1`, define `u*_g` to be
>       the number of these `rho'` particle lines that do not contain any atom
>       in `M~_(l1,k)` for any `k <= g` (denote `u*_{-1} := s_{l1-1}`).  Then
>       choose `0 <= g <= Gamma + 1` such that
>
>         u*_{g-1} >= (C6*)^{-g} . rho' ,
>         u*_g < (C6*)^{-g-1} . rho' <= (C6*)^{-1} . u*_{g-1}.   (12.24)
>
>       Fix the thin layer `zU := (l1, g)`.  Define also
>       `u*_{g-1} - u*_g := rho''`.  If `l1 = 1`, then we stop the process with
>       `zD` absent.
>   (3) If `l1 > 1`, refine the layers `M_l'` for all `l' <= l1 - 1`, and
>       consider all the particle lines `p` in `r(M_{l1-1})` that does not
>       contain any atom in `M~_(l1,k)` for any `k <= g - 1` but does contain
>       an atom in `M~_(l1,g)`; there are `rho''` of them, and define the set
>       of them to be `S`.  Let `z0` be the highest thin layer below `zU`.  For
>       each thin layer `z <= z0`, define `v*_z` to be the number of particle
>       lines in `S` that are either connected to a cycle via `M~_[z:z0]`, or
>       are connected to another particle line `p'` in `r(M_{l1-1})` via
>       `M~_[z:z0]` (this `p'` need not be in `S`).  Now, if for the lowest
>       thin layer `(1,0)` we have `v*_(1,0) <= (C5*)^{-1} . rho''`, then stop
>       the process with `zD` absent; otherwise choose a thin layer `z = zD`
>       such that
>
>         v*_{zD} >= (C5*)^{-n(zD)} . rho'' ,
>         v*_z < (C5*)^{-n(z)} . rho'' <= (C5*)^{-1} . v*_{zD},
>                                              for all zD < z <= z0,     (12.25)
>
>       where `n(z)` is the number of thin layers below or equal to `z`.
>       Define also `v*_{zD} := rho'''`.  In the case when `zD` is absent, we
>       also define `rho''' := rho''`."

## Figure 51, printed page 143, verbatim

> "Figure 51.  The full layer selection algorithm (Definition 12.12).
> Compared to the toy case (Definition 11.23, Figure 40), we have an extra step
> of layer refining and selecting `zU`.  Here the blue particle lines are in
> `r(M_{l1-1})`, but we only care for those in `S` (i.e. those that have atoms
> in the thin layer `M~_zU` but not in lower thin layers within `M_l1`).
>     Another difference is that there are exceptional components in
> `M~_(zD:zU)` (the red ones, compared to the green ones in `Y`) that contain
> cycles, or intersect a particle line not in `S`, or intersect two particle
> lines in `S`.  These will be cut in Definition 12.14, Option 1 below."

## The paragraph introducing Proposition 12.13, printed page 143, verbatim

> "In Proposition 12.13 below we state and prove several properties of layer
> selection.  That this process is well-defined is proved in the same way as in
> Proposition 11.24 (except for the extra step in Definition 12.12 (2)).
> Additionally, this proposition contains the upper bound on the number of
> components of various subsets of `M`, which will be used to bound `#{4}` for
> the cutting procedures defined in Definition 12.14, see Proposition 12.15
> (1); most important among them is the set `M~_(zD:zU) \ Y`, which precisely
> contains the exceptional components as in Definition 11.23.  The proof of
> these upper bounds follows from repeating the post-refining (PL) argument
> using Proposition 12.9, similar to the proof of (12.17) in Proposition
> 12.11."

## Proposition 12.13, printed pages 143-144, verbatim

> "**Proposition 12.13.**  The construction process in Definition 12.12 is
> well-defined.  Moreover, in Definition 12.12, consider all the connected
> components of `M~_(zD:zU)` (or `M~_<zU` if `zD` is absent) that (i) intersect
> exactly one particle line in `S` (as defined in Definition 12.12 (3)), and
> (ii) does not intersect any other particle line in `r(M_{l1-1})`, and (iii)
> does not contain a cycle.  Denote the union of these components by `Y`.
> Then, each of the following quantities is bounded by `10(C5*)^{-1} . rho'''`:
>   (1) The number of components of `M`, `M~_>zU`, `M~_>zD`, `M~_zU`, and
>       `M~_[zD:zU]` and `M~_(zD:zU]`;
>   (2) The number of components of `M~_zD` that are not connected to
>       `M~_zU` union `M~_(zD:zU)` by a bond.
>   (3) The number of components of `M~_(zD:zU) \ Y`;"

## The well-definedness half of the proof, printed page 144, verbatim

> "Proof.  Recall from (7.1) that `rho = R + sum over l' >= 0 of s_l'`; since
> `R <= (C10*)^{-1} rho`, there exists at least one `l'` (including 0) such
> that `s_l' >= (C7*)^{-l'} . rho`.  Using also that `s_l = |H| <=
> (C12*)^{-1} rho`, we must have `l' < l`, and may then define the largest such
> `l'` to be `l1 - 1` in Definition 12.12 (1), so (12.23) holds.
>    Next, consider `u*_g` defined in Definition 12.12 (2); by Proposition 12.9
> (7) we know the number of particle lines in `r(M_{l1-1})` that do not contain
> any atom in `M~_(l1,k)` for any `k`, is bounded by
>
>      u*_{Gamma+1} <= 2 R_l1 + s_l1
>          < 2 (C10*)^{-1} (C7*)^L + (C7*)^{-1} . rho' < (C6*)^{-10 Gamma} rho'
>
> using (12.23).  Since also `u*_{-1} = rho'`, we know that there exists a
> largest value `g - 1` satisfying `u*_{g-1} >= (C6*)^{-g} . rho'` in
> Definition 12.12 (2), so (12.24) holds.
>    Next, if `l1 > 1`, consider `v*_z` defined in Definition 12.12 (3).  Let
> `z1` be the highest thin layer within `M_{l1-1}`.  For the lowest thin layer
> above `z1` (which is `(l1, 0)`) we obviously have `v*_(l1,0) = 0` (by
> definition of `S`, these particle lines do not intersect any thin layer
> between `(l1, 0)` and `z0`); now if `v*_(1,0) >= (C5*)^{-1} . rho''`, we know
> that there exists a largest value `zD` satisfying
> `v*_{zD} >= (C5*)^{-n(zD)} . rho''` in Definition 12.12 (3), so (12.25)
> holds.  This shows that the thin layers `zU` and `zD` are well defined and
> `zD <= z1`."

## Footnote 15, printed page 148, verbatim

> "15 This is because, each component of `Y` contains an atom in a particle
> line in `S` (this atom must belong to some layer `M_l'` (`l' <= l1 - 1`) by
> definition of `S`).  If it is connected to `M~_zU` contained in `M_l1` by a
> bond, then there must exist such a bond connecting an atom in `M_l'`
> (`l' <= l1 - 1`) to an atom in `M_l1`; by Proposition 10.4 (5) this particle
> line must belong to `p(M_l1) intersect p(M_{l1-1}) = r(M_{l1-1})`, so by
> definition of `Y` in Proposition 12.13, this particle line (and this bond)
> must be unique."

## What this file contains

*Definition 12.12* is built as an actual two-stage structure, not as an
existence statement: `Definition1212Upper` carries clauses (1) and (2) with
(12.23) and (12.24) as fields, and `Definition1212` adds clause (3) with the
two stopping rules and (12.25) as fields.  The auxiliary quantities the printed
definition names are separate definitions: `layerSelectionRho` is `rho` of
(7.1), `layerSelectionUShift` is `u*`, `definition1212LineSet` is `S`,
`definition1212VStar` is `v*`, `layerSelectionThinCount` is `n(.)`, and
`layerSelectionZetaZero` is `z0`.  The five printed constants are named real
parameters in `LayerSelectionConstants`, and Reduction 1's two printed
hypotheses are `LayerSelectionReduction`.

*Proposition 12.13.*  The well-definedness half is proved, in the exact form
the printed proof uses: each of the three choices is the largest element of an
explicit candidate set, and the third inequality in each of (12.23), (12.24)
and (12.25) is derived from the first (`definition1212_crossing_chain`,
`definition1212_u_chain`, `definition1212_v_chain`).  For clause (2) of the
definition the candidate set is proved nonempty outright, since
`u*_{-1} = rho'`.  For clauses (1) and (3) the nonemptiness input is a
hypothesis, since the printed proof gets it from (7.1) and from Proposition
10.4(9), which are not available here.  The set `Y` of Proposition 12.13 is
defined (`proposition1213Y`), and the three component bounds are stated as the
predicate `Proposition1213Bounds`.

## What is NOT formalized here

* The component bounds of Proposition 12.13(1)-(3) are only STATED, as fields
  of `Proposition1213Bounds`; they are not proved.  Their printed proof is the
  post-refining (PL) argument and uses Proposition 12.9(3), (6), (7),
  Proposition 10.4(5), (7) and Remark 10.5, none of which is available in this
  development (see the "what is not formalized" note of `RefinedLayers`).
* The printed claim that a layer with `s_l' >= (C7*)^{-l'} . rho` exists is not
  proved; it is the hypothesis `hnonempty` of
  `definition1212_exists_layerBelow`.  The printed derivation from (7.1) is an
  accounting argument over all layers whose constant bookkeeping the paper does
  not spell out.
* The printed bound `u*_{Gamma+1} <= 2 R_l1 + s_l1` is not proved; it is the
  hypothesis `htop` of `definition1212_exists_thinIndex`, since it rests on
  Proposition 12.9(7).
* The printed claim `v*_(l1,0) = 0`, and the identification of `z1` as the
  highest thin layer within `M_{l1-1}`, are not formalized: they are remarks
  about the shape of `S` used only to locate `zD`, not inputs to (12.25).
* The refining operation itself is not run; `Definition 12.12(1)` and `(3)`
  say "refine layer `M_l1`" and "refine the layers `M_l'` for `l' <= l1 - 1`",
  and the refinement is taken here as the given datum `Rf : data.Refinement`
  of Definition 12.8, exactly as in `RefinedLayers`.
* Definition 12.14 and Proposition 12.15 (printed pages 145-146) are not
  formalized here; this file stops at Proposition 12.13, and Footnote 15 is
  quoted above because it is the uniqueness statement about `Y` that
  Proposition 12.13's definition of `Y` supplies.
* Definition 7.1 sets `s_0 := |H_0|` for the initial cumulant set, while
  `layerSelectionRho` reads every `s_l'` as `|r(M_l')|`; Definition 12.12 makes
  exactly that identification when it recalls `r(M_0) = H_0`.  Definition 7.1
  also sums `R_l'` only over `l' >= 1`, while `layerSelectionRho` sums it over
  every physical layer of `LayerBounds`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Decidability of line incidence

Both `AtomOnLine` and `LineIntersectsAtomSet` quantify over finite identity
types with decidable equality, so the finsets below need no choice. -/

/-- Incidence of an atom to a particle line is decidable. -/
instance layerSelectionDecidableAtomOnLine (atom : M.Atom) (line : M.Line) :
    Decidable (M.AtomOnLine atom line) :=
  inferInstanceAs (Decidable (∃ port : M.Port,
    M.portAtom port = atom ∧ M.lineOfEdge (M.portEdge port) = line))

/-- Definition 3.19's incidence of a particle line to an atom set is
decidable. -/
instance layerSelectionDecidableLineIntersects (A : Finset M.Atom)
    (line : M.Line) : Decidable (M.LineIntersectsAtomSet A line) :=
  inferInstanceAs
    (Decidable (∃ atom : M.Atom, atom ∈ A ∧ M.AtomOnLine atom line))

/-! ## Definition 7.1: the parameters `s_l'`, `R_l'`, `R` and `rho` -/

/-- Definition 7.1's `s_l' := |r(M_l')|`, the number of particle lines
crossing into layer `l'`. -/
def layerSelectionCrossingCount (data : LayerData M)
    (layer : AtomLayer data.bounds) : ℕ :=
  (data.linesCrossingAt layer).card

/-- Definition 7.1's `R_l' := rho(M_l')`, the circuit rank of one layer, read
through Remark 3.14's nonnegativity. -/
noncomputable def layerSelectionLayerRecollisions (data : LayerData M)
    (hbond : M.BondOrientationWellFormed) (layer : AtomLayer data.bounds) :
    ℕ :=
  (M.recollisionNumber hbond (data.atomsAt layer)).toNat

/-- The total `R = sum over l' of R_l'` recalled in Proposition 12.9(8). -/
noncomputable def layerSelectionTotalRecollisions (data : LayerData M)
    (hbond : M.BondOrientationWellFormed) : ℕ :=
  ∑ layer : AtomLayer data.bounds,
    layerSelectionLayerRecollisions data hbond layer

/-- Equation (7.1)'s parameter `rho = sum of s_l' + sum of R_l'`. -/
noncomputable def layerSelectionRho (data : LayerData M)
    (hbond : M.BondOrientationWellFormed) : ℕ :=
  (∑ layer : AtomLayer data.bounds,
      layerSelectionCrossingCount data layer) +
    layerSelectionTotalRecollisions data hbond

/-- Equation (7.1) makes `R` one of the two summands of `rho`. -/
theorem layerSelectionTotalRecollisions_le_rho (data : LayerData M)
    (hbond : M.BondOrientationWellFormed) :
    layerSelectionTotalRecollisions data hbond ≤
      layerSelectionRho data hbond := by
  unfold layerSelectionRho
  omega

/-! ## The constants of Definition 12.12 and the hypotheses of Reduction 1 -/

/-- The five printed constants used by Definition 12.12.

`C5*` governs (12.25), `C6*` governs (12.24), `C7*` governs (12.23), and
`C10*` and `C12*` appear in Reduction 1's two hypotheses.  Each is a real
parameter that is at least `1`; the paper uses them only through their
reciprocals, and only ever needs them to be large. -/
structure LayerSelectionConstants where
  /-- The constant `C5*` of (12.25). -/
  cFive : ℝ
  /-- The constant `C6*` of (12.24). -/
  cSix : ℝ
  /-- The constant `C7*` of (12.23). -/
  cSeven : ℝ
  /-- The constant `C10*` of Reduction 1's bound on `R`. -/
  cTen : ℝ
  /-- The constant `C12*` of Reduction 1's bound on `|H|`. -/
  cTwelve : ℝ
  /-- `C5*` is a large constant. -/
  one_le_cFive : 1 ≤ cFive
  /-- `C6*` is a large constant. -/
  one_le_cSix : 1 ≤ cSix
  /-- `C7*` is a large constant. -/
  one_le_cSeven : 1 ≤ cSeven
  /-- `C10*` is a large constant. -/
  one_le_cTen : 1 ≤ cTen
  /-- `C12*` is a large constant. -/
  one_le_cTwelve : 1 ≤ cTwelve

namespace LayerSelectionConstants

/-- The reciprocal of a printed constant is nonnegative. -/
theorem inv_nonneg_of_one_le {C : ℝ} (hC : 1 ≤ C) : (0 : ℝ) ≤ C⁻¹ :=
  inv_nonneg.mpr (le_trans zero_le_one hC)

/-- The reciprocal of a printed constant is at most `1`. -/
theorem inv_le_one_of_one_le' {C : ℝ} (hC : 1 ≤ C) : C⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ hC

end LayerSelectionConstants

/-- Powers of the reciprocal of a printed constant decrease in the
exponent. -/
theorem layerSelection_inv_pow_le {C : ℝ} (hC : 1 ≤ C) {m n : ℕ}
    (hmn : m ≤ n) : C⁻¹ ^ n ≤ C⁻¹ ^ m :=
  pow_le_pow_of_le_one (LayerSelectionConstants.inv_nonneg_of_one_le hC)
    (LayerSelectionConstants.inv_le_one_of_one_le' hC) hmn

/-- Reduction 1, printed page 135, verbatim:

> "With Propositions 12.3 and 12.5 and Lemma 12.6 proved, from now on, we may
> always assume in Proposition 9.7 that `|H| <= (C12*)^{-1} rho` and the number
> of disjoint strongly degenerate primitive pairs is at most
> `(C12*)^{-1} rho`."

Definition 12.12 recalls the two hypotheses it uses from this reduction: the
bound on `|H| = |r(M)|` and the bound on `R`.  The bound on the number of
strongly degenerate primitive pairs is not recorded here because Definition
12.12 does not use it. -/
structure LayerSelectionReduction (data : LayerData M)
    (hbond : M.BondOrientationWellFormed) (K : LayerSelectionConstants) :
    Prop where
  /-- `|H| <= (C12*)^{-1} rho`, with `H = r(M)`. -/
  root_card_le : (data.rootLines.card : ℝ) ≤
    K.cTwelve⁻¹ * (layerSelectionRho data hbond : ℝ)
  /-- `R <= (C10*)^{-1} rho`. -/
  recollisions_le :
    (layerSelectionTotalRecollisions data hbond : ℝ) ≤
      K.cTen⁻¹ * (layerSelectionRho data hbond : ℝ)

/-! ## Definition 12.12(3): `n(z)`, the lowest thin layer, and `z0` -/

/-- The thin layers `(l', k)` that Definition 12.8 can produce, namely those
with `k <= Gamma + 1`. -/
def layerSelectionAdmissibleThin (bounds : LayerBounds) (gamma : ℕ) :
    Finset (ThinLayer bounds) :=
  (Finset.univ : Finset (AtomLayer bounds)).biUnion fun layer =>
    (Finset.range (gamma + 2)).image fun k => ThinLayer.mk layer k

@[simp] theorem layerSelection_mem_admissibleThin (bounds : LayerBounds)
    (gamma : ℕ) (zeta : ThinLayer bounds) :
    zeta ∈ layerSelectionAdmissibleThin bounds gamma ↔
      zeta.index < gamma + 2 := by
  constructor
  · intro hmem
    rw [layerSelectionAdmissibleThin, Finset.mem_biUnion] at hmem
    obtain ⟨_, _, himage⟩ := hmem
    rw [Finset.mem_image] at himage
    obtain ⟨k, hk, hEq⟩ := himage
    rw [Finset.mem_range] at hk
    rw [← hEq]
    exact hk
  · intro hindex
    rw [layerSelectionAdmissibleThin, Finset.mem_biUnion]
    refine ⟨zeta.layer, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_image]
    exact ⟨zeta.index, Finset.mem_range.mpr hindex, rfl⟩

/-- Definition 12.12(3)'s `n(z)`, "the number of thin layers below or equal to
`z`". -/
def layerSelectionThinCount (bounds : LayerBounds) (gamma : ℕ)
    (zeta : ThinLayer bounds) : ℕ :=
  ((layerSelectionAdmissibleThin bounds gamma).filter
    fun xi => xi.Le zeta).card

/-- `n(.)` is monotone for the lexicographic order of Definition 12.8. -/
theorem layerSelectionThinCount_mono (bounds : LayerBounds) (gamma : ℕ)
    {zeta xi : ThinLayer bounds} (hle : zeta.Le xi) :
    layerSelectionThinCount bounds gamma zeta ≤
      layerSelectionThinCount bounds gamma xi := by
  refine Finset.card_le_card ?_
  intro eta hEta
  rw [Finset.mem_filter] at hEta ⊢
  exact ⟨hEta.1, ThinLayer.le_trans hEta.2 hle⟩

/-- `n(.)` is strictly monotone on the thin layers that Definition 12.8 can
produce.  This is what turns (12.25)'s first inequality into its third. -/
theorem layerSelectionThinCount_lt (bounds : LayerBounds) (gamma : ℕ)
    {zeta xi : ThinLayer bounds} (hlt : zeta.Lt xi)
    (hxi : xi.index < gamma + 2) :
    layerSelectionThinCount bounds gamma zeta <
      layerSelectionThinCount bounds gamma xi := by
  have hsub : ((layerSelectionAdmissibleThin bounds gamma).filter
      fun eta => eta.Le zeta) ⊆
        ((layerSelectionAdmissibleThin bounds gamma).filter
          fun eta => eta.Le xi) := by
    intro eta hEta
    rw [Finset.mem_filter] at hEta ⊢
    exact ⟨hEta.1, ThinLayer.le_trans hEta.2 (ThinLayer.le_of_lt hlt)⟩
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ?_)
  refine ⟨xi, ?_, ?_⟩
  · rw [Finset.mem_filter]
    exact ⟨(layerSelection_mem_admissibleThin bounds gamma xi).mpr hxi,
      ThinLayer.le_refl xi⟩
  · rw [Finset.mem_filter]
    rintro ⟨-, hle⟩
    exact ((ThinLayer.not_lt_iff_le zeta xi).mpr hle) hlt

/-- Definition 12.12(3)'s lowest thin layer, printed `(1, 0)`.  The lowest
physical layer of `LayerBounds` plays the role of the printed layer `1`. -/
def layerSelectionLowestThin (bounds : LayerBounds) : ThinLayer bounds :=
  ⟨bounds.bottom, 0⟩

/-- The lowest thin layer really is lowest. -/
theorem layerSelectionLowestThin_le (bounds : LayerBounds)
    (zeta : ThinLayer bounds) : (layerSelectionLowestThin bounds).Le zeta := by
  have hlow : bounds.ellLo ≤ zeta.layer.1 := AtomLayer.lower_le zeta.layer
  show bounds.ellLo < zeta.layer.1 ∨
    (bounds.ellLo = zeta.layer.1 ∧ 0 ≤ zeta.index)
  omega

/-- Only the lowest thin layer is below or equal to the lowest thin layer, so
`n((1,0)) = 1`. -/
theorem layerSelectionThinCount_lowestThin (bounds : LayerBounds)
    (gamma : ℕ) :
    layerSelectionThinCount bounds gamma (layerSelectionLowestThin bounds)
      = 1 := by
  have hset : ((layerSelectionAdmissibleThin bounds gamma).filter
      fun xi => xi.Le (layerSelectionLowestThin bounds))
      = {layerSelectionLowestThin bounds} := by
    ext xi
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hle⟩
      exact ThinLayer.le_antisymm hle (layerSelectionLowestThin_le bounds xi)
    · rintro rfl
      refine ⟨?_, ThinLayer.le_refl _⟩
      exact (layerSelection_mem_admissibleThin bounds gamma _).mpr
        (Nat.zero_lt_succ _)
  rw [layerSelectionThinCount, hset, Finset.card_singleton]

/-- Definition 12.12(3)'s `z0`, "the highest thin layer below `zU`", where
`layerBelow` is the physical layer `l1 - 1`. -/
def layerSelectionZetaZero {bounds : LayerBounds} (gamma : ℕ)
    (layerBelow : AtomLayer bounds) (zetaU : ThinLayer bounds) :
    ThinLayer bounds :=
  if zetaU.index = 0 then ThinLayer.mk layerBelow (gamma + 1)
  else ThinLayer.mk zetaU.layer (zetaU.index - 1)

/-- `z0` is below `zU`. -/
theorem layerSelectionZetaZero_lt {bounds : LayerBounds} (gamma : ℕ)
    {layerBelow : AtomLayer bounds} {zetaU : ThinLayer bounds}
    (hsucc : layerBelow.1 + 1 = zetaU.layer.1) :
    (layerSelectionZetaZero gamma layerBelow zetaU).Lt zetaU := by
  unfold layerSelectionZetaZero
  by_cases hzero : zetaU.index = 0
  · rw [ite_eq_left hzero]
    show layerBelow.1 < zetaU.layer.1 ∨
      (layerBelow.1 = zetaU.layer.1 ∧ gamma + 1 < zetaU.index)
    omega
  · rw [ite_eq_right hzero]
    show zetaU.layer.1 < zetaU.layer.1 ∨
      (zetaU.layer.1 = zetaU.layer.1 ∧ zetaU.index - 1 < zetaU.index)
    omega

/-- `z0` is the highest thin layer below `zU`: every thin layer of Definition
12.8 that is below `zU` is at most `z0`. -/
theorem layerSelection_le_zetaZero_of_lt {bounds : LayerBounds} {gamma : ℕ}
    {layerBelow : AtomLayer bounds} {zetaU xi : ThinLayer bounds}
    (hsucc : layerBelow.1 + 1 = zetaU.layer.1) (hxi : xi.index < gamma + 2)
    (hlt : xi.Lt zetaU) :
    xi.Le (layerSelectionZetaZero gamma layerBelow zetaU) := by
  have hunfold : xi.layer.1 < zetaU.layer.1 ∨
      (xi.layer.1 = zetaU.layer.1 ∧ xi.index < zetaU.index) := hlt
  unfold layerSelectionZetaZero
  by_cases hzero : zetaU.index = 0
  · rw [ite_eq_left hzero]
    show xi.layer.1 < layerBelow.1 ∨
      (xi.layer.1 = layerBelow.1 ∧ xi.index ≤ gamma + 1)
    omega
  · rw [ite_eq_right hzero]
    show xi.layer.1 < zetaU.layer.1 ∨
      (xi.layer.1 = zetaU.layer.1 ∧ xi.index ≤ zetaU.index - 1)
    omega

/-! ## Definition 12.12(2): the counts `u*` and the set `S` -/

/-- The particle lines of `r(M_{l1-1})` that contain no atom of the thin layer
`(l1, k)` for any `k < j`.  With `j = g + 1` this is the printed set counted by
`u*_g`, and with `j = 0` it is all of `r(M_{l1-1})`, which is the printed
convention `u*_{-1} := s_{l1-1}`. -/
def layerSelectionAvoiding (data : LayerData M) (Rf : data.Refinement)
    (layerBelow layerOne : AtomLayer data.bounds) (j : ℕ) : Finset M.Line :=
  (data.linesCrossingAt layerBelow).filter fun p =>
    ∀ k < j, ¬ M.LineIntersectsAtomSet
      (Rf.atomsAtThin (ThinLayer.mk layerOne k)) p

/-- Definition 12.12(2)'s count, shifted by one so that
`layerSelectionUShift .. j` is the printed `u*_{j-1}`; in particular
`layerSelectionUShift .. 0` is the printed `u*_{-1}`. -/
def layerSelectionUShift (data : LayerData M) (Rf : data.Refinement)
    (layerBelow layerOne : AtomLayer data.bounds) (j : ℕ) : ℕ :=
  (layerSelectionAvoiding data Rf layerBelow layerOne j).card

/-- The avoidance condition is vacuous at `j = 0`. -/
theorem layerSelectionAvoiding_zero (data : LayerData M)
    (Rf : data.Refinement) (layerBelow layerOne : AtomLayer data.bounds) :
    layerSelectionAvoiding data Rf layerBelow layerOne 0 =
      data.linesCrossingAt layerBelow := by
  refine Finset.filter_true_of_mem ?_
  intro p _ k hk
  exact absurd hk (Nat.not_lt_zero k)

/-- Definition 12.12(2)'s convention `u*_{-1} := s_{l1-1} = rho'`. -/
theorem layerSelectionUShift_zero (data : LayerData M) (Rf : data.Refinement)
    (layerBelow layerOne : AtomLayer data.bounds) :
    layerSelectionUShift data Rf layerBelow layerOne 0 =
      layerSelectionCrossingCount data layerBelow := by
  rw [layerSelectionUShift, layerSelectionAvoiding_zero,
    layerSelectionCrossingCount]

/-- Avoiding more thin layers selects fewer particle lines. -/
theorem layerSelectionAvoiding_subset (data : LayerData M)
    (Rf : data.Refinement) (layerBelow layerOne : AtomLayer data.bounds)
    {i j : ℕ} (hij : i ≤ j) :
    layerSelectionAvoiding data Rf layerBelow layerOne j ⊆
      layerSelectionAvoiding data Rf layerBelow layerOne i := by
  intro p hp
  rw [layerSelectionAvoiding, Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, fun k hk => hp.2 k (Nat.lt_of_lt_of_le hk hij)⟩

/-- The printed counts `u*_g` decrease in `g`. -/
theorem layerSelectionUShift_antitone (data : LayerData M)
    (Rf : data.Refinement) (layerBelow layerOne : AtomLayer data.bounds)
    {i j : ℕ} (hij : i ≤ j) :
    layerSelectionUShift data Rf layerBelow layerOne j ≤
      layerSelectionUShift data Rf layerBelow layerOne i :=
  Finset.card_le_card
    (layerSelectionAvoiding_subset data Rf layerBelow layerOne hij)

/-- Definition 12.12(3)'s set `S`: the particle lines of `r(M_{l1-1})` that
contain no atom in `M~_(l1,k)` for `k <= g - 1` but do contain an atom in
`M~_(l1,g)`. -/
def definition1212LineSet (data : LayerData M) (Rf : data.Refinement)
    (layerBelow layerOne : AtomLayer data.bounds) (gammaIndex : ℕ) :
    Finset M.Line :=
  (layerSelectionAvoiding data Rf layerBelow layerOne gammaIndex).filter
    fun p => M.LineIntersectsAtomSet
      (Rf.atomsAtThin (ThinLayer.mk layerOne gammaIndex)) p

/-- `S` consists of particle lines crossing into `M_{l1-1}`. -/
theorem definition1212LineSet_subset (data : LayerData M)
    (Rf : data.Refinement) (layerBelow layerOne : AtomLayer data.bounds)
    (gammaIndex : ℕ) :
    definition1212LineSet data Rf layerBelow layerOne gammaIndex ⊆
      data.linesCrossingAt layerBelow :=
  (Finset.filter_subset _ _).trans
    ((layerSelectionAvoiding_subset data Rf layerBelow layerOne
      (Nat.zero_le gammaIndex)).trans
      (le_of_eq (layerSelectionAvoiding_zero data Rf layerBelow layerOne)))

/-- Definition 12.12(2)-(3): `|S| = u*_{g-1} - u*_g = rho''`, stated without
truncated subtraction. -/
theorem definition1212_card_lineSet_add (data : LayerData M)
    (Rf : data.Refinement) (layerBelow layerOne : AtomLayer data.bounds)
    (gammaIndex : ℕ) :
    (definition1212LineSet data Rf layerBelow layerOne gammaIndex).card +
        layerSelectionUShift data Rf layerBelow layerOne (gammaIndex + 1) =
      layerSelectionUShift data Rf layerBelow layerOne gammaIndex := by
  have hneg : (layerSelectionAvoiding data Rf layerBelow layerOne
      gammaIndex).filter (fun p => ¬ M.LineIntersectsAtomSet
        (Rf.atomsAtThin (ThinLayer.mk layerOne gammaIndex)) p)
      = layerSelectionAvoiding data Rf layerBelow layerOne
        (gammaIndex + 1) := by
    ext p
    simp only [layerSelectionAvoiding, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, hall⟩, hnot⟩
      refine ⟨hp, ?_⟩
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact hall k hlt
      · exact hnot
    · rintro ⟨hp, hall⟩
      exact ⟨⟨hp, fun k hk => hall k (Nat.lt_succ_of_lt hk)⟩,
        hall gammaIndex (Nat.lt_succ_self gammaIndex)⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := layerSelectionAvoiding data Rf layerBelow layerOne gammaIndex)
    (p := fun p => M.LineIntersectsAtomSet
      (Rf.atomsAtThin (ThinLayer.mk layerOne gammaIndex)) p)
  rw [hneg] at hsplit
  exact hsplit

/-- Definition 12.12(2)-(3): `rho'' <= rho'`. -/
theorem definition1212_card_lineSet_le (data : LayerData M)
    (Rf : data.Refinement) (layerBelow layerOne : AtomLayer data.bounds)
    (gammaIndex : ℕ) :
    (definition1212LineSet data Rf layerBelow layerOne gammaIndex).card ≤
      layerSelectionCrossingCount data layerBelow := by
  have hadd := definition1212_card_lineSet_add data Rf layerBelow layerOne
    gammaIndex
  have hmono := layerSelectionUShift_antitone data Rf layerBelow layerOne
    (Nat.zero_le gammaIndex)
  rw [layerSelectionUShift_zero] at hmono
  omega

/-! ## Definition 12.12(3): the count `v*` -/

/-- Definition 12.12(3)'s `v*_z`: the number of particle lines in `S` that are
either connected to a cycle via `M~_[z:z0]`, or are connected to another
particle line of `r(M_{l1-1})` via `M~_[z:z0]`. -/
noncomputable def definition1212VStar {data : LayerData M}
    (Rf : data.Refinement) (hbond : M.BondOrientationWellFormed)
    (lineSet crossingSet : Finset M.Line)
    (zeta zetaZero : ThinLayer data.bounds) : ℕ := by
  classical
  exact (lineSet.filter fun p =>
    M.LineConnectedToCycleWithin hbond (Rf.atomsThinIcc zeta zetaZero) p ∨
      ∃ q ∈ crossingSet, q ≠ p ∧
        M.LinesConnectedVia (Rf.atomsThinIcc zeta zetaZero) p q).card

/-- `v*_z` counts a subset of `S`. -/
theorem definition1212VStar_le {data : LayerData M} (Rf : data.Refinement)
    (hbond : M.BondOrientationWellFormed)
    (lineSet crossingSet : Finset M.Line)
    (zeta zetaZero : ThinLayer data.bounds) :
    definition1212VStar Rf hbond lineSet crossingSet zeta zetaZero ≤
      lineSet.card := by
  classical
  exact Finset.card_filter_le _ _

/-! ## Definition 12.12(1)-(2) as a structure -/

/-- Definition 12.12(1) and (2): the physical layer `l1` and the thin layer
`zU = (l1, g)`, with (12.23) and (12.24) as fields.

The layer `l1 - 1` is carried as its own field `layerBelow`, with
`layerBelow_succ` the printed relation `(l1 - 1) + 1 = l1`; this avoids
truncated subtraction on layer indices and makes `s_{l1-1}` literally
`layerSelectionCrossingCount data layerBelow`.  The printed range
`l1 <= l' <= l` of (12.23)'s second inequality is the range `layerOne.1 <= l'`
over `AtomLayer`, which already stops at `l`. -/
structure Definition1212Upper (data : LayerData M)
    (hbond : M.BondOrientationWellFormed) (Rf : data.Refinement) (gamma : ℕ)
    (K : LayerSelectionConstants) where
  /-- Definition 12.12(1)'s layer `l1 - 1`. -/
  layerBelow : AtomLayer data.bounds
  /-- Definition 12.12(1)'s chosen layer `l1`. -/
  layerOne : AtomLayer data.bounds
  /-- `layerBelow` is the layer immediately below `layerOne`. -/
  layerBelow_succ : layerBelow.1 + 1 = layerOne.1
  /-- (12.23), first inequality: `s_{l1-1} >= (C7*)^{-(l1-1)} . rho`. -/
  crossing_ge :
    K.cSeven⁻¹ ^ layerBelow.1 * (layerSelectionRho data hbond : ℝ) ≤
      (layerSelectionCrossingCount data layerBelow : ℝ)
  /-- (12.23), second inequality: `s_l' < (C7*)^{-l'} . rho` for
  `l1 <= l' <= l`. -/
  crossing_lt : ∀ layer : AtomLayer data.bounds, layerOne.1 ≤ layer.1 →
    (layerSelectionCrossingCount data layer : ℝ) <
      K.cSeven⁻¹ ^ layer.1 * (layerSelectionRho data hbond : ℝ)
  /-- Definition 12.12(2)'s chosen index `g`, with `zU = (l1, g)`. -/
  thinIndex : ℕ
  /-- The printed range `0 <= g <= Gamma + 1`. -/
  thinIndex_le : thinIndex ≤ gamma + 1
  /-- (12.24), first inequality: `u*_{g-1} >= (C6*)^{-g} . rho'`. -/
  u_ge : K.cSix⁻¹ ^ thinIndex *
      (layerSelectionCrossingCount data layerBelow : ℝ) ≤
    (layerSelectionUShift data Rf layerBelow layerOne thinIndex : ℝ)
  /-- (12.24), second inequality: `u*_g < (C6*)^{-g-1} . rho'`. -/
  u_lt :
    (layerSelectionUShift data Rf layerBelow layerOne (thinIndex + 1) : ℝ) <
      K.cSix⁻¹ ^ (thinIndex + 1) *
        (layerSelectionCrossingCount data layerBelow : ℝ)

namespace Definition1212Upper

variable {data : LayerData M} {hbond : M.BondOrientationWellFormed}
variable {Rf : data.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}

/-- Definition 12.12(2)'s thin layer `zU := (l1, g)`. -/
def zetaU (sel : Definition1212Upper data hbond Rf gamma K) :
    ThinLayer data.bounds :=
  ThinLayer.mk sel.layerOne sel.thinIndex

/-- Definition 12.12(1)'s `rho' := s_{l1-1}`. -/
def rhoPrime (sel : Definition1212Upper data hbond Rf gamma K) : ℕ :=
  layerSelectionCrossingCount data sel.layerBelow

/-- Definition 12.12(3)'s set `S`. -/
def lineSet (sel : Definition1212Upper data hbond Rf gamma K) : Finset M.Line :=
  definition1212LineSet data Rf sel.layerBelow sel.layerOne sel.thinIndex

/-- Definition 12.12(2)'s `rho'' := u*_{g-1} - u*_g`, equal to `|S|`. -/
def rhoSecond (sel : Definition1212Upper data hbond Rf gamma K) : ℕ :=
  sel.lineSet.card

/-- Definition 12.12(3)'s `z0`, the highest thin layer below `zU`. -/
def zetaZero (sel : Definition1212Upper data hbond Rf gamma K) :
    ThinLayer data.bounds :=
  layerSelectionZetaZero gamma sel.layerBelow sel.zetaU

/-- Definition 12.12(3)'s `v*_z` for this selection. -/
noncomputable def vStar (sel : Definition1212Upper data hbond Rf gamma K)
    (zeta : ThinLayer data.bounds) : ℕ :=
  definition1212VStar Rf hbond sel.lineSet
    (data.linesCrossingAt sel.layerBelow) zeta sel.zetaZero

/-- Definition 12.12(2): `rho'' <= rho'`. -/
theorem rhoSecond_le_rhoPrime
    (sel : Definition1212Upper data hbond Rf gamma K) :
    sel.rhoSecond ≤ sel.rhoPrime :=
  definition1212_card_lineSet_le data Rf sel.layerBelow sel.layerOne
    sel.thinIndex

/-- Definition 12.12(3): `v*_z <= rho''` for every thin layer `z`. -/
theorem vStar_le_rhoSecond (sel : Definition1212Upper data hbond Rf gamma K)
    (zeta : ThinLayer data.bounds) : sel.vStar zeta ≤ sel.rhoSecond :=
  definition1212VStar_le Rf hbond sel.lineSet _ zeta sel.zetaZero

/-- `z0` is strictly below `zU`. -/
theorem zetaZero_lt (sel : Definition1212Upper data hbond Rf gamma K) :
    sel.zetaZero.Lt sel.zetaU :=
  layerSelectionZetaZero_lt gamma sel.layerBelow_succ

end Definition1212Upper

/-! ## Definition 12.12(3) as a structure -/

/-- Definition 12.12 in full: the choices of clauses (1) and (2), together
with clause (3)'s thin layer `zD`, its two printed stopping rules, and
(12.25).

`zD` is an `Option` because the printed process may stop with `zD` absent.
The two printed stopping rules are the fields `zetaD_eq_none_of_bottom`
("if `l1 = 1`, then we stop the process with `zD` absent", read here as
"`l1 - 1` is the lowest physical layer") and `zetaD_eq_none_of_small`
("if for the lowest thin layer `(1,0)` we have
`v*_(1,0) <= (C5*)^{-1} . rho''`, then stop the process with `zD` absent").

(12.25)'s second inequality is stated for the thin layers `z` of Definition
12.8, that is those with index at most `Gamma + 1`; the printed range
`zD < z <= z0` also includes pairs `(l', k)` with `k > Gamma + 1`, not
thin layers of any refinement. -/
structure Definition1212 (data : LayerData M)
    (hbond : M.BondOrientationWellFormed) (Rf : data.Refinement) (gamma : ℕ)
    (K : LayerSelectionConstants) where
  /-- Definition 12.12(1)-(2). -/
  upper : Definition1212Upper data hbond Rf gamma K
  /-- Definition 12.12(3)'s thin layer `zD`, absent in two printed cases. -/
  zetaD : Option (ThinLayer data.bounds)
  /-- "If `l1 = 1`, then we stop the process with `zD` absent." -/
  zetaD_eq_none_of_bottom :
    upper.layerBelow = data.bounds.bottom → zetaD = none
  /-- "If for the lowest thin layer `(1,0)` we have
  `v*_(1,0) <= (C5*)^{-1} . rho''`, then stop the process with `zD`
  absent." -/
  zetaD_eq_none_of_small :
    (upper.vStar (layerSelectionLowestThin data.bounds) : ℝ) ≤
        K.cFive⁻¹ * (upper.rhoSecond : ℝ) → zetaD = none
  /-- `zD` is one of the thin layers of Definition 12.8. -/
  zetaD_index_lt : ∀ z : ThinLayer data.bounds, zetaD = some z →
    z.index < gamma + 2
  /-- Definition 12.12(3) chooses `zD` among the thin layers `z <= z0`. -/
  zetaD_le : ∀ z : ThinLayer data.bounds, zetaD = some z →
    z.Le upper.zetaZero
  /-- (12.25), first inequality:
  `v*_{zD} >= (C5*)^{-n(zD)} . rho''`. -/
  v_ge : ∀ z : ThinLayer data.bounds, zetaD = some z →
    K.cFive⁻¹ ^ layerSelectionThinCount data.bounds gamma z *
        (upper.rhoSecond : ℝ) ≤ (upper.vStar z : ℝ)
  /-- (12.25), second inequality: `v*_z < (C5*)^{-n(z)} . rho''` for every
  thin layer `zD < z <= z0`. -/
  v_lt : ∀ z : ThinLayer data.bounds, zetaD = some z →
    ∀ xi : ThinLayer data.bounds, xi.index < gamma + 2 → z.Lt xi →
      xi.Le upper.zetaZero →
        (upper.vStar xi : ℝ) <
          K.cFive⁻¹ ^ layerSelectionThinCount data.bounds gamma xi *
            (upper.rhoSecond : ℝ)

namespace Definition1212

variable {data : LayerData M} {hbond : M.BondOrientationWellFormed}
variable {Rf : data.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}

/-- Definition 12.12(3)'s `rho''' := v*_{zD}`, and `rho''' := rho''` when `zD`
is absent. -/
noncomputable def rhoThird (sel : Definition1212 data hbond Rf gamma K) :
    ℕ :=
  match sel.zetaD with
  | none => sel.upper.rhoSecond
  | some z => sel.upper.vStar z

/-- Definition 12.12: `rho''' <= rho''`. -/
theorem rhoThird_le_rhoSecond (sel : Definition1212 data hbond Rf gamma K) :
    sel.rhoThird ≤ sel.upper.rhoSecond := by
  unfold rhoThird
  cases hzeta : sel.zetaD with
  | none => exact Nat.le_refl _
  | some z => exact sel.upper.vStar_le_rhoSecond z

end Definition1212

/-! ## Proposition 12.13: the well-definedness half

The three displayed chains of Definition 12.12 each end with an inequality
that is a consequence of the one before it; these three lemmas prove exactly
those consequences. -/

/-- (12.23)'s third inequality, `(C7*)^{-l'} . rho <= (C7*)^{-1} . s_{l1-1}`
for `l1 <= l'`, follows from its first. -/
theorem definition1212_crossing_chain {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    {K : LayerSelectionConstants}
    (sel : Definition1212Upper data hbond Rf gamma K)
    (layer : AtomLayer data.bounds) (hlayer : sel.layerOne.1 ≤ layer.1) :
    K.cSeven⁻¹ ^ layer.1 * (layerSelectionRho data hbond : ℝ) ≤
      K.cSeven⁻¹ * (layerSelectionCrossingCount data sel.layerBelow : ℝ) := by
  have hnonneg : (0 : ℝ) ≤ K.cSeven⁻¹ :=
    LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cSeven
  have hsucc := sel.layerBelow_succ
  have hstep : K.cSeven⁻¹ ^ layer.1 ≤ K.cSeven⁻¹ ^ (sel.layerBelow.1 + 1) :=
    layerSelection_inv_pow_le K.one_le_cSeven (by omega)
  calc K.cSeven⁻¹ ^ layer.1 * (layerSelectionRho data hbond : ℝ)
      ≤ K.cSeven⁻¹ ^ (sel.layerBelow.1 + 1) *
          (layerSelectionRho data hbond : ℝ) :=
        mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg _)
    _ = K.cSeven⁻¹ * (K.cSeven⁻¹ ^ sel.layerBelow.1 *
          (layerSelectionRho data hbond : ℝ)) := by
        rw [pow_succ', mul_assoc]
    _ ≤ K.cSeven⁻¹ *
          (layerSelectionCrossingCount data sel.layerBelow : ℝ) :=
        mul_le_mul_of_nonneg_left sel.crossing_ge hnonneg

/-- (12.24)'s third inequality,
`(C6*)^{-g-1} . rho' <= (C6*)^{-1} . u*_{g-1}`, follows from its first. -/
theorem definition1212_u_chain {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    {K : LayerSelectionConstants}
    (sel : Definition1212Upper data hbond Rf gamma K) :
    K.cSix⁻¹ ^ (sel.thinIndex + 1) * (sel.rhoPrime : ℝ) ≤
      K.cSix⁻¹ *
        (layerSelectionUShift data Rf sel.layerBelow sel.layerOne
          sel.thinIndex : ℝ) := by
  have hnonneg : (0 : ℝ) ≤ K.cSix⁻¹ :=
    LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cSix
  calc K.cSix⁻¹ ^ (sel.thinIndex + 1) * (sel.rhoPrime : ℝ)
      = K.cSix⁻¹ * (K.cSix⁻¹ ^ sel.thinIndex * (sel.rhoPrime : ℝ)) := by
        rw [pow_succ', mul_assoc]
    _ ≤ K.cSix⁻¹ *
          (layerSelectionUShift data Rf sel.layerBelow sel.layerOne
            sel.thinIndex : ℝ) :=
        mul_le_mul_of_nonneg_left sel.u_ge hnonneg

/-- (12.25)'s third inequality,
`(C5*)^{-n(z)} . rho'' <= (C5*)^{-1} . v*_{zD}` for `zD < z`, follows from its
first. -/
theorem definition1212_v_chain {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    {K : LayerSelectionConstants} (sel : Definition1212 data hbond Rf gamma K)
    (z : ThinLayer data.bounds) (hz : sel.zetaD = some z)
    (xi : ThinLayer data.bounds) (hxi : xi.index < gamma + 2)
    (hlt : z.Lt xi) :
    K.cFive⁻¹ ^ layerSelectionThinCount data.bounds gamma xi *
        (sel.upper.rhoSecond : ℝ) ≤
      K.cFive⁻¹ * (sel.upper.vStar z : ℝ) := by
  have hnonneg : (0 : ℝ) ≤ K.cFive⁻¹ :=
    LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cFive
  have hcount := layerSelectionThinCount_lt data.bounds gamma hlt hxi
  have hstep : K.cFive⁻¹ ^ layerSelectionThinCount data.bounds gamma xi ≤
      K.cFive⁻¹ ^ (layerSelectionThinCount data.bounds gamma z + 1) :=
    layerSelection_inv_pow_le K.one_le_cFive (by omega)
  calc K.cFive⁻¹ ^ layerSelectionThinCount data.bounds gamma xi *
        (sel.upper.rhoSecond : ℝ)
      ≤ K.cFive⁻¹ ^ (layerSelectionThinCount data.bounds gamma z + 1) *
          (sel.upper.rhoSecond : ℝ) :=
        mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg _)
    _ = K.cFive⁻¹ * (K.cFive⁻¹ ^ layerSelectionThinCount data.bounds gamma z *
          (sel.upper.rhoSecond : ℝ)) := by
        rw [pow_succ', mul_assoc]
    _ ≤ K.cFive⁻¹ * (sel.upper.vStar z : ℝ) :=
        mul_le_mul_of_nonneg_left (sel.v_ge z hz) hnonneg

/-- Proposition 12.13, well-definedness of Definition 12.12(1): once some
layer satisfies the printed threshold, the largest such layer satisfies both
inequalities of (12.23).

The nonemptiness hypothesis is the printed sentence "there exists at least one
`l'` (including 0) such that `s_l' >= (C7*)^{-l'} . rho`", which the paper
derives from (7.1) and Reduction 1. -/
theorem definition1212_exists_layerBelow (data : LayerData M)
    (hbond : M.BondOrientationWellFormed) (K : LayerSelectionConstants)
    (hnonempty : ∃ layer : AtomLayer data.bounds,
      K.cSeven⁻¹ ^ layer.1 * (layerSelectionRho data hbond : ℝ) ≤
        (layerSelectionCrossingCount data layer : ℝ)) :
    ∃ layerBelow : AtomLayer data.bounds,
      K.cSeven⁻¹ ^ layerBelow.1 * (layerSelectionRho data hbond : ℝ) ≤
          (layerSelectionCrossingCount data layerBelow : ℝ) ∧
        ∀ layer : AtomLayer data.bounds, layerBelow.1 < layer.1 →
          (layerSelectionCrossingCount data layer : ℝ) <
            K.cSeven⁻¹ ^ layer.1 * (layerSelectionRho data hbond : ℝ) := by
  classical
  obtain ⟨witness, hwitness⟩ := hnonempty
  set cand : Finset (AtomLayer data.bounds) :=
    Finset.univ.filter (fun layer : AtomLayer data.bounds =>
      K.cSeven⁻¹ ^ layer.1 * (layerSelectionRho data hbond : ℝ) ≤
        (layerSelectionCrossingCount data layer : ℝ)) with hcand
  have hne : cand.Nonempty :=
    ⟨witness, by rw [hcand, Finset.mem_filter]
                 exact ⟨Finset.mem_univ _, hwitness⟩⟩
  obtain ⟨best, hbest, hmax⟩ :=
    Finset.exists_max_image cand (fun layer : AtomLayer data.bounds => layer.1)
      hne
  rw [hcand, Finset.mem_filter] at hbest
  refine ⟨best, hbest.2, ?_⟩
  intro layer hlayer
  by_contra hcontra
  rw [not_lt] at hcontra
  have hmem : layer ∈ cand := by
    rw [hcand, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hcontra⟩
  have hle := hmax layer hmem
  omega

/-- Proposition 12.13, printed page 144, verbatim: "Using also that
`s_l = |H| <= (C12*)^{-1} rho`, we must have `l' < l`".

A layer meeting (12.23)'s first inequality is not the top layer, so the layer
`l1` of Definition 12.12(1) exists.  The printed proof compares the two
constants without naming the relation it needs between them; that relation is
the named hypothesis `hconst`. -/
theorem definition1212_layerBelow_lt_top (data : LayerData M)
    (hbond : M.BondOrientationWellFormed) (K : LayerSelectionConstants)
    (hred : LayerSelectionReduction data hbond K)
    (hrho : 0 < layerSelectionRho data hbond)
    (hconst : K.cTwelve⁻¹ < K.cSeven⁻¹ ^ data.bounds.ellHi)
    {layerBelow : AtomLayer data.bounds}
    (hge : K.cSeven⁻¹ ^ layerBelow.1 * (layerSelectionRho data hbond : ℝ) ≤
      (layerSelectionCrossingCount data layerBelow : ℝ)) :
    layerBelow.1 < data.bounds.ellHi := by
  rcases Nat.lt_or_ge layerBelow.1 data.bounds.ellHi with hlt | _
  · exact hlt
  · exfalso
    have hval : layerBelow.1 = data.bounds.ellHi := by
      have hup := AtomLayer.le_upper layerBelow
      omega
    have htop : layerBelow = data.bounds.top := Subtype.ext hval
    have hcount : layerSelectionCrossingCount data layerBelow
        = data.rootLines.card := by
      rw [htop, layerSelectionCrossingCount,
        data.linesCrossingAt_top_eq_rootLines]
    have hchain : K.cSeven⁻¹ ^ data.bounds.ellHi *
        (layerSelectionRho data hbond : ℝ) ≤
          K.cTwelve⁻¹ * (layerSelectionRho data hbond : ℝ) := by
      rw [← hval]
      refine le_trans hge ?_
      rw [hcount]
      exact hred.root_card_le
    have hpos : (0 : ℝ) < (layerSelectionRho data hbond : ℝ) := by
      exact_mod_cast hrho
    exact absurd hconst (not_lt.mpr (le_of_mul_le_mul_right hchain hpos))

/-- Definition 12.12(1)'s layer `l1`, produced from the layer `l1 - 1` chosen
by `definition1212_exists_layerBelow`. -/
theorem definition1212_exists_layerOne {bounds : LayerBounds}
    (layerBelow : AtomLayer bounds) (hlt : layerBelow.1 < bounds.ellHi) :
    ∃ layerOne : AtomLayer bounds, layerBelow.1 + 1 = layerOne.1 := by
  have hlow := AtomLayer.lower_le layerBelow
  exact ⟨⟨layerBelow.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, rfl⟩

/-- Proposition 12.13, well-definedness of Definition 12.12(2): a value of `g`
satisfying (12.24) always exists.

The candidate set is nonempty outright because of the printed convention
`u*_{-1} = rho'`.  The hypothesis `htop` is the printed estimate
`u*_{Gamma+1} <= 2 R_l1 + s_l1 < (C6*)^{-10 Gamma} . rho'`, which the paper
obtains from Proposition 12.9(7); only the weaker consequence displayed here
is used. -/
theorem definition1212_exists_thinIndex (data : LayerData M)
    (Rf : data.Refinement) (layerBelow layerOne : AtomLayer data.bounds)
    (gamma : ℕ) (K : LayerSelectionConstants)
    (htop :
      (layerSelectionUShift data Rf layerBelow layerOne (gamma + 2) : ℝ) <
        K.cSix⁻¹ ^ (gamma + 2) *
          (layerSelectionCrossingCount data layerBelow : ℝ)) :
    ∃ j : ℕ, j ≤ gamma + 1 ∧
      K.cSix⁻¹ ^ j * (layerSelectionCrossingCount data layerBelow : ℝ) ≤
          (layerSelectionUShift data Rf layerBelow layerOne j : ℝ) ∧
        (layerSelectionUShift data Rf layerBelow layerOne (j + 1) : ℝ) <
          K.cSix⁻¹ ^ (j + 1) *
            (layerSelectionCrossingCount data layerBelow : ℝ) := by
  classical
  set cand : Finset ℕ :=
    (Finset.range (gamma + 2)).filter (fun j =>
      K.cSix⁻¹ ^ j * (layerSelectionCrossingCount data layerBelow : ℝ) ≤
        (layerSelectionUShift data Rf layerBelow layerOne j : ℝ)) with hcand
  have hzero : (0 : ℕ) ∈ cand := by
    rw [hcand, Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [pow_zero, one_mul, layerSelectionUShift_zero]
  obtain ⟨j, hj, hmax⟩ :=
    Finset.exists_max_image cand (fun j : ℕ => j) ⟨0, hzero⟩
  rw [hcand, Finset.mem_filter] at hj
  have hjlt : j < gamma + 2 := Finset.mem_range.mp hj.1
  refine ⟨j, by omega, hj.2, ?_⟩
  by_cases htop' : j = gamma + 1
  · rw [htop']
    exact htop
  · by_contra hcontra
    rw [not_lt] at hcontra
    have hmem : j + 1 ∈ cand := by
      rw [hcand, Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr (by omega), hcontra⟩
    have hle := hmax (j + 1) hmem
    omega

/-- Proposition 12.13, well-definedness of Definition 12.12(3): if the printed
stopping test at the lowest thin layer fails, then a thin layer `zD`
satisfying (12.25) exists.

The hypothesis is the printed alternative to the stopping rule, namely
`v*_(1,0) > (C5*)^{-1} . rho''`, which the paper reaches through Proposition
10.4(9). -/
theorem definition1212_exists_zetaD {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    {K : LayerSelectionConstants}
    (sel : Definition1212Upper data hbond Rf gamma K)
    (hlow : K.cFive⁻¹ * (sel.rhoSecond : ℝ) <
      (sel.vStar (layerSelectionLowestThin data.bounds) : ℝ)) :
    ∃ z : ThinLayer data.bounds, z.index < gamma + 2 ∧
      z.Le sel.zetaZero ∧
      K.cFive⁻¹ ^ layerSelectionThinCount data.bounds gamma z *
          (sel.rhoSecond : ℝ) ≤ (sel.vStar z : ℝ) ∧
        ∀ xi : ThinLayer data.bounds, xi.index < gamma + 2 → z.Lt xi →
          xi.Le sel.zetaZero →
            (sel.vStar xi : ℝ) <
              K.cFive⁻¹ ^ layerSelectionThinCount data.bounds gamma xi *
                (sel.rhoSecond : ℝ) := by
  classical
  set cand : Finset (ThinLayer data.bounds) :=
    (layerSelectionAdmissibleThin data.bounds gamma).filter (fun z =>
      z.Le sel.zetaZero ∧
        K.cFive⁻¹ ^ layerSelectionThinCount data.bounds gamma z *
            (sel.rhoSecond : ℝ) ≤ (sel.vStar z : ℝ)) with hcand
  have hlowmem : layerSelectionLowestThin data.bounds ∈ cand := by
    rw [hcand, Finset.mem_filter]
    refine ⟨(layerSelection_mem_admissibleThin data.bounds gamma _).mpr
      (Nat.zero_lt_succ _),
      layerSelectionLowestThin_le data.bounds sel.zetaZero, ?_⟩
    rw [layerSelectionThinCount_lowestThin, pow_one]
    exact le_of_lt hlow
  obtain ⟨z, hz, hmax⟩ :=
    Finset.exists_max_image cand
      (fun xi : ThinLayer data.bounds =>
        layerSelectionThinCount data.bounds gamma xi)
      ⟨layerSelectionLowestThin data.bounds, hlowmem⟩
  rw [hcand, Finset.mem_filter] at hz
  refine ⟨z,
    (layerSelection_mem_admissibleThin data.bounds gamma z).mp hz.1,
    hz.2.1, hz.2.2, ?_⟩
  intro xi hxi hlt hle
  by_contra hcontra
  rw [not_lt] at hcontra
  have hmem : xi ∈ cand := by
    rw [hcand, Finset.mem_filter]
    exact ⟨(layerSelection_mem_admissibleThin data.bounds gamma xi).mpr hxi,
      hle, hcontra⟩
  have hcount := layerSelectionThinCount_lt data.bounds gamma hlt hxi
  have hmaxle := hmax xi hmem
  omega

/-! ## Proposition 12.13: the set `Y` and the component bounds -/

/-- `M~_[z:x]` for a thin layer interval closed on the right and unbounded
below, used when `zD` is absent. -/
def layerSelectionAtomsThinIic {data : LayerData M} (Rf : data.Refinement)
    (xi : ThinLayer data.bounds) : Finset M.Atom :=
  Rf.survivors.filter fun a => (Rf.thinLayer a).Le xi

/-- `M~_(z:x]`, the half-open thin layer interval of Proposition
12.13(1). -/
def layerSelectionAtomsThinIoc {data : LayerData M} (Rf : data.Refinement)
    (zeta xi : ThinLayer data.bounds) : Finset M.Atom :=
  Rf.survivors.filter fun a =>
    zeta.Lt (Rf.thinLayer a) ∧ (Rf.thinLayer a).Le xi

/-- Proposition 12.13's set `M~_(zD:zU)`, read as `M~_<zU` when `zD` is
absent. -/
def layerSelectionMiddle {data : LayerData M} (Rf : data.Refinement)
    (zetaD : Option (ThinLayer data.bounds))
    (zetaU : ThinLayer data.bounds) : Finset M.Atom :=
  match zetaD with
  | none => Rf.atomsThinIio zetaU
  | some z => Rf.atomsThinIoo z zetaU

/-- Proposition 12.13(1)'s set `M~_[zD:zU]`, read as `M~_<=zU` when `zD` is
absent. -/
def layerSelectionClosedBelow {data : LayerData M} (Rf : data.Refinement)
    (zetaD : Option (ThinLayer data.bounds))
    (zetaU : ThinLayer data.bounds) : Finset M.Atom :=
  match zetaD with
  | none => layerSelectionAtomsThinIic Rf zetaU
  | some z => Rf.atomsThinIcc z zetaU

/-- Proposition 12.13(1)'s set `M~_(zD:zU]`, read as `M~_<=zU` when `zD` is
absent. -/
def layerSelectionHalfOpenBelow {data : LayerData M} (Rf : data.Refinement)
    (zetaD : Option (ThinLayer data.bounds))
    (zetaU : ThinLayer data.bounds) : Finset M.Atom :=
  match zetaD with
  | none => layerSelectionAtomsThinIic Rf zetaU
  | some z => layerSelectionAtomsThinIoc Rf z zetaU

/-- Proposition 12.13(1)'s set `M~_>zD`, read as all of the refined `M` when
`zD` is absent. -/
def layerSelectionAboveZetaD {data : LayerData M} (Rf : data.Refinement)
    (zetaD : Option (ThinLayer data.bounds)) : Finset M.Atom :=
  match zetaD with
  | none => Rf.survivors
  | some z => Rf.atomsThinIoi z

/-- Proposition 12.13(2)'s set `M~_zD`, empty when `zD` is absent. -/
def layerSelectionAtZetaD {data : LayerData M} (Rf : data.Refinement)
    (zetaD : Option (ThinLayer data.bounds)) : Finset M.Atom :=
  match zetaD with
  | none => ∅
  | some z => Rf.atomsAtThin z

/-- Proposition 12.13's conditions (i), (ii) and (iii) on a connected
component: it intersects exactly one particle line of `r(M_{l1-1})`, that line
belongs to `S`, and it contains no cycle. -/
def proposition1213IsYComponent (hbond : M.BondOrientationWellFormed)
    (crossingSet lineSet : Finset M.Line) (comp : Finset M.Atom) : Prop :=
  (∃ p ∈ lineSet,
      crossingSet.filter (fun q => M.LineIntersectsAtomSet comp q) = {p}) ∧
    ¬ M.IsCyclic hbond comp

/-- Proposition 12.13's set `Y`: the union of the connected components of
`M~_(zD:zU)` (or of `M~_<zU` when `zD` is absent) that satisfy (i), (ii) and
(iii). -/
noncomputable def proposition1213Y {data : LayerData M}
    (Rf : data.Refinement) (hbond : M.BondOrientationWellFormed)
    (crossingSet lineSet : Finset M.Line)
    (zetaD : Option (ThinLayer data.bounds))
    (zetaU : ThinLayer data.bounds) : Finset M.Atom := by
  classical
  exact (Finset.univ.filter fun component :
      M.BondComponent (layerSelectionMiddle Rf zetaD zetaU) =>
    proposition1213IsYComponent hbond crossingSet lineSet
      (M.componentOfClass (layerSelectionMiddle Rf zetaD zetaU)
        component)).biUnion fun component =>
    M.componentOfClass (layerSelectionMiddle Rf zetaD zetaU) component

/-- `Y` is contained in the set whose components it collects. -/
theorem proposition1213Y_subset {data : LayerData M} (Rf : data.Refinement)
    (hbond : M.BondOrientationWellFormed)
    (crossingSet lineSet : Finset M.Line)
    (zetaD : Option (ThinLayer data.bounds))
    (zetaU : ThinLayer data.bounds) :
    proposition1213Y Rf hbond crossingSet lineSet zetaD zetaU ⊆
      layerSelectionMiddle Rf zetaD zetaU := by
  classical
  intro a ha
  rw [proposition1213Y, Finset.mem_biUnion] at ha
  obtain ⟨component, _, hmem⟩ := ha
  exact M.componentOfClass_subset _ component hmem

/-- The set whose components Proposition 12.13 selects consists of atoms that
survive the deletions of Definition 12.8(1). -/
theorem layerSelectionMiddle_subset {data : LayerData M}
    (Rf : data.Refinement) (zetaD : Option (ThinLayer data.bounds))
    (zetaU : ThinLayer data.bounds) :
    layerSelectionMiddle Rf zetaD zetaU ⊆ Rf.survivors := by
  cases zetaD with
  | none => exact Finset.filter_subset _ _
  | some z => exact Finset.filter_subset _ _

/-- `Y` consists of surviving atoms. -/
theorem proposition1213Y_subset_survivors {data : LayerData M}
    (Rf : data.Refinement) (hbond : M.BondOrientationWellFormed)
    (crossingSet lineSet : Finset M.Line)
    (zetaD : Option (ThinLayer data.bounds))
    (zetaU : ThinLayer data.bounds) :
    proposition1213Y Rf hbond crossingSet lineSet zetaD zetaU ⊆
      Rf.survivors :=
  (proposition1213Y_subset Rf hbond crossingSet lineSet zetaD zetaU).trans
    (layerSelectionMiddle_subset Rf zetaD zetaU)

/-- The number of connected components of `A` that no bond joins to `B`.
This is the quantity counted in Proposition 12.13(2). -/
noncomputable def layerSelectionIsolatedComponentNumber (M : RawIncidence)
    (A B : Finset M.Atom) : ℕ := by
  classical
  exact (Finset.univ.filter fun component : M.BondComponent A =>
    ∀ a ∈ M.componentOfClass A component, ∀ b ∈ B,
      ¬ M.BondAdjacent a b).card

/-- **Proposition 12.13(1)-(3)**, printed pages 143-144: each of the listed
component counts is bounded by `10 (C5*)^{-1} . rho'''`.

This is the STATEMENT of the proposition's component bounds; it is a
hypothesis, not a theorem, in this development.  Its printed proof is the
post-refining (PL) argument of the proof of (12.17) in Proposition 12.11,
which uses Proposition 12.9(3), (6) and (7), Proposition 10.4(5) and (7) and
Remark 10.5, none of which is formalized.  "The number of components of `M`"
is read as the number of components of the refined molecule, that is of the
atoms surviving Definition 12.8(1). -/
structure Proposition1213Bounds {data : LayerData M}
    {hbond : M.BondOrientationWellFormed} {Rf : data.Refinement} {gamma : ℕ}
    {K : LayerSelectionConstants}
    (sel : Definition1212 data hbond Rf gamma K) : Prop where
  /-- (1): the number of components of `M`. -/
  components_all : (M.bondComponentNumber Rf.survivors : ℝ) ≤
    10 * K.cFive⁻¹ * (sel.rhoThird : ℝ)
  /-- (1): the number of components of `M~_>zU`. -/
  components_above_zetaU :
    (M.bondComponentNumber (Rf.atomsThinIoi sel.upper.zetaU) : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ)
  /-- (1): the number of components of `M~_>zD`. -/
  components_above_zetaD :
    (M.bondComponentNumber (layerSelectionAboveZetaD Rf sel.zetaD) : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ)
  /-- (1): the number of components of `M~_zU`. -/
  components_at_zetaU :
    (M.bondComponentNumber (Rf.atomsAtThin sel.upper.zetaU) : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ)
  /-- (1): the number of components of `M~_[zD:zU]`. -/
  components_closed :
    (M.bondComponentNumber
      (layerSelectionClosedBelow Rf sel.zetaD sel.upper.zetaU) : ℝ) ≤
        10 * K.cFive⁻¹ * (sel.rhoThird : ℝ)
  /-- (1): the number of components of `M~_(zD:zU]`. -/
  components_half_open :
    (M.bondComponentNumber
      (layerSelectionHalfOpenBelow Rf sel.zetaD sel.upper.zetaU) : ℝ) ≤
        10 * K.cFive⁻¹ * (sel.rhoThird : ℝ)
  /-- (2): the number of components of `M~_zD` that no bond joins to
  `M~_zU` union `M~_(zD:zU)`. -/
  components_isolated_at_zetaD :
    (layerSelectionIsolatedComponentNumber M
      (layerSelectionAtZetaD Rf sel.zetaD)
      (Rf.atomsAtThin sel.upper.zetaU ∪
        layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU) : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ)
  /-- (3): the number of components of `M~_(zD:zU) \ Y`. -/
  components_middle_without_Y :
    (M.bondComponentNumber
      (layerSelectionMiddle Rf sel.zetaD sel.upper.zetaU \
        proposition1213Y Rf hbond (data.linesCrossingAt sel.upper.layerBelow)
          sel.upper.lineSet sel.zetaD sel.upper.zetaU) : ℝ) ≤
      10 * K.cFive⁻¹ * (sel.rhoThird : ℝ)

end RawIncidence

end Boltzmann.Molecule
