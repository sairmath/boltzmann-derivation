module

public import Boltzmann.Molecule.Cutting.Prop1217

/-!
# Proposition 12.18: the numerical estimates in Stages 1--6

Locked source: arXiv:2408.07818v3, printed pages 166--169, together with
`hints/Explanation.pdf`, item 2. The finite sets below retain their elements:
the estimate for surviving connections follows from `E \ lost ⊆ E'`, not
from an assumed inequality between unrelated cardinalities.

The exceptional set in Stage 4 includes connections which remain present
but cease to be good. It is therefore called `lost`, rather than `broken`.
The structural assertions that surviving connections stay good, the charge
bounds on the exceptional sets, and the actual cutting algorithms remain
inputs to these estimates. These lemmas do not construct a cutting.

All constant conditions needed to pass from the exact loss to the printed
fractions are displayed. They are not fields of
`proposition1217Prop1218Input`, which currently permits arbitrary real
constants. In particular, this file does not discharge
`proposition1217Prop1218Obligation` or remove the consumers' `hobl`.

For Stage 6 we retain the full-component and `mu` losses: the available
inequalities imply `rho3 / 35 - (full + mu) / 5`, not `rho3 / 35` without a
loss. The final gain estimate and its constant condition keep these terms.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-! ## Actual finite sets of surviving connections -/

/-- Every element of `E` either survives in `E'` or belongs to the actual
exceptional set. New elements of `E'` cause no difficulty. -/
theorem proposition1218_card_le_survivors_add_lost
    {α : Type*} [DecidableEq α] {E lost E' : Finset α}
    (survive : E \ lost ⊆ E') :
    E.card ≤ E'.card + lost.card := by
  have cover : E ⊆ E' ∪ lost := by
    intro e he
    by_cases hlost : e ∈ lost
    · exact Finset.mem_union_right E' hlost
    · exact Finset.mem_union_left lost (survive (Finset.mem_sdiff.mpr ⟨he, hlost⟩))
  exact (Finset.card_le_card cover).trans (Finset.card_union_le E' lost)

/-- The real-valued loss estimate is proved from finite-set retention. -/
theorem proposition1218_surviving_card_lower
    {α : Type*} [DecidableEq α] {E lost E' : Finset α}
    (survive : E \ lost ⊆ E') :
    (E.card : ℝ) - (lost.card : ℝ) ≤ (E'.card : ℝ) := by
  have hcard : (E.card : ℝ) ≤ (E'.card : ℝ) + (lost.card : ℝ) := by
    exact_mod_cast proposition1218_card_le_survivors_add_lost survive
  linarith

/-- The set of all good UD connections of the actual surviving UD object. -/
noncomputable def proposition1218GoodUDConnections (M : RawIncidence)
    (U : M.proposition1217UD) : Finset M.Edge := by
  classical
  exact M.edgeFinset.filter (M.proposition1217IsGoodUDConnection U)

/-- Retention of good connections produces a lower bound for the actual
good-connection set after the cutting. The proof does not identify two
different edges, or silently count a no-longer-good connection. -/
theorem proposition1218_goodUDConnections_lower (M : RawIncidence)
    {U' : M.proposition1217UD} {E lost : Finset M.Edge}
    (remainGood : ∀ e ∈ E, e ∉ lost → M.proposition1217IsGoodUDConnection U' e) :
    (E.card : ℝ) - (lost.card : ℝ) ≤
      ((M.proposition1218GoodUDConnections U').card : ℝ) := by
  classical
  apply proposition1218_surviving_card_lower
  intro e he
  obtain ⟨hE, hnotLost⟩ := Finset.mem_sdiff.mp he
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ e, remainGood e hE hnotLost⟩

/-! ## Stage 1: equation (13.15) -/

/-- Cutting a set of two-connections loses at most two good connections per
cut atom. This is the exact first inequality in (13.15). -/
theorem proposition1218_stageOne_exact
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    {E lost E' : Finset α} {twoConnections : Finset β} {rho3 : ℝ}
    (survive : E \ lost ⊆ E')
    (initial : rho3 / 4 ≤ (E.card : ℝ))
    (charge : lost.card ≤ 2 * twoConnections.card) :
    rho3 / 4 - 2 * (twoConnections.card : ℝ) ≤ (E'.card : ℝ) := by
  have hretained := proposition1218_surviving_card_lower survive
  have hcharge : (lost.card : ℝ) ≤ 2 * (twoConnections.card : ℝ) := by
    exact_mod_cast charge
  linarith

/-- The second inequality in (13.15), with its exact required smallness
condition. No sign or hierarchy assumption is hidden in `cTwo`. -/
theorem proposition1218_stageOne_bound
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    {E lost E' : Finset α} {twoConnections : Finset β} {rho3 cTwo : ℝ}
    (survive : E \ lost ⊆ E')
    (initial : rho3 / 4 ≤ (E.card : ℝ))
    (charge : lost.card ≤ 2 * twoConnections.card)
    (small : (twoConnections.card : ℝ) ≤ cTwo⁻¹ * rho3)
    (constants : 2 * cTwo⁻¹ * rho3 ≤ rho3 / 20) :
    rho3 / 5 ≤ (E'.card : ℝ) := by
  have hexact := proposition1218_stageOne_exact survive initial charge
  linarith

/-! ## Stage 3: equations (13.18)--(13.19) -/

/-- An explicit value for the unspecified `C` in (13.18), using
`#ovcp(Z) ≤ #ovcp(Z0) + |Y|` and `|Y| ≤ 10 cTwo⁻¹ rho3`. -/
noncomputable def proposition1218SelectLossCoefficient (d : ℕ) : ℝ :=
  10 * (3 * (10 / upsilon d) ^ 4 + 40)

/-- The numerical part of (13.18). The same bound applies both to lost UD
connections and to the contribution of SELECT to the number of fours,
once their separate charge bounds from Proposition 13.11 are supplied. -/
theorem proposition1218_stageThree_select_bound {d z z0 y cost : ℕ}
    {rho3 cTwo : ℝ}
    (components : z ≤ z0 + y)
    (smallZ : (z0 : ℝ) ≤ (10 / upsilon d) ^ 4 * cTwo⁻¹ * rho3)
    (smallY : (y : ℝ) ≤ 10 * cTwo⁻¹ * rho3)
    (charge : cost ≤ 10 * (3 * z + y)) :
    (cost : ℝ) ≤ proposition1218SelectLossCoefficient d * cTwo⁻¹ * rho3 := by
  have hcomponents : (z : ℝ) ≤ (z0 : ℝ) + (y : ℝ) := by
    exact_mod_cast components
  have hcharge : (cost : ℝ) ≤ 10 * (3 * (z : ℝ) + (y : ℝ)) := by
    exact_mod_cast charge
  unfold proposition1218SelectLossCoefficient
  nlinarith only [hcomponents, hcharge, smallZ, smallY]

/-- The exact retained count in (13.19), with the SELECT loss visible. -/
theorem proposition1218_stageThree_exact
    {α : Type*} [DecidableEq α] {E lost E' : Finset α}
    {d z z0 y : ℕ} {rho3 cTwo : ℝ}
    (survive : E \ lost ⊆ E')
    (initial : rho3 / 5 ≤ (E.card : ℝ))
    (components : z ≤ z0 + y)
    (smallZ : (z0 : ℝ) ≤ (10 / upsilon d) ^ 4 * cTwo⁻¹ * rho3)
    (smallY : (y : ℝ) ≤ 10 * cTwo⁻¹ * rho3)
    (charge : lost.card ≤ 10 * (3 * z + y)) :
    rho3 / 5 - proposition1218SelectLossCoefficient d * cTwo⁻¹ * rho3 ≤
      (E'.card : ℝ) := by
  have hretained := proposition1218_surviving_card_lower survive
  have hcharge := proposition1218_stageThree_select_bound components smallZ smallY charge
  linarith

/-- The last inequality in (13.19) consumes exactly the displayed
smallness condition on the SELECT loss. -/
theorem proposition1218_stageThree_bound
    {α : Type*} [DecidableEq α] {E lost E' : Finset α}
    {d z z0 y : ℕ} {rho3 cTwo : ℝ}
    (survive : E \ lost ⊆ E')
    (initial : rho3 / 5 ≤ (E.card : ℝ))
    (components : z ≤ z0 + y)
    (smallZ : (z0 : ℝ) ≤ (10 / upsilon d) ^ 4 * cTwo⁻¹ * rho3)
    (smallY : (y : ℝ) ≤ 10 * cTwo⁻¹ * rho3)
    (charge : lost.card ≤ 10 * (3 * z + y))
    (constants : proposition1218SelectLossCoefficient d * cTwo⁻¹ * rho3 ≤ rho3 / 30) :
    rho3 / 6 ≤ (E'.card : ℝ) := by
  have hexact := proposition1218_stageThree_exact survive initial components smallZ smallY charge
  linarith

/-! ## Stage 4: equation (13.20) -/

/-- Cases (i)--(ii) lose no good connections; case (iii) loses at most two
per removed full upper component. The exceptional set includes a connection
that becomes not-good without being cut. -/
theorem proposition1218_stageFour_exact
    {α : Type*} [DecidableEq α] {E lost E' : Finset α}
    {fullUpper : ℕ} {rho3 cFive : ℝ}
    (survive : E \ lost ⊆ E')
    (initial : rho3 / 6 ≤ (E.card : ℝ))
    (charge : lost.card ≤ 2 * fullUpper)
    (fullBound : (fullUpper : ℝ) ≤ 10 * cFive⁻¹ * rho3) :
    rho3 / 6 - 20 * cFive⁻¹ * rho3 ≤ (E'.card : ℝ) := by
  have hretained := proposition1218_surviving_card_lower survive
  have hcharge : (lost.card : ℝ) ≤ 2 * (fullUpper : ℝ) := by
    exact_mod_cast charge
  linarith

/-- The final inequality in (13.20), with the loss threshold `rho3 / 42`
that changes the retained fraction from `1/6` to `1/7`. -/
theorem proposition1218_stageFour_bound
    {α : Type*} [DecidableEq α] {E lost E' : Finset α}
    {fullUpper : ℕ} {rho3 cFive : ℝ}
    (survive : E \ lost ⊆ E')
    (initial : rho3 / 6 ≤ (E.card : ℝ))
    (charge : lost.card ≤ 2 * fullUpper)
    (fullBound : (fullUpper : ℝ) ≤ 10 * cFive⁻¹ * rho3)
    (constants : 20 * cFive⁻¹ * rho3 ≤ rho3 / 42) :
    rho3 / 7 ≤ (E'.card : ℝ) := by
  have hexact := proposition1218_stageFour_exact survive initial charge fullBound
  linarith

/-! ## Stage 6: the gain with both losses retained -/

/-- Proposition 13.13 and (13.20) leave the full-component and `mu` losses
in the good-piece count. Dropping them would not follow from these inputs. -/
theorem proposition1218_stageSix_good_lower {ud good fullUpper mu : ℕ}
    {rho3 : ℝ}
    (connections : rho3 / 7 ≤ (ud : ℝ))
    (mainUD : (ud : ℝ) - (fullUpper : ℝ) - (mu : ℝ) ≤ 5 * (good : ℝ)) :
    rho3 / 35 - ((fullUpper : ℝ) + (mu : ℝ)) / 5 ≤ (good : ℝ) := by
  linarith

/-- The actual gain guaranteed in Stage 6, before absorbing any small
quantities in a constant. `earlierFours` is the cost of preceding stages. -/
theorem proposition1218_stageSix_gain_lower
    {d ud good four fullUpper mu earlierFours : ℕ} {rho3 : ℝ}
    (connections : rho3 / 7 ≤ (ud : ℝ))
    (mainUD : (ud : ℝ) - (fullUpper : ℝ) - (mu : ℝ) ≤ 5 * (good : ℝ))
    (fours : four ≤ fullUpper + mu + earlierFours) :
    upsilon d / 2 * (rho3 / 35 - ((fullUpper : ℝ) + (mu : ℝ)) / 5) -
        (d : ℝ) * ((fullUpper : ℝ) + (mu : ℝ) + (earlierFours : ℝ)) ≤
      proposition1217Gain d good four := by
  have hgood := proposition1218_stageSix_good_lower connections mainUD
  have hfour : (four : ℝ) ≤ (fullUpper : ℝ) + (mu : ℝ) + (earlierFours : ℝ) := by
    exact_mod_cast fours
  have hscaledGood := mul_le_mul_of_nonneg_left hgood
    (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
  have hscaledFour := mul_le_mul_of_nonneg_left hfour (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  unfold proposition1217Gain
  linarith

/-- A coefficient form of the Stage 6 gain, suitable for choosing `cFour`.
The full-component bound `a`, the small-`mu` branch bound `b`, and the
earlier-four bound `c` are separate and all losses are retained. -/
theorem proposition1218_stageSix_gain_coefficient
    {d ud good four fullUpper mu earlierFours : ℕ} {rho3 a b c : ℝ}
    (connections : rho3 / 7 ≤ (ud : ℝ))
    (mainUD : (ud : ℝ) - (fullUpper : ℝ) - (mu : ℝ) ≤ 5 * (good : ℝ))
    (fours : four ≤ fullUpper + mu + earlierFours)
    (fullBound : (fullUpper : ℝ) ≤ a * rho3)
    (muBound : (mu : ℝ) ≤ b * rho3)
    (earlierBound : (earlierFours : ℝ) ≤ c * rho3) :
    (upsilon d / 2 * (1 / 35 - (a + b) / 5) - (d : ℝ) * (a + b + c)) * rho3 ≤
      proposition1217Gain d good four := by
  have hgood := proposition1218_stageSix_good_lower connections mainUD
  have hgood' : (1 / 35 - (a + b) / 5) * rho3 ≤ (good : ℝ) := by
    nlinarith only [hgood, fullBound, muBound]
  have hfour : (four : ℝ) ≤ (fullUpper : ℝ) + (mu : ℝ) + (earlierFours : ℝ) := by
    exact_mod_cast fours
  have hfour' : (four : ℝ) ≤ (a + b + c) * rho3 := by
    nlinarith only [hfour, fullBound, muBound, earlierBound]
  have hscaledGood := mul_le_mul_of_nonneg_left hgood'
    (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
  have hscaledFour := mul_le_mul_of_nonneg_left hfour' (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  unfold proposition1217Gain
  nlinarith only [hscaledGood, hscaledFour]

/-- Equation (12.26) follows from the Stage 6 counts once the explicitly
displayed net coefficient dominates `cFour⁻¹`. This is a numerical theorem,
not a producer of the counts or the complete elementary cutting. -/
theorem proposition1218_stageSix_equation1226
    {d ud good four fullUpper mu earlierFours : ℕ} {rho3 a b c cFour : ℝ}
    (rho_nonneg : 0 ≤ rho3)
    (connections : rho3 / 7 ≤ (ud : ℝ))
    (mainUD : (ud : ℝ) - (fullUpper : ℝ) - (mu : ℝ) ≤ 5 * (good : ℝ))
    (fours : four ≤ fullUpper + mu + earlierFours)
    (fullBound : (fullUpper : ℝ) ≤ a * rho3)
    (muBound : (mu : ℝ) ≤ b * rho3)
    (earlierBound : (earlierFours : ℝ) ≤ c * rho3)
    (constants : cFour⁻¹ ≤
      upsilon d / 2 * (1 / 35 - (a + b) / 5) - (d : ℝ) * (a + b + c)) :
    proposition1217Equation1226 d good four cFour rho3 := by
  exact (mul_le_mul_of_nonneg_right constants rho_nonneg).trans
    (proposition1218_stageSix_gain_coefficient connections mainUD fours fullBound muBound earlierBound)

/-! ## Recovering the printed fraction from the exact Stage 4 remainder

The preceding Stage 6 bounds start from the weakened `rho3 / 7` estimate.
For the printed (13.23), the exact Stage 4 estimate has enough additional
room: `1/6 - 1/7 = 1/42`. The next lemmas use that room to absorb both
the full-component bound and the small-`mu` branch. Thus (13.23) does not
need to change; its proof must retain the first inequality in (13.20).
-/

/-- The exact Stage 4 remainder implies the printed `rho3 / 35` in
(13.23), provided the combined loss is at most `rho3 / 42`. The coefficient
`30` is the Stage 4 loss `20` plus the full-upper-component bound `10`. -/
theorem proposition1218_stageSix_good_lower_of_stageFour_exact
    {ud good fullUpper mu : ℕ} {rho3 cFive b : ℝ}
    (connections : rho3 / 6 - 20 * cFive⁻¹ * rho3 ≤ (ud : ℝ))
    (mainUD : (ud : ℝ) - (fullUpper : ℝ) - (mu : ℝ) ≤ 5 * (good : ℝ))
    (fullBound : (fullUpper : ℝ) ≤ 10 * cFive⁻¹ * rho3)
    (muBound : (mu : ℝ) ≤ b * rho3)
    (constants : 30 * cFive⁻¹ * rho3 + b * rho3 ≤ rho3 / 42) :
    rho3 / 35 ≤ (good : ℝ) := by
  linarith

/-- The printed Stage 6 good count consumes the actual Stage 4 connection
sets. The charge uses the number of full components before Stage 4;
`full_not_increased` transports its bound to the count used by MAINUD. -/
theorem proposition1218_stageSix_good_lower_of_stageFour_survivors
    {α : Type*} [DecidableEq α] {E lost E' : Finset α}
    {good fullBefore fullUpper mu : ℕ} {rho3 cFive b : ℝ}
    (survive : E \ lost ⊆ E')
    (initial : rho3 / 6 ≤ (E.card : ℝ))
    (charge : lost.card ≤ 2 * fullBefore)
    (fullBeforeBound : (fullBefore : ℝ) ≤ 10 * cFive⁻¹ * rho3)
    (full_not_increased : fullUpper ≤ fullBefore)
    (mainUD : (E'.card : ℝ) - (fullUpper : ℝ) - (mu : ℝ) ≤ 5 * (good : ℝ))
    (muBound : (mu : ℝ) ≤ b * rho3)
    (constants : 30 * cFive⁻¹ * rho3 + b * rho3 ≤ rho3 / 42) :
    rho3 / 35 ≤ (good : ℝ) := by
  have hconnections :=
    proposition1218_stageFour_exact survive initial charge fullBeforeBound
  have hfull : (fullUpper : ℝ) ≤ (fullBefore : ℝ) := by
    exact_mod_cast full_not_increased
  exact proposition1218_stageSix_good_lower_of_stageFour_exact hconnections mainUD
    (hfull.trans fullBeforeBound) muBound constants

/-- The same estimate on the actual UD object after Stage 4: the
connection count and full-component count used by MAINUD both belong to
`U'`. Retention produces membership in its real good-connection set. -/
theorem proposition1218_stageSix_good_lower_of_actualGoodUDConnections
    (M : RawIncidence) {U' : M.proposition1217UD} {E lost : Finset M.Edge}
    {good fullBefore mu : ℕ} {rho3 cFive b : ℝ}
    (remainGood : ∀ e ∈ E, e ∉ lost → M.proposition1217IsGoodUDConnection U' e)
    (initial : rho3 / 6 ≤ (E.card : ℝ))
    (charge : lost.card ≤ 2 * fullBefore)
    (fullBeforeBound : (fullBefore : ℝ) ≤ 10 * cFive⁻¹ * rho3)
    (full_not_increased : M.proposition1217FullComponentNumber U' ≤ fullBefore)
    (mainUD : ((M.proposition1218GoodUDConnections U').card : ℝ) -
      (M.proposition1217FullComponentNumber U' : ℝ) - (mu : ℝ) ≤ 5 * (good : ℝ))
    (muBound : (mu : ℝ) ≤ b * rho3)
    (constants : 30 * cFive⁻¹ * rho3 + b * rho3 ≤ rho3 / 42) :
    rho3 / 35 ≤ (good : ℝ) := by
  classical
  have survive : E \ lost ⊆ M.proposition1218GoodUDConnections U' := by
    intro e he
    obtain ⟨hE, hnotLost⟩ := Finset.mem_sdiff.mp he
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ e, remainGood e hE hnotLost⟩
  exact proposition1218_stageSix_good_lower_of_stageFour_survivors survive initial
    charge fullBeforeBound full_not_increased mainUD muBound constants

/-! ## Stages 2 and 5: the large ov-component branch

In Stage 2, `mu` is `#ovcp(Z0)` and `threshold` is
`(10 / upsilon d)^4 * cTwo⁻¹`. In Stage 5, `mu` is the original
`#ovcp(X1)` and `threshold` is `10⁻⁶ * (upsilon d)^2`.
The count supplied by Proposition 13.7, together with the convention that
the resulting thirty-three-A pieces are good, is `mu ≤ 10 * good`.
Stage 5 additionally needs its structural proof that the relevant
ov-component count does not decrease under the preceding cuttings.

The lemmas here consume these actual numerical conclusions. They do not
assert the existence of a 3COMPUP/3COMPDN execution or its count estimates.
-/

/-- The large-ov-component assumption and the one-tenth gain from
Proposition 13.7 give the good-count lower bound used in Stages 2 and 5. -/
theorem proposition1218_threeCompBranch_good_lower
    {mu good : ℕ} {rho3 threshold : ℝ}
    (large : threshold * rho3 ≤ (mu : ℝ))
    (threeComp : (mu : ℝ) ≤ 10 * (good : ℝ)) :
    threshold / 10 * rho3 ≤ (good : ℝ) := by
  nlinarith only [large, threeComp]

/-- The common net-gain calculation for Stages 2 and 5. `full` counts the
full components charged by the branch, and `earlierFours` records the
already incurred cost, so their coefficients remain separate. -/
theorem proposition1218_threeCompBranch_gain_coefficient
    {d mu good four full earlierFours : ℕ} {rho3 threshold a c : ℝ}
    (large : threshold * rho3 ≤ (mu : ℝ))
    (threeComp : (mu : ℝ) ≤ 10 * (good : ℝ))
    (fours : four ≤ full + earlierFours)
    (fullBound : (full : ℝ) ≤ a * rho3)
    (earlierBound : (earlierFours : ℝ) ≤ c * rho3) :
    (upsilon d / 20 * threshold - (d : ℝ) * (a + c)) * rho3 ≤
      proposition1217Gain d good four := by
  have hgood := proposition1218_threeCompBranch_good_lower large threeComp
  have hfour : (four : ℝ) ≤ (full : ℝ) + (earlierFours : ℝ) := by
    exact_mod_cast fours
  have hfour' : (four : ℝ) ≤ (a + c) * rho3 := by
    nlinarith only [hfour, fullBound, earlierBound]
  have hscaledGood := mul_le_mul_of_nonneg_left hgood
    (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
  have hscaledFour := mul_le_mul_of_nonneg_left hfour' (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  unfold proposition1217Gain
  nlinarith only [hscaledGood, hscaledFour]

/-- The constant choice needed for (12.26) in either large-component
branch. This concludes only the arithmetic part of the branch. -/
theorem proposition1218_threeCompBranch_equation1226
    {d mu good four full earlierFours : ℕ} {rho3 threshold a c cFour : ℝ}
    (rho_nonneg : 0 ≤ rho3)
    (large : threshold * rho3 ≤ (mu : ℝ))
    (threeComp : (mu : ℝ) ≤ 10 * (good : ℝ))
    (fours : four ≤ full + earlierFours)
    (fullBound : (full : ℝ) ≤ a * rho3)
    (earlierBound : (earlierFours : ℝ) ≤ c * rho3)
    (constants : cFour⁻¹ ≤ upsilon d / 20 * threshold - (d : ℝ) * (a + c)) :
    proposition1217Equation1226 d good four cFour rho3 := by
  exact (mul_le_mul_of_nonneg_right constants rho_nonneg).trans
    (proposition1218_threeCompBranch_gain_coefficient large threeComp fours fullBound earlierBound)

end Boltzmann.Molecule.RawIncidence
