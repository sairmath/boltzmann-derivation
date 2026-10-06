module

public import Boltzmann.Estimates.Section14DistinctGainTerminals
public import Boltzmann.Molecule.Section14CyclicClusterBudget
public import Boltzmann.Estimates.Section14ActualChoiceTwoTree
public import Boltzmann.Molecule.OriginalNonserialCCNativeWeight

/-!
# The actual selected terminal count pays the original recollision gain

The SAME regularized Choice 2 tally and its embedded original cyclic
clusters give distinct actual gain terminals. The original exact-T cluster
cap then proves the printed rho/(10 Gamma) lower bound for that actual
terminal image. Multiplication of their paper epsilon gains retains the
original rho; no native recollision count or counting premise replaces it.
Consumer: the terminal product in (14.28), Proposition 6.1 and Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical HardSphere RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open scoped BigOperators
noncomputable section

/-- The original exact-T recollision budget is realized by distinct actual
near/far terminals of the SAME Choice 2 tally, with its exact paper gain. -/
theorem physical_choice_two_terminal_gain_count
    {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let wf := M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member)
      hasAtom member.2.2.1 (member.1.trans member.2.1.symm)
    let Q := {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster}
    ∀ {n : ℕ} (blocks : Fin n → data.incidence.proposition1217Run)
      (T : data.incidence.proposition1217Tally), T.start = Finset.univ →
      T.steps = (List.ofFn fun i => (blocks i).steps).flatten →
      (∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) →
      ∀ (index : Q ↪ Fin n)
        (refs : (q : Q) → Section14FreeReference data.incidence (blocks (index q)).steps)
        (first second : Q → data.incidence.Port)
        (pairs : (q : Q) → Section14FirstPairWitness data.incidence (blocks (index q)).steps (first q) (second q))
        (branch : Q → Fin 2),
      let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
      let atom := fun q => if branch q = 0 then (refs q).creator else (pairs q).firstAtom
      let chosen := fun q => terminalOfOriginalAtom tree (atom q)
      let selected := Finset.univ.image chosen
      let rho := (M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ : ℝ)
      Function.Injective chosen ∧ selected.card = Fintype.card Q ∧
        rho / (10 * (p.recollisionCap : ℝ)) ≤ (selected.card : ℝ) ∧
        ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon → epsilon ≤ 1 →
          (∏ _terminal ∈ selected, epsilon ^ initialLinkUpsilon d) ≤
            epsilon ^ (initialLinkUpsilon d * rho / (10 * (p.recollisionCap : ℝ))) := by
  intro data wf Q n blocks T start record shapes index refs first second pairs branch tree atom chosen selected rho
  have regular := M.section14RegularizedData_isRegular member.2.2.2.1
    (section14_exact_T_connected member) hasAtom member.2.2.1
  have actual := section14_distinct_gain_terminals data wf regular blocks T start record shapes
    index refs first second pairs branch
  have cardinal : selected.card = Fintype.card Q := actual.2
  have rhoBound := section14_exactT_rho_le_cap_mul_cyclic_clusters M member
  have clusterCard : Fintype.card Q = (Finset.univ.filter fun cluster : M.data.ExactLayerCluster M.data.layers.bounds.top =>
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster).card :=
    Fintype.card_subtype _
  rw [← clusterCard, ← cardinal] at rhoBound
  have count : rho / (10 * (p.recollisionCap : ℝ)) ≤ (selected.card : ℝ) := by
    by_cases zero : p.recollisionCap = 0
    · simp [zero]
    have positive : 0 < (p.recollisionCap : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
    apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 10) positive)).mpr
    have realBound : rho ≤ (p.recollisionCap : ℝ) * selected.card := by
      change (M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ : ℝ) ≤ _
      exact_mod_cast rhoBound
    have nonnegative : (0 : ℝ) ≤ (p.recollisionCap : ℝ) * selected.card := by positivity
    nlinarith
  refine ⟨actual.1, cardinal, count, ?_⟩
  intro d dimension epsilon positive small
  have upsilon : 0 < initialLinkUpsilon d :=
    (OriginalNonserialCCNativeWeight.paper_upsilon_range (d := d) (by omega)).1
  rw [Finset.prod_const, ← Real.rpow_mul_natCast positive.le]
  apply Real.rpow_le_rpow_of_exponent_ge positive small
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left count upsilon.le

end
end Boltzmann.Molecule.Section14ClusterPieces
