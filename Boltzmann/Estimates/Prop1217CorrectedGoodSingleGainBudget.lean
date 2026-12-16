module

public import Boltzmann.Estimates.Prop1217ActualRefinementChargeSurvival
public import Boltzmann.Molecule.Cutting.Prop123Run
public import Boltzmann.Molecule.InitialGainWeight

/-!
# One selected initial-gain factor pays both half charges

Each newly corrected-good position contains the port of an actual selected
original bottom end. Sound component disjointness and uniqueness of that
bottom port make the chosen bottom ends distinct. Thus the increase in the
good count is at most the cardinality of the same selected gain set.
One epsilon^upsilon per selected end then reserves upsilon/2 for this
increase and upsilon/2 for an independently produced unary selection.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- On a real Sound output, newly corrected-good positions inject into the
same original selected bottom ends. The old count uses this output's support. -/
theorem q1217_corrected_good_count_le_single_gain {data : MoleculeData} {d : ℕ}
    (wf : data.WellFormed) (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence)
    (s : OperationTree.State data.incidence (Definition94Variables d data.incidence))
    (sound : s.molecule.Sound) :
    (q1217ActualRefinementGoodPositions gain ctx s).card ≤
      ({ ctx with restriction := s.restriction } : GoodnessContext d data.incidence).goodCount
        s.molecule + gain.ends.card := by
  let context : GoodnessContext d data.incidence := { ctx with restriction := s.restriction }
  let old := context.goodIndices s.molecule
  let corrected := q1217ActualRefinementGoodPositions gain ctx s
  let newOnly := corrected \ old
  have hasWitness (i : newOnly) :
      ∃ (X : data.incidence.CutComponent) (bottom : gain.ends) (port : data.incidence.Port),
        s.molecule[i.val]? = some X ∧
          data.incidence.portEdge port = bottom.val.1 ∧
          data.incidence.portAtom port ∈ X.atoms := by
    have inCorrected := (Finset.mem_sdiff.mp i.property).1
    have notOld := (Finset.mem_sdiff.mp i.property).2
    dsimp only [corrected, q1217ActualRefinementGoodPositions] at inCorrected
    obtain ⟨X, atX, good⟩ := (Finset.mem_filter.mp inCorrected).2
    have noOld : ¬ context.IsGood (s.molecule.take i.val) X := by
      intro oldGood
      apply notOld
      dsimp only [old, GoodnessContext.goodIndices]
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp inCorrected).1, X, atX, oldGood⟩
    rcases good with oldGood | ⟨_, atGain⟩
    · exact (noOld oldGood).elim
    · obtain ⟨bottom, member, port, atBottom, inAtoms⟩ := atGain
      exact ⟨X, ⟨bottom, member⟩, port, atX, atBottom, inAtoms⟩
  choose component bottom port atComponent atBottom atAtoms using hasWitness
  have injective : Function.Injective bottom := by
    intro first second same
    by_contra different
    have distinct : first.val ≠ second.val := by
      intro equal
      exact different (Subtype.ext equal)
    have samePort := InitialGainGoodness.port_unique wf (bottom first).val
      (atBottom first) (by rw [same]; exact atBottom second)
    have apart := sound.disjoint first.val second.val distinct (component first) (component second)
      (atComponent first) (atComponent second)
    exact Finset.disjoint_left.mp apart (atAtoms first) (samePort.symm ▸ atAtoms second)
  have bound := Fintype.card_le_of_injective bottom injective
  have newBound : newOnly.card ≤ gain.ends.card := by
    simpa only [Fintype.card_coe] using bound
  have oldCard : old.card = context.goodCount s.molecule :=
    (context.goodCount_eq_card_goodIndices s.molecule).symm
  calc
    corrected.card ≤ newOnly.card + old.card :=
      Finset.card_le_card_sdiff_add_card
    _ ≤ gain.ends.card + old.card := Nat.add_le_add_right newBound _
    _ = context.goodCount s.molecule + gain.ends.card := by rw [oldCard, Nat.add_comm]

/-- The SAME gain factor pays half an upsilon for every newly corrected-good
position and half an upsilon for every actual selected unary. Four is retained
as the same count on both sides; no corrected-count budget is an input. -/
theorem q1217_corrected_good_single_gain_factor_budget {data : MoleculeData} {d : ℕ}
    (wf : data.WellFormed) (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence)
    (s : OperationTree.State data.incidence (Definition94Variables d data.incidence))
    (sound : s.molecule.Sound) (positive : 0 < ctx.epsilon) (small : ctx.epsilon ≤ 1)
    (four unary : ℕ) (unaryBound : unary ≤ gain.ends.card) :
    Real.rpow ctx.epsilon
        (proposition1217Gain d
          (({ ctx with restriction := s.restriction } :
            GoodnessContext d data.incidence).goodCount s.molecule) four) *
      gain.factor d ctx.epsilon ≤
        Real.rpow ctx.epsilon
          (proposition1217Gain d (q1217ActualRefinementGoodPositions gain ctx s).card four +
            upsilon d / 2 * (unary : ℝ)) := by
  have correctedBound := q1217_corrected_good_count_le_single_gain wf gain ctx s sound
  have correctedReal : ((q1217ActualRefinementGoodPositions gain ctx s).card : ℝ) ≤
      (({ ctx with restriction := s.restriction } :
        GoodnessContext d data.incidence).goodCount s.molecule : ℝ) +
          (gain.ends.card : ℝ) := by
    exact_mod_cast correctedBound
  have unaryReal : (unary : ℝ) ≤ (gain.ends.card : ℝ) := by exact_mod_cast unaryBound
  have halfNonnegative : 0 ≤ upsilon d / 2 :=
    div_nonneg (upsilon_pos d).le (by norm_num)
  have correctedHalf := mul_le_mul_of_nonneg_left correctedReal halfNonnegative
  have unaryHalf := mul_le_mul_of_nonneg_left unaryReal halfNonnegative
  have exponent :
      proposition1217Gain d (q1217ActualRefinementGoodPositions gain ctx s).card four +
        upsilon d / 2 * (unary : ℝ) ≤
      proposition1217Gain d
        (({ ctx with restriction := s.restriction } :
          GoodnessContext d data.incidence).goodCount s.molecule) four +
            upsilon d * (gain.ends.card : ℝ) := by
    dsimp only [proposition1217Gain]
    linarith
  have factor : gain.factor d ctx.epsilon =
      Real.rpow ctx.epsilon (upsilon d * (gain.ends.card : ℝ)) :=
    gain.factor_eq_rpow d positive
  calc
    _ = Real.rpow ctx.epsilon
        (proposition1217Gain d
          (({ ctx with restriction := s.restriction } :
            GoodnessContext d data.incidence).goodCount s.molecule) four +
              upsilon d * (gain.ends.card : ℝ)) := by
      rw [factor]
      exact (Real.rpow_add positive _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge positive small exponent

end
end Boltzmann.HardSphere
