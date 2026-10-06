module

public import Boltzmann.Molecule.Definition818ActualTerminalPrefixBoundary

/-!
# Literal free/fixed block charts for actual earlier-terminal prefixes

Formalization of Definition 8.16 and Remark 8.17, locked
arXiv:2408.07818v3, printed page 74. A free terminal's earlier coordinates
are exactly its free-child prefix. A fixed terminal's earlier coordinates
are ALL free-child terminal states followed by its fixed-child prefix.

The actual prefix boundary reader commutes with these charts. In the fixed
case its anchor is reconstructed from the same supplied complete free
tuple. No independent boundary, atom-only index, omitted empty component,
measure law, probability normalization, or integration interchange is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalPrefixCutChart

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality
open ActualTerminalPrefixBoundary GeneralCutFreeFixedParameters
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutAnchoredIntegral
open MoleculeData.GeneralCutOrderedCoordinates

noncomputable section

variable {data : MoleculeData} {wellFormed : data.WellFormed}
  (selection : Finset data.incidence.Atom)
  (free : CutTree (generalCutOutputData data wellFormed selection true)
    (generalCutOutputData_wellFormed data wellFormed selection true))
  (fixed : CutTree (generalCutOutputData data wellFormed selection false)
    (generalCutOutputData_wellFormed data wellFormed selection false))

private theorem inr_before_iff (earlier terminal : TerminalComponent fixed) :
    terminalEquivFin (.cut selection free fixed) (Sum.inr earlier) <
        terminalEquivFin (.cut selection free fixed) (Sum.inr terminal) ↔
      terminalEquivFin fixed earlier < terminalEquivFin fixed terminal := by
  change terminalCount free + (terminalEquivFin fixed earlier).val <
      terminalCount free + (terminalEquivFin fixed terminal).val ↔
    (terminalEquivFin fixed earlier).val < (terminalEquivFin fixed terminal).val
  exact Nat.add_lt_add_iff_left

/-- Before a free terminal, the literal global prefix is precisely the
free child's earlier prefix; no fixed-child terminal can occur there. -/
def prefixCutFreeEquiv (d : ℕ) (terminal : TerminalComponent free) :
    TerminalPrefixInputs (.cut selection free fixed) d (Sum.inl terminal) ≃ᵐ
      TerminalPrefixInputs free d terminal where
  toFun inputs earlier := inputs ⟨Sum.inl earlier.val, earlier.property⟩
  invFun inputs earlier := by
    rcases earlier with ⟨part, before⟩
    cases part with
    | inl part => exact inputs ⟨part, before⟩
    | inr part =>
        exact False.elim ((not_lt_of_ge
          (free_before_fixed selection free fixed terminal part).le) before)
  left_inv inputs := by
    funext earlier
    rcases earlier with ⟨part, before⟩
    cases part with
    | inl part => rfl
    | inr part =>
        exact False.elim ((not_lt_of_ge
          (free_before_fixed selection free fixed terminal part).le) before)
  right_inv inputs := by
    funext earlier
    rfl
  measurable_toFun := by
    apply measurable_pi_lambda
    intro earlier
    exact measurable_pi_apply (⟨Sum.inl earlier.val, earlier.property⟩ :
      {part : TerminalComponent (.cut selection free fixed) //
        terminalEquivFin (.cut selection free fixed) part <
          terminalEquivFin (.cut selection free fixed) (Sum.inl terminal)})
  measurable_invFun := by
    apply measurable_pi_lambda
    rintro ⟨part, before⟩
    cases part with
    | inl part => exact measurable_pi_apply (⟨part, before⟩ :
        {earlier : TerminalComponent free //
          terminalEquivFin free earlier < terminalEquivFin free terminal})
    | inr part =>
        exact False.elim ((not_lt_of_ge
          (free_before_fixed selection free fixed terminal part).le) before)

/-- Restriction of an arbitrary full tuple commutes with the free chart. -/
theorem prefixCutFreeEquiv_restrict (d : ℕ) (terminal : TerminalComponent free)
    (inputs : (part : TerminalComponent (.cut selection free fixed)) →
      Definition73RealAssociatedVariables d
        (terminalData (.cut selection free fixed) part).incidence) :
    prefixCutFreeEquiv selection free fixed d terminal
        (terminalPrefixRestrict (.cut selection free fixed) d (Sum.inl terminal) inputs) =
      terminalPrefixRestrict free d terminal (fun part => inputs (Sum.inl part)) := rfl

/-- The inverse free chart restores each SAME literal earlier coordinate. -/
theorem prefixCutFreeEquiv_symm_apply_inl (d : ℕ) (terminal : TerminalComponent free)
    (inputs : TerminalPrefixInputs free d terminal)
    (earlier : {part : TerminalComponent free //
      terminalEquivFin free part < terminalEquivFin free terminal}) :
    (prefixCutFreeEquiv selection free fixed d terminal).symm inputs
        ⟨Sum.inl earlier.val, earlier.property⟩ = inputs earlier := rfl

/-- Before a fixed terminal, every free terminal is already available,
along with exactly the strictly earlier fixed-child coordinates. -/
def prefixCutFixedEquiv (d : ℕ) (terminal : TerminalComponent fixed) :
    TerminalPrefixInputs (.cut selection free fixed) d (Sum.inr terminal) ≃ᵐ
      (((part : TerminalComponent free) →
        Definition73RealAssociatedVariables d (terminalData free part).incidence) ×
        TerminalPrefixInputs fixed d terminal) where
  toFun inputs :=
    (fun part => inputs ⟨Sum.inl part,
        free_before_fixed selection free fixed part terminal⟩,
      fun earlier => inputs ⟨Sum.inr earlier.val,
        (inr_before_iff selection free fixed earlier.val terminal).mpr earlier.property⟩)
  invFun inputs earlier := by
    rcases earlier with ⟨part, before⟩
    cases part with
    | inl part => exact inputs.1 part
    | inr part =>
        exact inputs.2 ⟨part, (inr_before_iff selection free fixed part terminal).mp before⟩
  left_inv inputs := by
    funext earlier
    rcases earlier with ⟨part, before⟩
    cases part with
    | inl part => rfl
    | inr part => rfl
  right_inv inputs := by
    apply Prod.ext
    · funext part
      rfl
    · funext earlier
      rfl
  measurable_toFun := by
    apply Measurable.prodMk
    · apply measurable_pi_lambda
      intro part
      exact measurable_pi_apply
        (⟨Sum.inl part, free_before_fixed selection free fixed part terminal⟩ :
          {earlier : TerminalComponent (.cut selection free fixed) //
            terminalEquivFin (.cut selection free fixed) earlier <
              terminalEquivFin (.cut selection free fixed) (Sum.inr terminal)})
    · apply measurable_pi_lambda
      intro earlier
      exact measurable_pi_apply (⟨Sum.inr earlier.val,
        (inr_before_iff selection free fixed earlier.val terminal).mpr earlier.property⟩ :
          {part : TerminalComponent (.cut selection free fixed) //
            terminalEquivFin (.cut selection free fixed) part <
              terminalEquivFin (.cut selection free fixed) (Sum.inr terminal)})
  measurable_invFun := by
    apply measurable_pi_lambda
    rintro ⟨part, before⟩
    cases part with
    | inl part => exact (measurable_pi_apply part).comp measurable_fst
    | inr part =>
        exact (measurable_pi_apply
          (⟨part, (inr_before_iff selection free fixed part terminal).mp before⟩ :
            {earlier : TerminalComponent fixed //
              terminalEquivFin fixed earlier < terminalEquivFin fixed terminal})).comp measurable_snd

/-- Restriction exposes all actual free states and only earlier fixed states. -/
theorem prefixCutFixedEquiv_restrict (d : ℕ) (terminal : TerminalComponent fixed)
    (inputs : (part : TerminalComponent (.cut selection free fixed)) →
      Definition73RealAssociatedVariables d
        (terminalData (.cut selection free fixed) part).incidence) :
    prefixCutFixedEquiv selection free fixed d terminal
        (terminalPrefixRestrict (.cut selection free fixed) d (Sum.inr terminal) inputs) =
      ((fun part => inputs (Sum.inl part)),
        terminalPrefixRestrict fixed d terminal (fun part => inputs (Sum.inr part))) := rfl

/-- The inverse fixed chart retains EVERY free terminal coordinate. -/
theorem prefixCutFixedEquiv_symm_apply_inl (d : ℕ) (terminal : TerminalComponent fixed)
    (inputs : ((part : TerminalComponent free) →
        Definition73RealAssociatedVariables d (terminalData free part).incidence) ×
      TerminalPrefixInputs fixed d terminal) (part : TerminalComponent free) :
    (prefixCutFixedEquiv selection free fixed d terminal).symm inputs
        ⟨Sum.inl part, free_before_fixed selection free fixed part terminal⟩ =
      inputs.1 part := rfl

/-- The inverse fixed chart retains each exact earlier fixed coordinate. -/
theorem prefixCutFixedEquiv_symm_apply_inr (d : ℕ) (terminal : TerminalComponent fixed)
    (inputs : ((part : TerminalComponent free) →
        Definition73RealAssociatedVariables d (terminalData free part).incidence) ×
      TerminalPrefixInputs fixed d terminal)
    (earlier : {part : TerminalComponent fixed //
      terminalEquivFin fixed part < terminalEquivFin fixed terminal}) :
    (prefixCutFixedEquiv selection free fixed d terminal).symm inputs
        ⟨Sum.inr earlier.val,
          (inr_before_iff selection free fixed earlier.val terminal).mpr earlier.property⟩ =
      inputs.2 earlier := rfl

/-- The free prefix reader uses exactly its inherited original boundary. -/
theorem terminalPrefixFixedParameters_cut_inl (d : ℕ) (terminal : TerminalComponent free)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (earlierInputs : TerminalPrefixInputs (.cut selection free fixed) d (Sum.inl terminal)) :
    terminalPrefixFixedParameters (.cut selection free fixed) d (Sum.inl terminal)
        originalFixed earlierInputs =
      terminalPrefixFixedParameters free d terminal
        (generalCutFreeFixedParameters data wellFormed selection d originalFixed)
        (prefixCutFreeEquiv selection free fixed d terminal earlierInputs) := by
  let allInputs := terminalPrefixExtend (.cut selection free fixed) d
    (Sum.inl terminal) earlierInputs
  have sameEarlier : terminalPrefixRestrict free d terminal
      (fun part => allInputs (Sum.inl part)) =
      prefixCutFreeEquiv selection free fixed d terminal earlierInputs := by
    funext earlier
    exact terminalPrefixExtend_apply_before (.cut selection free fixed) d
      (Sum.inl terminal) earlierInputs (Sum.inl earlier.val) earlier.property
  have readback := terminalPrefixFixedParameters_restrict free d terminal
    (generalCutFreeFixedParameters data wellFormed selection d originalFixed)
    (fun part => allInputs (Sum.inl part))
  rw [sameEarlier] at readback
  exact readback.symm

/-- The fixed prefix reader anchors to the reconstructed SAME complete
free tuple supplied by the global earlier prefix, never an independent input. -/
theorem terminalPrefixFixedParameters_cut_inr (d : ℕ) (terminal : TerminalComponent fixed)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (earlierInputs : TerminalPrefixInputs (.cut selection free fixed) d (Sum.inr terminal)) :
    terminalPrefixFixedParameters (.cut selection free fixed) d (Sum.inr terminal)
        originalFixed earlierInputs =
      terminalPrefixFixedParameters fixed d terminal
        (generalCutOutputFixedParameters data wellFormed selection d false
          (generalCutAnchoredParameters data wellFormed selection d originalFixed
            ((terminalMeasurableEquiv free d).symm
              (prefixCutFixedEquiv selection free fixed d terminal earlierInputs).1)))
        (prefixCutFixedEquiv selection free fixed d terminal earlierInputs).2 := by
  let allInputs := terminalPrefixExtend (.cut selection free fixed) d
    (Sum.inr terminal) earlierInputs
  have sameFree : (fun part => allInputs (Sum.inl part)) =
      (prefixCutFixedEquiv selection free fixed d terminal earlierInputs).1 := by
    funext part
    exact terminalPrefixExtend_apply_before (.cut selection free fixed) d
      (Sum.inr terminal) earlierInputs (Sum.inl part)
      (free_before_fixed selection free fixed part terminal)
  have sameEarlier : terminalPrefixRestrict fixed d terminal
      (fun part => allInputs (Sum.inr part)) =
      (prefixCutFixedEquiv selection free fixed d terminal earlierInputs).2 := by
    funext earlier
    exact terminalPrefixExtend_apply_before (.cut selection free fixed) d
      (Sum.inr terminal) earlierInputs (Sum.inr earlier.val)
      ((inr_before_iff selection free fixed earlier.val terminal).mpr earlier.property)
  let childFixed := generalCutOutputFixedParameters data wellFormed selection d false
    (generalCutAnchoredParameters data wellFormed selection d originalFixed
      ((terminalMeasurableEquiv free d).symm
        (prefixCutFixedEquiv selection free fixed d terminal earlierInputs).1))
  have readback := terminalPrefixFixedParameters_restrict fixed d terminal childFixed
    (fun part => allInputs (Sum.inr part))
  rw [sameEarlier] at readback
  change terminalFixedParameters fixed d
      (generalCutOutputFixedParameters data wellFormed selection d false
        (generalCutAnchoredParameters data wellFormed selection d originalFixed
          ((terminalMeasurableEquiv free d).symm (fun part => allInputs (Sum.inl part)))))
      (fun part => allInputs (Sum.inr part)) terminal = _
  rw [sameFree]
  exact readback.symm

end

end Boltzmann.Molecule.ActualTerminalPrefixCutChart
