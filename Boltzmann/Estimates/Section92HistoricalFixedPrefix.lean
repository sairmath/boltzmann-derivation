module

public import Boltzmann.Estimates.Prop1217ActualNonweakTallyFixedStage
public import Boltzmann.Estimates.Prop1217ActualNativeCutSpine
public import Boltzmann.Molecule.Section14FixedTerminalState
public import Boltzmann.Molecule.Section14CausalNearEnvelope

/-!
# Literal terminal readers through the same chronological fixed prefix

The historical stage follows exactly the original recorded selections.
Nested native selections are their pullbacks along that stage's composed
atom decoder. Embed a terminal of the remaining actual cut spine into the
full spine and preserve its canonical data and whole-state reader.
This uses pointwise actual cut readers, not a standalone source-AE fact or
an independence premise. It is the prefix alignment needed before the
historical/direct atomic B comparison can enter the original word.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92HistoricalFixedPrefix

open Classical Boltzmann.Molecule HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open Section14CausalNearEnvelope Section14TerminalWitnessReadback

noncomputable section

/-- Pull the recorded original selections through the calculated literal atom decoder. -/
def historicalCutSelections {original : MoleculeData} {d : ℕ}
    (stage : q164ActualFixedStageData original d)
    (cuts : List (Finset original.incidence.Atom)) :
    List (Finset stage.data.incidence.Atom) :=
  cuts.map (fun A => Finset.univ.filter (fun a => stage.atomMap a ∈ A))

/-- The existing native cut spine with its exact calculated historical selections. -/
def historicalContinuationTree {original : MoleculeData} {d : ℕ}
    (stage : q164ActualFixedStageData original d)
    (cuts : List (Finset original.incidence.Atom)) : CutTree stage.data stage.wf :=
  q1217ActualNativeCutSpine stage.data stage.wf (historicalCutSelections stage cuts)

/-- At the initial stage, this is the existing original native spine,
with the recorded selections unchanged. -/
theorem historicalContinuationTree_initial (original : MoleculeData)
    (wf : original.WellFormed) (d : ℕ) (cuts : List (Finset original.incidence.Atom)) :
    historicalContinuationTree (q164ActualFixedStageData.initial original wf d) cuts =
      q1217ActualNativeCutSpine original wf cuts := by
  have selections : historicalCutSelections
      (q164ActualFixedStageData.initial original wf d) cuts = cuts := by
    unfold historicalCutSelections
    calc
      _ = cuts.map id := by
        apply List.map_congr_left
        intro A _
        ext a
        simp only [Function.id_def, Finset.mem_filter, Finset.mem_univ, true_and]
        rfl
      _ = cuts := List.map_id _
  change q1217ActualNativeCutSpine original wf _ = _
  rw [selections]

/-- The stage used by the B producer is exactly the computed prefix
stage, rather than a new source with a matching carrier. -/
theorem historicalStageOfTally_fold {d : ℕ} (original : MoleculeData)
    (wf : original.WellFormed) (T : original.incidence.proposition1217Tally) (count : ℕ) :
    ((T.steps.take count).map Prod.snd).foldl (fun current A => current.next A)
        (q164ActualFixedStageData.initial original wf d) =
      q164ActualFixedStageOfTally (d := d) original wf T count := by
  change ((T.steps.take count).map Prod.snd).foldl
      (fun current : q164ActualFixedStageData original d => fun A => current.next A)
      (q164ActualFixedStageData.initial original wf d) =
    (T.steps.take count).foldl
      (fun current : q164ActualFixedStageData original d =>
        fun entry : Finset original.incidence.Atom × Finset original.incidence.Atom =>
          current.next entry.2)
      (q164ActualFixedStageData.initial original wf d)
  rw [List.foldl_map]

private theorem historicalCutSelections_next {original : MoleculeData} {d : ℕ}
    (stage : q164ActualFixedStageData original d)
    (A : Finset original.incidence.Atom) (rest : List (Finset original.incidence.Atom)) :
    let selection := Finset.univ.filter (fun a => stage.atomMap a ∈ A)
    (historicalCutSelections stage rest).map (fun B => Finset.univ.filter (fun a =>
      (generalCutOutputAtomEquiv stage.data stage.wf selection false a).val ∈ B)) =
      historicalCutSelections (stage.next A) rest := by
  intro selection
  unfold historicalCutSelections
  rw [List.map_map]
  apply List.map_congr_left
  intro B _
  ext a
  simp only [Function.comp_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, member⟩
  · intro member
    exact (Finset.mem_filter.mp member).2

/-- The next actual free leaf and false continuation are on the same chronological spine. -/
theorem historicalContinuationTree_cons {original : MoleculeData} {d : ℕ}
    (stage : q164ActualFixedStageData original d)
    (A : Finset original.incidence.Atom) (rest : List (Finset original.incidence.Atom)) :
    let selection := Finset.univ.filter (fun a => stage.atomMap a ∈ A)
    historicalContinuationTree stage (A :: rest) =
      .cut selection
        (.leaf (generalCutOutputData stage.data stage.wf selection true)
          (generalCutOutputData_wellFormed stage.data stage.wf selection true))
        (historicalContinuationTree (stage.next A) rest) := by
  intro selection
  unfold historicalContinuationTree
  rw [show historicalCutSelections stage (A :: rest) = selection :: historicalCutSelections stage rest from rfl,
    q1217ActualNativeCutSpine]
  rw [historicalCutSelections_next]
  rfl

/-- The actual cut-output reader is the literal recorded raw output on either side. -/
theorem historical_current_output_reader (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    generalCutOutputState data wf A side
        (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic A state) =
      q1217ActualOutputState data wf A side d state := by
  apply Prod.ext
  · funext edge
    rw [generalCutOutputState_phase]
    rfl
  · funext atom
    rw [generalCutOutputState_time]
    rfl

/-- Every terminal of the actual continuation occurs in the full original
spine with the same literal canonical data and pointwise whole-state
reader. The chronological stage and all its cuts are computed. -/
theorem exists_actual_fixed_prefix_terminal_embedding
    {original : MoleculeData} {d : ℕ}
    (stage : q164ActualFixedStageData original d)
    (prior rest : List (Finset original.incidence.Atom)) :
    let after := prior.foldl (fun current A => current.next A) stage
    let full := historicalContinuationTree stage (prior ++ rest)
    let tail := historicalContinuationTree after rest
    ∃ embed : TerminalComponent tail ↪ TerminalComponent full,
      ∀ terminal,
        terminalData full (embed terminal) = terminalData tail terminal ∧
        ∀ state : Definition73AllEdgeRealAssociatedVariables d original.incidence,
          HEq (originalRead full d (embed terminal) (stage.rawReader state))
            (originalRead tail d terminal (after.rawReader state)) := by
  induction prior generalizing stage with
  | nil =>
      exact ⟨Function.Embedding.refl _, fun _ => ⟨rfl, fun _ => HEq.rfl⟩⟩
  | cons A prior ih =>
      dsimp only [List.foldl_cons, List.cons_append]
      rw [historicalContinuationTree_cons]
      obtain ⟨embed, preserved⟩ := ih (stage.next A)
      refine ⟨{ toFun := fun terminal => Sum.inr (embed terminal)
                inj' := fun _ _ same => embed.injective (Sum.inr_injective same) }, ?_⟩
      intro terminal
      refine ⟨(preserved terminal).1, ?_⟩
      intro state
      let selection := Finset.univ.filter (fun a => stage.atomMap a ∈ A)
      let free := CutTree.leaf (generalCutOutputData stage.data stage.wf selection true)
        (generalCutOutputData_wellFormed stage.data stage.wf selection true)
      let fixed := historicalContinuationTree (stage.next A) (prior ++ rest)
      have step := terminal_state_fixed_read stage.data stage.wf selection free fixed d
        (stage.rawReader state) (embed terminal)
      rw [historical_current_output_reader] at step
      have reader : originalRead (.cut selection free fixed) d (Sum.inr (embed terminal))
          (stage.rawReader state) =
        originalRead fixed d (embed terminal) ((stage.next A).rawReader state) := step
      exact (heq_of_eq reader).trans ((preserved terminal).2 state)

end

end Boltzmann.Estimates.Section92HistoricalFixedPrefix
