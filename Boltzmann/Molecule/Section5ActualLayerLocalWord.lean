module

public import Boltzmann.Molecule.Section5ActualLayerCollisionWord
public import Boltzmann.Molecule.LayerCutMolecule

/-!
# The actual physical layer subword on the native cut line carrier

Locked source: middle dynamics in (5.94), printed pages 58--59 of
arXiv:2408.07818v3. Every letter of the already constructed actual layer
subword lies in the original occurring-line carrier. The actual native
cut-line equivalence therefore gives its local letter, retaining both
ordered particle identities and the actual contact selector.

Double coordinate updates commute with the genuine line inclusion. Their
chronological gates and complete word outputs consequently commute as well.
The result reads the two actual physical endpoints in native layer-cut
coordinates, with the original clock origin and strict incoming convention.
No local word, output identity, target dynamics or orbit bijection is given.
Identification with selected prescribed layer flows remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction.Section5LocalLayerWord
open Classical Set
open scoped NNReal
noncomputable section

private def mapPair {source target : RawIncidence} (embedding : source.Line ↪ target.Line)
    (pair : {pair : source.Line × source.Line // pair.1 ≠ pair.2}) :
    {pair : target.Line × target.Line // pair.1 ≠ pair.2} :=
  ⟨(embedding pair.1.1, embedding pair.1.2), fun equal => pair.2 (embedding.injective equal)⟩

private theorem pairBranch_restrict {source target : RawIncidence} {d : ℕ} {epsilon : ℝ}
    (embedding : source.Line ↪ target.Line) (positive : 0 < epsilon)
    (pair : {pair : source.Line × source.Line // pair.1 ≠ pair.2})
    (phases : Definition73LinePhaseConfiguration d target) :
    (definition73ActualCollisionBranch positive (mapPair embedding pair).1.1 (mapPair embedding pair).1.2
      (mapPair embedding pair).2 phases) ∘ embedding =
      definition73ActualCollisionBranch positive pair.1.1 pair.1.2 pair.2 (phases ∘ embedding) := by
  change (definition73ActualTwoLineCollisionMap epsilon (embedding pair.1.1)
    (embedding pair.1.2) phases) ∘ embedding =
    definition73ActualTwoLineCollisionMap epsilon pair.1.1 pair.1.2 (phases ∘ embedding)
  unfold definition73ActualTwoLineCollisionMap
  rw [Function.update_comp_eq_of_injective _ embedding.injective,
    Function.update_comp_eq_of_injective _ embedding.injective]
  rfl

private theorem wordBranch_restrict {source target : RawIncidence} {d : ℕ} {epsilon : ℝ}
    (embedding : source.Line ↪ target.Line) (positive : 0 < epsilon)
    (word : List {pair : source.Line × source.Line // pair.1 ≠ pair.2})
    (phases : Definition73LinePhaseConfiguration d target) :
    (definition73ActualCollisionWordBranch positive (word.map (mapPair embedding)) phases) ∘ embedding =
      definition73ActualCollisionWordBranch positive word (phases ∘ embedding) := by
  induction word generalizing phases with
  | nil => rfl
  | cons pair word ih =>
      rw [List.map_cons, definition73ActualCollisionWordBranch_apply_cons,
        definition73ActualCollisionWordBranch_apply_cons]
      exact (ih _).trans (congrArg (definition73ActualCollisionWordBranch positive word)
        (pairBranch_restrict embedding positive pair phases))

private theorem wordGate_restrict {source target : RawIncidence} {d : ℕ} {epsilon : ℝ}
    (embedding : source.Line ↪ target.Line) (positive : 0 < epsilon)
    (word : List {pair : source.Line × source.Line // pair.1 ≠ pair.2})
    (start finish : ℝ) (phases : Definition73LinePhaseConfiguration d target) :
    definition73ActualCollisionWordChronologicalGate positive (word.map (mapPair embedding))
        start finish phases ↔
      definition73ActualCollisionWordChronologicalGate positive word
        start finish (phases ∘ embedding) := by
  induction word generalizing start phases with
  | nil => rfl
  | cons pair word ih =>
      simp only [List.map_cons, definition73ActualCollisionWordChronologicalGate]
      rw [ih, pairBranch_restrict]
      rfl

private theorem exists_word_preimage {source target : RawIncidence}
    (embedding : source.Line ↪ target.Line)
    (word : List {pair : target.Line × target.Line // pair.1 ≠ pair.2})
    (covered : ∀ pair ∈ word, ∃ localPair, mapPair embedding localPair = pair) :
    ∃ localWord : List {pair : source.Line × source.Line // pair.1 ≠ pair.2},
      localWord.map (mapPair embedding) = word := by
  induction word with
  | nil => exact ⟨[], rfl⟩
  | cons pair word ih =>
      obtain ⟨localPair, first⟩ := covered pair List.mem_cons_self
      obtain ⟨localWord, rest⟩ := ih
        (fun next member => covered next (List.mem_cons_of_mem _ member))
      exact ⟨localPair :: localWord, by rw [List.map_cons, first, rest]⟩

/-- A genuine layer cut has its own actual chronological collision word,
reading the original trajectory's two physical layer endpoints in the
native cut-line coordinates. The original absolute clock is unchanged. -/
theorem actualReduction_nativeLayer_collisionWord
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {gamma : HardSphere.RawTrajectory d data.incidence.lineCount}
    (r : AssociatedTopologicalReduction data epsilon gamma tau.1)
    (domain : r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (layer : AtomLayer data.layers.bounds) :
    let start : ℝ≥0 := ((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1
    let finish : ℝ≥0 := ((layer.1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau.1
    let cut := data.layerCutMoleculeData r.moleculeWellFormed layer
    let includeLine : cut.incidence.Line → data.incidence.Line :=
      fun line => ((data.layerCutLineEquivIdentity layer).symm line).1
    ∃ word : List {pair : cut.incidence.Line × cut.incidence.Line // pair.1 ≠ pair.2},
      word.length ≤ data.incidence.atomCount ∧
      definition73ActualCollisionWordChronologicalGate r.epsilon_pos word
        ((start : ℝ) + r.realClockOrigin) ((finish : ℝ) + r.realClockOrigin)
        ((definition73PhysicalLineClockMeasurableEquiv
          r.lineParticleEquiv ((start : ℝ) + r.realClockOrigin) (gamma start)) ∘ includeLine) ∧
      ((definition73PhysicalLineClockMeasurableEquiv
          r.lineParticleEquiv ((finish : ℝ) + r.realClockOrigin) (gamma finish)) ∘ includeLine) =
        definition73ActualCollisionWordBranch r.epsilon_pos word
          ((definition73PhysicalLineClockMeasurableEquiv
            r.lineParticleEquiv ((start : ℝ) + r.realClockOrigin) (gamma start)) ∘ includeLine) := by
  dsimp only
  let cut := data.layerCutMoleculeData r.moleculeWellFormed layer
  let embedding : cut.incidence.Line ↪ data.incidence.Line :=
    { toFun := fun line => ((data.layerCutLineEquivIdentity layer).symm line).1
      inj' := fun _ _ equal => (data.layerCutLineEquivIdentity layer).symm.injective (Subtype.ext equal) }
  have included (line : data.ExactLayerLine layer) :
      embedding (data.layerCutLineEquivIdentity layer line) = line.1 := by
    exact congrArg Subtype.val ((data.layerCutLineEquivIdentity layer).symm_apply_apply line)
  obtain ⟨word, length, gate, readback, supported⟩ := r.actualReduction_layer_collisionWord domain layer
  have covered : ∀ pair ∈ word, ∃ localPair, mapPair embedding localPair = pair := by
    intro pair member
    have lines := supported pair member
    let first : cut.incidence.Line := data.layerCutLineEquivIdentity layer ⟨pair.1.1, lines.1⟩
    let second : cut.incidence.Line := data.layerCutLineEquivIdentity layer ⟨pair.1.2, lines.2⟩
    have distinct : first ≠ second := by
      intro equal
      have image := congrArg embedding equal
      exact pair.2 (by simpa only [first, second, included] using image)
    refine ⟨⟨(first, second), distinct⟩, ?_⟩
    apply Subtype.ext
    exact Prod.ext (included _) (included _)
  obtain ⟨localWord, wordEq⟩ := exists_word_preimage embedding word covered
  refine ⟨localWord, ?_, ?_, ?_⟩
  · have count := congrArg List.length wordEq
    rw [List.length_map] at count
    exact count.trans_le length
  · rw [← wordEq] at gate
    exact (wordGate_restrict embedding r.epsilon_pos localWord _ _ _).mp gate
  · rw [← wordEq] at readback
    exact (congrArg (fun phases => phases ∘ embedding) readback).trans
      (wordBranch_restrict embedding r.epsilon_pos localWord _)

end
end Boltzmann.Molecule.AssociatedTopologicalReduction.Section5LocalLayerWord
