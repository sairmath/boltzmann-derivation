module

public import Boltzmann.Molecule.Section14RootSegmentLines
public import Boltzmann.Molecule.Definition73LebesgueTimeCarrier

/-!
# Original integration variables of the Section 14 root-segment split

Each split bond is replaced in E-star by its free bottom copy. The fixed
top copy is a parameter, not an extra integration coordinate. This gives
an actual edge bijection, its native volume chart with unchanged clocks,
and the unchanged integer-power prefactor of (7.6). It is the coordinate
part of Point 4's source/output operator comparison, not that identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical MeasureTheory RetainedFixedTopDisintegration
noncomputable section

variable {M : RawIncidence} (root : FixedTopEdge M)

private theorem named_star_unchanged (edge : UnchangedEdge root) :
    edgeNaming root (.inl edge) ∈ (incidence root).starEdges ↔ edge.val ∈ M.starEdges := by
  apply Iff.trans ((incidence root).mem_starEdges (edgeNaming root (.inl edge)))
  change (raw root).edgeForm (edgeNaming root (.inl edge)) = .bond ∨
    (raw root).edgeForm (edgeNaming root (.inl edge)) = .nonemptyEnd .free ∨
    (raw root).edgeForm (edgeNaming root (.inl edge)) = .emptyEnd ↔ _
  rw [raw_edgeForm_named]
  exact (M.mem_starEdges edge.val).symm

private theorem named_star_split (edge : SplitBond root) (side : Side) :
    edgeNaming root (.inr (edge, side)) ∈ (incidence root).starEdges ↔ side = .bottom := by
  apply Iff.trans ((incidence root).mem_starEdges (edgeNaming root (.inr (edge, side))))
  change (raw root).edgeForm (edgeNaming root (.inr (edge, side))) = .bond ∨
    (raw root).edgeForm (edgeNaming root (.inr (edge, side))) = .nonemptyEnd .free ∨
    (raw root).edgeForm (edgeNaming root (.inr (edge, side))) = .emptyEnd ↔ _
  rw [raw_edgeForm_named]
  cases side <;> simp [edgeForm]

/-- Retain an original star edge, using its free bottom copy when split. -/
def starTarget (edge : Definition73StarEdge M) : Definition73StarEdge (incidence root) :=
  if split : SplitAt root edge.val then
    ⟨edgeNaming root (.inr (⟨edge.val, split⟩, .bottom)),
      (named_star_split root ⟨edge.val, split⟩ .bottom).mpr rfl⟩
  else
    ⟨edgeNaming root (.inl ⟨edge.val, split⟩),
      (named_star_unchanged root ⟨edge.val, split⟩).mpr edge.property⟩

/-- A target integrated edge reads its literal original edge identity. -/
def starOriginal (edge : Definition73StarEdge (incidence root)) : Definition73StarEdge M :=
  ⟨originalEdge root ((edgeNaming root).symm edge.val), by
    rcases edge with ⟨edge, star⟩
    obtain ⟨original | ⟨original, side⟩, rfl⟩ := (edgeNaming root).surjective edge
    · rw [Equiv.symm_apply_apply]
      exact (named_star_unchanged root original).mp star
    · rw [Equiv.symm_apply_apply]
      exact (M.mem_starEdges original.val).mpr (Or.inl original.property.1)⟩

def starEquiv : Definition73StarEdge M ≃ Definition73StarEdge (incidence root) where
  toFun := starTarget root
  invFun := starOriginal root
  left_inv edge := by
    apply Subtype.ext
    change originalEdge root ((edgeNaming root).symm (starTarget root edge).val) = edge.val
    unfold starTarget
    split_ifs <;> simp only [Equiv.symm_apply_apply, originalEdge]
  right_inv edge := by
    rcases edge with ⟨edge, star⟩
    obtain ⟨original | ⟨original, side⟩, rfl⟩ := (edgeNaming root).surjective edge
    · apply Subtype.ext
      change (starTarget root (starOriginal root ⟨_, star⟩)).val = _
      simp only [starOriginal, Equiv.symm_apply_apply, originalEdge, starTarget,
        dite_eq_right original.property]
    · have bottom := (named_star_split root original side).mp star
      subst side
      apply Subtype.ext
      change (starTarget root (starOriginal root ⟨_, star⟩)).val = _
      simp only [starOriginal, Equiv.symm_apply_apply, originalEdge, starTarget,
        dite_eq_left original.property]

theorem star_card : (incidence root).starEdges.card = M.starEdges.card := by
  simpa only [fintypeCard_definition73StarEdge] using (Fintype.card_congr (starEquiv root)).symm

/-- The new fixed ends add no power of epsilon: E-star and atoms are unchanged in number. -/
theorem epsilonFactor (d : ℕ) (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d (incidence root) epsilon =
      definition73AssociatedEpsilonFactor d M epsilon := by
  unfold definition73AssociatedEpsilonFactor definition73AssociatedEpsilonExponent
  rw [star_card]
  rfl

/-- The genuine integrated-coordinate chart, with every real atom clock unchanged. -/
def variablesEquiv (d : ℕ) : Definition73RealAssociatedVariables d M ≃ᵐ
    Definition73RealAssociatedVariables d (incidence root) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Definition73StarEdge (incidence root) => PhasePoint d)
    (starEquiv root)).prodCongr (MeasurableEquiv.refl _)

theorem measurePreserving_variablesEquiv (d : ℕ) :
    MeasurePreserving (variablesEquiv root d)
      (definition73RealAssociatedLebesgueVolume d M)
      (definition73RealAssociatedLebesgueVolume d (incidence root)) :=
  (volume_measurePreserving_piCongrLeft
    (fun _ : Definition73StarEdge (incidence root) => PhasePoint d) (starEquiv root)).prod
      (MeasurePreserving.id volume)

end
end Boltzmann.Molecule.Section14RootSegment
