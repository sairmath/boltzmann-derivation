module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateMissing
public import Boltzmann.Molecule.Cutting.ToyPathCandidateCrossings
public import Boltzmann.Molecule.Cutting.ToyPathIsolatedDescent

/-!
# Original closed-prefix root witnesses for the two extra path lines

The two actual terminal empty continuations are identified with original
lower isolated lines by their inherited labels. Both meet the same original
lower atom, transported through the native union and candidate maps. Bottom
root descent is lifted pointwise from the first source piece; no crossing
cardinality equality is used to produce an individual connection.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere

noncomputable section

variable (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
variable (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
variable (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)

local notation "S" => sequence parameters hL m hcap₁ hcap₂
local notation "M" => candidate parameters hL m hcap₁ hcap₂
local notation "first" => equation588FirstPositiveLayer (terminalLayer parameters hL)
local notation "terminal" => equation587TerminalPositiveLayer (terminalLayer parameters hL)

/-- The first extra candidate line retains its actual terminal source label. -/
theorem candidateFirstEmptyLine_label :
    (M).labels (candidateFirstEmptyLine parameters hL m hcap₁ hcap₂) = 2 * m + 3 := by
  exact (equation588CandidateLineLabeling_mk S
    (inheritedLabelKernel parameters hL m hcap₁ hcap₂)
    ⟨terminal, ToyPathLocal.firstEmptyLine m 2 {1}⟩).trans
      (ToyPathLocal.firstEmptyLine_label m 2 {1})

/-- The second extra candidate line retains its other terminal source label. -/
theorem candidateSecondEmptyLine_label :
    (M).labels (candidateSecondEmptyLine parameters hL m hcap₁ hcap₂) = 2 * m + 4 := by
  exact (equation588CandidateLineLabeling_mk S
    (inheritedLabelKernel parameters hL m hcap₁ hcap₂)
    ⟨terminal, ToyPathLocal.secondEmptyLine m 2 {1}⟩).trans
      (ToyPathLocal.secondEmptyLine_label m 2 {1})

/-- Actual top-root membership is exactly the three original terminal labels. -/
theorem candidate_top_crossing_iff_label (line : (M).data.incidence.Line) :
    line ∈ (M).data.layers.linesCrossingAt (M).data.layers.bounds.top ↔
      (M).labels line = 1 ∨ (M).labels line = 2 * m + 3 ∨
        (M).labels line = 2 * m + 4 := by
  have hiff : (M).data.layers.IsRootLine line ↔
      (M).labels line ∈ (M).labels.rootLabelSet (M).data.layers := by
    constructor
    · intro hroot
      exact ((M).labels.mem_rootLabelSet _ _).mpr ⟨line, hroot, rfl⟩
    · intro hmem
      obtain ⟨source, hroot, hname⟩ := ((M).labels.mem_rootLabelSet _ _).mp hmem
      have heq : source = line := (M).labels.injective hname
      exact heq ▸ hroot
  rw [candidate_rootLabelSet] at hiff
  rw [LayerData.linesCrossingAt_top_eq_rootLines, LayerData.mem_rootLines, hiff]
  simp only [terminalRoots, Finset.mem_insert, Finset.mem_singleton]

/-- Both extra original candidate lines meet the very same actual bottom
atom from the lower isolated source summand. -/
theorem candidateEmptyLines_common_bottom_atom :
    ∃ atom : (M).data.incidence.Atom,
      atom ∈ (M).data.layers.atomsAt (M).data.layers.bounds.bottom ∧
      (M).data.incidence.AtomOnLine atom (candidateFirstEmptyLine parameters hL m hcap₁ hcap₂) ∧
      (M).data.incidence.AtomOnLine atom (candidateSecondEmptyLine parameters hL m hcap₁ hcap₂) := by
  let labels := ToyPathIsolated.singleLayerLabels (2 * m + 2)
  have hpMem : 2 * m + 3 ∈ labels.labelSet := by
    rw [ToyPathIsolated.singleLayerLabels_labelSet]
    simp [Nat.add_assoc]
  have hqMem : 2 * m + 4 ∈ labels.labelSet := by
    rw [ToyPathIsolated.singleLayerLabels_labelSet]
    simp [Nat.add_assoc]
  obtain ⟨p, hp⟩ := (labels.mem_labelSet _).mp hpMem
  obtain ⟨q, hq⟩ := (labels.mem_labelSet _).mp hqMem
  obtain ⟨a, b, _, _, hap, hbq, _⟩ := ToyPathIsolated.lines_connected p q
  have hab : a = b := by
    apply ToyLayerChainFixture.raw 2 |>.toyFreeAtom_injective ToyPathIsolated.atoms
    exact (ToyPathIsolated.atom_source a).trans (ToyPathIsolated.atom_source b).symm
  subst b
  let core := (ToyPathCore.reroot m 1 (Finset.Icc 1 (2 * m + 2))).data.incidence
  let isolated := ToyPathIsolated.piece
  let atom := RawIncidence.inrAtom core isolated a
  let sourceLine := RawIncidence.inrLine core isolated
  have hlabel (line : isolated.Line) :
      (M).labels (equation588PieceLineToCandidateRaw S first (sourceLine line)) = labels line := by
    exact (equation588CandidateLineLabeling_mk S
      (inheritedLabelKernel parameters hL m hcap₁ hcap₂) ⟨first, sourceLine line⟩).trans
      (ToyPathLocal.lower_label_isolated m 1 (Finset.Icc 1 (2 * m + 2)) line)
  have hfirst : equation588PieceLineToCandidateRaw S first (sourceLine p) =
      candidateFirstEmptyLine parameters hL m hcap₁ hcap₂ := by
    apply (M).labels.injective
    exact (hlabel p).trans (hp.trans (candidateFirstEmptyLine_label parameters hL m hcap₁ hcap₂).symm)
  have hsecond : equation588PieceLineToCandidateRaw S first (sourceLine q) =
      candidateSecondEmptyLine parameters hL m hcap₁ hcap₂ := by
    apply (M).labels.injective
    exact (hlabel q).trans (hq.trans (candidateSecondEmptyLine_label parameters hL m hcap₁ hcap₂).symm)
  have hlift (line : isolated.Line) (hon : isolated.AtomOnLine a line) :
      (M).data.incidence.AtomOnLine (equation588CandidateRawAtom first atom)
        (equation588PieceLineToCandidateRaw S first (sourceLine line)) := by
    apply (equation588CandidateRaw_atomOnLine_encoded_iff S first atom (sourceLine line)).mpr
    obtain ⟨port, hatom, hline⟩ := hon
    refine ⟨RawIncidence.inrPort core isolated port, ?_, ?_⟩
    · change (RawIncidence.disjointUnion core isolated).portAtom _ = _
      rw [RawIncidence.disjointUnion_portAtom_inr, hatom]
    · change (RawIncidence.disjointUnion core isolated).lineOfEdge
        ((RawIncidence.disjointUnion core isolated).portEdge _) = _
      rw [RawIncidence.disjointUnion_portEdge_inr, RawIncidence.disjointUnion_lineOfEdge_inr, hline]
  refine ⟨equation588CandidateRawAtom first atom,
    (equation588PieceAtomEquivCandidateAtomsAt S first atom).2, ?_, ?_⟩
  · rw [← hfirst]
    exact hlift p hap
  · rw [← hsecond]
    exact hlift q hbq

/-- The two actual extra roots are connected in the literal closed prefix. -/
theorem candidateEmptyLines_connected_prefix :
    (M).data.incidence.LinesConnectedVia
      ((M).data.layers.toySelectedAtoms (M).data.layers.bounds.bottom (M).data.layers.bounds.top)
      (candidateFirstEmptyLine parameters hL m hcap₁ hcap₂)
      (candidateSecondEmptyLine parameters hL m hcap₁ hcap₂) := by
  obtain ⟨atom, hatom, hfirst, hsecond⟩ := candidateEmptyLines_common_bottom_atom parameters hL m hcap₁ hcap₂
  have hmem : atom ∈ (M).data.layers.toySelectedAtoms (M).data.layers.bounds.bottom
      (M).data.layers.bounds.top := by
    apply ((M).data.layers.mem_toySelectedAtoms _ _ _).mpr
    rw [(LayerData.mem_atomsAt _ _ _).mp hatom]
    exact ⟨le_rfl, by change 1 ≤ 2; decide⟩
  exact ⟨atom, atom, hmem, hmem, hfirst, hsecond, Relation.EqvGen.refl _⟩

/-- Each actual bottom root has another distinct bottom root connected
through the closed bottom prefix, by its original first-piece descent. -/
theorem candidate_bottom_root_prefix (line : (M).data.incidence.Line)
    (hline : line ∈ (M).data.layers.linesCrossingAt (M).data.layers.bounds.bottom) :
    ∃ other ∈ (M).data.layers.linesCrossingAt (M).data.layers.bounds.bottom,
      other ≠ line ∧ (M).data.incidence.LinesConnectedVia
        ((M).data.layers.toySelectedAtoms (M).data.layers.bounds.bottom (M).data.layers.bounds.bottom)
        line other := by
  let source := (equation588RootLineEquivCandidateLinesCrossingAt S first).symm ⟨line, hline⟩
  have hname : equation588PieceLineToCandidateRaw S first source.1 = line :=
    congrArg Subtype.val ((equation588RootLineEquivCandidateLinesCrossingAt S first).apply_symm_apply
      ⟨line, hline⟩)
  have hsource : source.1 ∈ ((S).pieces first).1.data.layers.rootLines :=
    (((S).pieces first).1.data.layers.mem_rootLines source.1).mpr source.2
  rcases ((S).rootDescends first).2 source.1 hsource with
    ⟨other, hother, hne, hconn⟩ | ⟨other, hmem, _⟩
  · refine ⟨equation588PieceLineToCandidateRaw S first other, ?_, ?_, ?_⟩
    · apply ((M).data.layers.mem_linesCrossingAt _ _).mpr
      exact (equation588PieceLineToCandidateRaw_crosses_iff_isRoot S first other).mpr
        ((((S).pieces first).1.data.layers.mem_rootLines other).mp hother)
    · intro heq
      apply hne
      exact equation588PieceLineToCandidateRaw_injective S first (heq.trans hname.symm)
    · have hset : (M).data.layers.toySelectedAtoms (M).data.layers.bounds.bottom
          (M).data.layers.bounds.bottom = (M).data.layers.atomsAt (M).data.layers.bounds.bottom := by
        ext atom
        rw [LayerData.mem_toySelectedAtoms, LayerData.mem_atomsAt]
        exact ⟨fun h => Subtype.ext (Nat.le_antisymm h.2 h.1), fun h => by rw [h]; exact ⟨le_rfl, le_rfl⟩⟩
      rw [hset, ← hname]
      apply (equation588LinesConnectedVia_iff S first source.1 other).mpr
      rwa [definition57320_atomsAt_top_eq_atomFinset (equation588Piece_singleLayerAt S first)]
  · have hlabel := (((S).pieces first).1.labels.mem_linesLabeledBy _ other).mp hmem
    change ((S).pieces first).1.labels other ∈ (∅ : Finset ℕ) at hlabel
    exact (Finset.notMem_empty _ hlabel).elim

end
end Boltzmann.Molecule.ToyPathSequence
