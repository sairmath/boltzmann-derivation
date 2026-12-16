module

public import Boltzmann.Molecule.ActualOperationObservable

/-!
# Literal target comparison, unsplit sequences and whole-molecule cuts

After an actual deletion prefix, arbitrary cutting-stage splits are bounded
using the target literal (7.8) input. The separate all-staged identity with
deleted-clock restoration is retained at its exact stated scope; it does
not alone prove the same-original-Q conclusion for pre-deletion splits.

The simultaneous data-side whole cut and descending block schedule have
the same ordered nonempty atom blocks. This is not an assertion of equality
of complete terminal orders. Each actual tree uses its own proved native
ordered realization; full terminal-chart transport compares the source-side
functionals and retains every atom-free component's phase variables.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualProfileCutTree.P818

open Classical MeasureTheory Set
open ActualProfileCutTree ActualTerminalDistributionRealization ActualTerminalCoordinateChart
open ActualCutTreeFinalComponentOrder MoleculeData.GeneralCutComponents
open ActualODeletionPrefixClockBlock NonfullFixedCoordinateTransfer
open RawIncidence RawIncidence.OperationTree RawIncidence.OperationTree.P818
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## 1. (8.9) with the target's literal input, on the actual cutting phase -/

/-- **(8.9), Proposition 8.13 form, on the actual cutting phase.**  After the
deletions `trace`, the cutting phase `cs` (cuts and splittings on the
current actual tree) gives
`I_M(Q_M) ≤ Σ_γ ∫ 1_{finalCell γ}(chart input) · Q_{M'}(input) dμ(finalTree γ)`
with `Q_{M'}` the target's own literal (7.8) input. -/
theorem literal_le_sum_target_finalCell {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (hfull : source.IsFull)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ}
    (initialLinks : AdmissibleInitialLinkFactor (d := d)
      trace.source_wellFormed labels epsilon)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) (hepsilon : 0 < epsilon)
    (vectorProfiles : target.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : target.incidence.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1)
    (cs : CutStaged d (CutTree.leaf target trace.target_wellFormed)) :
    let targetLowest : 1 ≤ target.layers.bounds.ellLo :=
      by simpa only [← trace.bounds_eq] using lowest
    let targetLabels := trace.transportNormalizedLineLabeling labels
    let targetLinks :=
      trace.definition73TransportAdmissibleInitialLinkFactor labels epsilon initialLinks
    let targetQ := fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input (trace.target_isFull hfull)
        targetLowest targetLabels tau fA targetLinks) input)
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        trace.source_wellFormed.linePathWellFormed sourcePresentations epsilon
        (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks) input)) ≤
      ∑ γ : CutStaged.Branch cs, ∫⁻ joint,
        (terminalCell d (CutStaged.finalTree γ) (CutStaged.finalCell γ)).indicator targetQ joint.1
          ∂terminalDistributionMeasure (CutStaged.finalTree γ)
            targetSchedule targetPresentations hd hepsilon
            vectorProfiles radialProfiles vectorNonnegative radialNonnegative
            vectorCompact radialCompact vectorMass radialMass := by
  intro targetLowest targetLabels targetLinks targetQ
  have key := literal_le_sum_branches trace hfull lowest labels tau fA initialLinks
    sourceSchedule targetSchedule sourcePresentations targetPresentations hd hepsilon
    vectorProfiles radialProfiles vectorNonnegative radialNonnegative
    vectorCompact radialCompact vectorMass radialMass (CutStaged.normalize cs)
    (CutStaged.splitCertified_normalize cs)
  refine key.trans_eq ?_
  refine Fintype.sum_equiv (CutStaged.branchEquiv cs).symm _ _ ?_
  intro b
  have hcell : OperationTree.P818.Branch.cells (t := CutStaged.normalize cs) b =
      CutStaged.cumulativeCell (CutStaged.ofBranch cs b) :=
    CutStaged.cells_ofBranch cs b
  have htree : Branch.toCutTree trace.target_wellFormed b =
      CutStaged.finalTree (CutStaged.ofBranch cs b) := by
    conv_lhs => rw [← CutStaged.toBranch_ofBranch cs b]
    exact CutStaged.toCutTree_toBranch _
  rw [hcell, CutStaged.cumulativeCell_eq_terminalCell_finalCell]
  exact congrArg₂ MeasureTheory.lintegral
    (congrArg (fun tree => terminalDistributionMeasure tree targetSchedule targetPresentations
      hd hepsilon vectorProfiles radialProfiles vectorNonnegative radialNonnegative
      vectorCompact radialCompact vectorMass radialMass) htree) rfl

/-! ## 2. (8.8) exact form after deletions: one branch -/

namespace CutStaged

variable {data : MoleculeData} {wf : data.WellFormed}

theorem cumulativeCell_cuttingBranch :
    ∀ {tree : CutTree data wf} (cs : CutStaged d tree) (h : cs.NoSplit),
      cumulativeCell (cuttingBranch cs h) = Set.univ
  | _, .leaf, _ => rfl
  | _, .cut _ _ _ _ next, h => cumulativeCell_cuttingBranch next h
  | _, .split _ _ _ _ _, h => False.elim h

theorem finalCell_cuttingBranch :
    ∀ {tree : CutTree data wf} (cs : CutStaged d tree) (h : cs.NoSplit),
      finalCell (cuttingBranch cs h) = Set.univ
  | _, .leaf, _ => rfl
  | _, .cut _ _ _ _ next, h => finalCell_cuttingBranch next h
  | _, .split _ _ _ _ _, h => False.elim h

theorem eq_cuttingBranch :
    ∀ {tree : CutTree data wf} (cs : CutStaged d tree) (h : cs.NoSplit) (γ : Branch cs),
      γ = cuttingBranch cs h
  | _, .leaf, _, .leaf => rfl
  | _, .cut _ _ _ _ next, h, .cut b => congrArg Branch.cut (eq_cuttingBranch next h b)
  | _, .split _ _ _ _ _, h, _ => False.elim h

theorem sum_branch_cutting {β : Type*} [AddCommMonoid β] {tree : CutTree data wf}
    (cs : CutStaged d tree) (h : cs.NoSplit) (f : Branch cs → β) :
    ∑ γ : Branch cs, f γ = f (cuttingBranch cs h) := by
  rw [Fintype.sum_eq_single (cuttingBranch cs h)]
  intro γ hγ
  exact absurd (eq_cuttingBranch cs h γ) hγ

end CutStaged

namespace Staged

/-- A staged sequence without any splitting: a cutting sequence of
Definition 8.10 (deletions, then cuts). -/
def NoSplit : {cur : MoleculeData} → Staged d cur → Prop
  | _, .cutPhase _ cs => cs.NoSplit
  | _, .delete _ rest => NoSplit rest
  | _, .split _ _ _ _ _ => False

/-- The unique branch of a cutting sequence. -/
def cuttingBranch : {cur : MoleculeData} → (s : Staged d cur) → s.NoSplit → Branch s
  | _, .cutPhase _ _, _ => .cutPhase
  | _, .delete _ rest, h => .delete (cuttingBranch rest h)
  | _, .split _ _ _ _ _, h => False.elim h

theorem eq_cuttingBranch :
    ∀ {cur : MoleculeData} (s : Staged d cur) (h : s.NoSplit) (β : Branch s),
      β = cuttingBranch s h
  | _, .cutPhase _ _, _, .cutPhase => rfl
  | _, .delete _ rest, h, .delete β => congrArg Branch.delete (eq_cuttingBranch rest h β)
  | _, .split _ _ _ _ _, h, _ => False.elim h

theorem cutStaged_cuttingBranch_noSplit :
    ∀ {cur : MoleculeData} (s : Staged d cur) (h : s.NoSplit),
      (cutStaged (cuttingBranch s h)).NoSplit
  | _, .cutPhase _ _, h => h
  | _, .delete _ rest, h => cutStaged_cuttingBranch_noSplit rest h
  | _, .split _ _ _ _ _, h => False.elim h

theorem cumulativeCell_cuttingBranch {source : MoleculeData} (hfull : source.IsFull) :
    ∀ {cur : MoleculeData} (s : Staged d cur) (h : s.NoSplit) (before : ODeletionPrefix source cur),
      cumulativeCell hfull before (cuttingBranch s h) = Set.univ
  | _, .cutPhase _ _, _, _ => rfl
  | _, .delete first rest, h, before =>
      cumulativeCell_cuttingBranch hfull rest h
        (ODeletionPrefixAppend.append before (.step first (.done _ first.targetWellFormed)))
  | _, .split _ _ _ _ _, h, _ => False.elim h

theorem sum_branch_cutting {β : Type*} [AddCommMonoid β] {cur : MoleculeData}
    (s : Staged d cur) (h : s.NoSplit) (f : Branch s → β) :
    ∑ b : Branch s, f b = f (cuttingBranch s h) := by
  rw [Fintype.sum_eq_single (cuttingBranch s h)]
  intro b hb
  exact absurd (eq_cuttingBranch s h b) hb

end Staged

/-- **(8.8), exact form through deletions.**  For a cutting sequence
(deletions, then cuts, no splitting) the original integral of `Q_M 1_P`
EQUALS the integral of the restored observable of `Q_M 1_P` against the
actual terminal joint measure of the tree built by the cuts. -/
theorem cutting_sequence_actual_eq_restored {source : MoleculeData} (wf : source.WellFormed)
    (hfull : source.IsFull) (s : Staged d source) (h : s.NoSplit)
    (choices : ∀ β : Staged.Branch s, BranchChoices (Staged.target β) d)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ}
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) (hepsilon : 0 < epsilon)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (hevent : MeasurableSet event) :
    let literalQ := fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks) input)
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
        wf.linePathWellFormed sourcePresentations epsilon (event.indicator literalQ) =
      ∫⁻ joint,
        restoredObservable (Staged.trace wf (Staged.cuttingBranch s h)) sourceSchedule
          sourcePresentations epsilon
          (fun state => event.indicator literalQ
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state))
          ((nonfullFixedCoordinateMeasurableEquiv (d := d)
            (M := (Staged.target (Staged.cuttingBranch s h)).incidence)).symm joint)
        ∂(choices (Staged.cuttingBranch s h)).measure
          (CutStaged.finalTree (CutStaged.cuttingBranch (Staged.cutStaged (Staged.cuttingBranch s h))
            (Staged.cutStaged_cuttingBranch_noSplit s h))) hd hepsilon := by
  intro literalQ
  have key := literal_indicator_eq_sum_actual wf hfull s choices lowest labels tau fA
    initialLinks sourceSchedule sourcePresentations hd hepsilon event hevent
  refine key.trans ?_
  rw [Staged.sum_branch_cutting s h, CutStaged.sum_branch_cutting _
    (Staged.cutStaged_cuttingBranch_noSplit s h), CutStaged.cumulativeCell_cuttingBranch _
    (Staged.cutStaged_cuttingBranch_noSplit s h)]
  beta_reduce
  rw [Staged.cumulativeCell_cuttingBranch hfull s h]
  simp only [Set.mem_univ, Set.ofPred_true, Set.indicator_univ, Set.univ_inter]
  rfl

/-! ## 3. Definition 8.3 on the whole current molecule -/

/-- The simultaneous data-side cut of every leaf by the original atoms `A`
(Definition 8.3 applied to the current, possibly disconnected, molecule). -/
def cutAll {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → Finset data.incidence.Atom → CutTree data wf
  | .leaf data wf, A => .cut (Finset.univ.filter (· ∈ A)) (.leaf _ _) (.leaf _ _)
  | .cut selection free fixed, A =>
      .cut selection (cutAll free (childSelection _ _ selection true A))
        (cutAll fixed (childSelection _ _ selection false A))

/-- The free piece of a block before its fixed remainder (Definition 8.16
at one cut), atom-empty sides dropped. -/
def pieceRemainder {α : Type*} [DecidableEq α] (A B : Finset α) : List (Finset α) :=
  optionalAtoms (B ∩ A) ++ optionalAtoms (B \ A)

theorem pieceRemainder_map {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ↪ β)
    {A : Finset α} {A' : Finset β} (B : Finset α)
    (hinter : (B ∩ A).map e = B.map e ∩ A') (hsdiff : (B \ A).map e = B.map e \ A') :
    (pieceRemainder A B).map (Finset.map e) = pieceRemainder A' (B.map e) := by
  unfold pieceRemainder
  rw [List.map_append, optionalAtoms_map, optionalAtoms_map, hinter, hsdiff]

/-- **Cutting the whole current molecule replaces every block in place by
its free piece and its fixed remainder.** -/
theorem blocks_cutAll {data : MoleculeData} {wf : data.WellFormed} :
    ∀ (tree : CutTree data wf) (A : Finset data.incidence.Atom),
      blocks (cutAll tree A) = (blocks tree).flatMap (pieceRemainder A)
  | .leaf data wf, A => by
      show ((optionalAtoms Finset.univ).map
          (Finset.map (outputAtomEmbedding data wf (Finset.univ.filter (· ∈ A)) true)) ++
        (optionalAtoms Finset.univ).map
          (Finset.map (outputAtomEmbedding data wf (Finset.univ.filter (· ∈ A)) false))) =
        (optionalAtoms (Finset.univ : Finset data.incidence.Atom)).flatMap (pieceRemainder A)
      rw [optionalAtoms_map, optionalAtoms_map, map_univ_output, map_univ_output]
      have hfree : (Finset.univ.filter fun atom : data.incidence.Atom =>
          decide (atom ∈ Finset.univ.filter (· ∈ A)) = true) = Finset.univ ∩ A := by
        ext atom
        simp
      have hfixed : (Finset.univ.filter fun atom : data.incidence.Atom =>
          decide (atom ∈ Finset.univ.filter (· ∈ A)) = false) = Finset.univ \ A := by
        ext atom
        simp
      rw [hfree, hfixed]
      by_cases hne : (Finset.univ : Finset data.incidence.Atom) = ∅
      · rw [optionalAtoms_of_eq hne, List.flatMap_nil,
          optionalAtoms_of_eq (by rw [hne, Finset.empty_inter]),
          optionalAtoms_of_eq (by rw [hne, Finset.empty_sdiff])]
        rfl
      · rw [optionalAtoms_of_ne hne, List.flatMap_singleton]
        rfl
  | .cut selection free fixed, A => by
      show ((blocks (cutAll free (childSelection _ _ selection true A))).map
          (Finset.map (outputAtomEmbedding data wf selection true)) ++
        (blocks (cutAll fixed (childSelection _ _ selection false A))).map
          (Finset.map (outputAtomEmbedding data wf selection false))) =
        ((blocks free).map (Finset.map (outputAtomEmbedding data wf selection true)) ++
          (blocks fixed).map (Finset.map (outputAtomEmbedding data wf selection false))).flatMap
          (pieceRemainder A)
      rw [blocks_cutAll free, blocks_cutAll fixed, List.flatMap_append, List.map_flatMap,
        List.map_flatMap, List.flatMap_map, List.flatMap_map]
      refine congrArg₂ (· ++ ·) ?_ ?_
      · refine List.flatMap_congr ?_
        intro B _
        exact pieceRemainder_map _ B (map_inter_childSelection data wf selection true A B)
          (map_sdiff_childSelection data wf selection true A B)
      · refine List.flatMap_congr ?_
        intro B _
        exact pieceRemainder_map _ B (map_inter_childSelection data wf selection false A B)
          (map_sdiff_childSelection data wf selection false A B)

/-- The schedule's realization: cut every block by `A`, last block first. -/
def graftAll {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (A : Finset data.incidence.Atom) : CutTree data wf :=
  (List.range (blocks tree).length).foldr (fun k t => graftAt t k A) tree

theorem blocks_foldr_graftAt {data : MoleculeData} {wf : data.WellFormed}
    (A : Finset data.incidence.Atom) :
    ∀ (m : ℕ) (tree : CutTree data wf), m ≤ (blocks tree).length →
      blocks ((List.range m).foldr (fun k t => graftAt t k A) tree) =
        ((blocks tree).take m).flatMap (pieceRemainder A) ++ (blocks tree).drop m
  | 0, tree, _ => by simp
  | m + 1, tree, hm => by
      have hk : m < (blocks tree).length := hm
      rw [List.range_succ, List.foldr_append]
      show blocks ((List.range m).foldr (fun k t => graftAt t k A) (graftAt tree m A)) = _
      have hlen : m ≤ (blocks (graftAt tree m A)).length := by
        rw [blocks_graftAt tree m A hk]
        simp only [List.length_append, List.length_take]
        omega
      rw [blocks_foldr_graftAt A m (graftAt tree m A) hlen, blocks_graftAt tree m A hk]
      have htake : ((blocks tree).take m).length ≤ m := by
        simp only [List.length_take]
        omega
      have hleft : (blocks tree).take m ++ optionalAtoms ((blocks tree)[m] ∩ A) ++
          optionalAtoms ((blocks tree)[m] \ A) ++ (blocks tree).drop (m + 1) =
          (blocks tree).take m ++ (optionalAtoms ((blocks tree)[m] ∩ A) ++
            (optionalAtoms ((blocks tree)[m] \ A) ++ (blocks tree).drop (m + 1))) := by
        simp only [List.append_assoc]
      rw [hleft, List.take_append_of_le_length (by simpa using Nat.le_of_lt hk),
        List.take_of_length_le htake, List.drop_append_of_le_length (by simpa using Nat.le_of_lt hk),
        List.drop_of_length_le htake, List.nil_append,
        ← List.take_append_getElem hk, List.flatMap_append, List.flatMap_singleton]
      simp only [pieceRemainder, List.append_assoc]

/-- **The schedule realizes the whole-molecule cut block by block.** -/
theorem blocks_graftAll {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (A : Finset data.incidence.Atom) :
    blocks (graftAll tree A) = (blocks tree).flatMap (pieceRemainder A) := by
  unfold graftAll
  rw [blocks_foldr_graftAt A _ tree le_rfl, List.take_length, List.drop_length, List.append_nil]

/-- The simultaneous cut and its schedule have the same ordered blocks. -/
theorem blocks_cutAll_eq_graftAll {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (A : Finset data.incidence.Atom) :
    blocks (cutAll tree A) = blocks (graftAll tree A) := by
  rw [blocks_cutAll, blocks_graftAll]

/-- The legacy cut of every component of the current molecule by `A`: each
component is cut by its own part `C.atoms ∩ A` of `A`. -/
def CutMolecule.cutAll {M : RawIncidence} (mol : M.CutMolecule) (A : Finset M.Atom) :
    M.CutMolecule :=
  mol.flatMap fun C =>
    CutMolecule.optional (C.piece (C.atoms ∩ A)) ++ CutMolecule.optional (C.remainder A)

/-- The simultaneous data-side cut corresponds to the legacy cut of every
component. -/
theorem corresponds_cutAll {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {mol : data.incidence.CutMolecule} (h : Corresponds tree mol)
    (A : Finset data.incidence.Atom) :
    Corresponds (cutAll tree A) (CutMolecule.cutAll mol A) := by
  unfold Corresponds at h ⊢
  rw [blocks_cutAll, ← h, CutMolecule.cutAll, List.map_flatMap, List.flatMap_map]
  refine List.flatMap_congr ?_
  intro C _
  show (CutMolecule.optional (C.piece (C.atoms ∩ A)) ++
      CutMolecule.optional (C.remainder A)).map CutComponent.atoms =
    optionalAtoms (C.atoms ∩ A) ++ optionalAtoms (C.atoms \ A)
  rw [List.map_append, map_atoms_optional, map_atoms_optional]
  rfl

/-- The terminal joint measure of the simultaneous cut is that of the tree. -/
theorem terminalDistributionMeasure_cutAll {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (A : Finset data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (vectorProfiles : data.incidence.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : data.incidence.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (vectorCompact : ∀ atom branch, HasCompactSupport (vectorProfiles atom branch))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom))
    (vectorMass : ∀ atom branch, ∫ point : PhasePoint d, vectorProfiles atom branch point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1) :
    terminalDistributionMeasure (cutAll tree A) schedule presentations hd hepsilon
        vectorProfiles radialProfiles vectorNonnegative radialNonnegative
        vectorCompact radialCompact vectorMass radialMass =
      terminalDistributionMeasure tree schedule presentations hd hepsilon
        vectorProfiles radialProfiles vectorNonnegative radialNonnegative
        vectorCompact radialCompact vectorMass radialMass := by
  rw [terminalDistributionMeasure_eq_original, terminalDistributionMeasure_eq_original]

end

end Boltzmann.Molecule.ActualProfileCutTree.P818
