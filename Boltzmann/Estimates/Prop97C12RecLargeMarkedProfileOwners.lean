module

public import Boltzmann.Estimates.Prop97C12RecLargeMarkedProgramGeometry
public import Boltzmann.Estimates.Prop97ActualRecLargeMarkedProfileCharge
public import Boltzmann.Estimates.Prop97C12RecLargeOwnerInterval
public import Boltzmann.Estimates.ActualLayerPrefixPreservation
public import Boltzmann.Estimates.Prop1218ActualPrefixNoTwo

/-!
# The same actual Case B profile's entire original owner family

The actual marked profile supplies its same complete owner partition.

Consume the supplied actual marked tally once, on the same target, thin
indices, cyclic seeds, physical support and gain. Preserve its complete
profile charge packet, including empty-restriction charges and the original
good-position injection. Its same owner evidence supplies the entire final
bad family. The actual marked-union floor then separates exactly the owners
at the original distinguished layer from those strictly above it.

Original-source qualifications travel along the supplied deletion prefix.
No all-layer completion, target-owner family, half-count, measurable support
or numerical gain bound is assumed. This does not execute either gain case
or construct a Proposition 9.7 Output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Private finite-family proof only: isolate the two local filter lets from
    the actual output/owner telescope. Reuse the original layer split. -/
private theorem c12MarkedOwnerFamilyLayerPartition
    (M N : LabeledMolecule) (one : AtomLayer M.data.layers.bounds)
    (J : Finset (N.data.incidence.Atom × N.data.incidence.Atom))
    (floor : ∀ pr ∈ J,
      one.val ≤ (N.data.layers.atomLayer pr.1).val ∧
      one.val ≤ (N.data.layers.atomLayer pr.2).val)
    (sameLayer : ∀ pr ∈ J,
      N.data.layers.atomLayer pr.1 = N.data.layers.atomLayer pr.2) :
    let J1 := J.filter (fun pr => (N.data.layers.atomLayer pr.1).val = one.val)
    let Jup := J.filter (fun pr => one.val < (N.data.layers.atomLayer pr.1).val)
    J = J1 ∪ Jup ∧ Disjoint J1 Jup ∧
    J.card = J1.card + Jup.card ∧
    (J.card ≤ 2 * J1.card ∨ J.card ≤ 2 * Jup.card) ∧
    (∀ pr ∈ J1,
      (N.data.layers.atomLayer pr.1).val = one.val ∧
      (N.data.layers.atomLayer pr.2).val = one.val) ∧
    (∀ pr ∈ Jup,
      one.val < (N.data.layers.atomLayer pr.1).val ∧
      one.val < (N.data.layers.atomLayer pr.2).val) := by
  intro J1 Jup
  have low_eq :
      J.filter (fun pr => ¬ one.val < (N.data.layers.atomLayer pr.1).val) = J1 := by
    ext pr
    simp only [J1, Finset.mem_filter]
    constructor
    · intro member
      have lower := (floor pr member.1).1
      exact ⟨member.1, by omega⟩
    · intro member
      exact ⟨member.1, by omega⟩
  have split := c12_profile_owner_family_layer_split M N one J
  change J.card = Jup.card +
      (J.filter (fun pr => ¬ one.val < (N.data.layers.atomLayer pr.1).val)).card ∧
    (J.card ≤ 2 * Jup.card ∨ J.card ≤
      2 * (J.filter (fun pr => ¬ one.val < (N.data.layers.atomLayer pr.1).val)).card) at split
  rw [low_eq] at split
  have union : J = J1 ∪ Jup := by
    ext pr
    simp only [J1, Jup, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro member
      by_cases atOne : (N.data.layers.atomLayer pr.1).val = one.val
      · exact Or.inl ⟨member, atOne⟩
      · have lower := (floor pr member).1
        exact Or.inr ⟨member, by omega⟩
    · rintro (member | member)
      · exact member.1
      · exact member.1
  have disjoint : Disjoint J1 Jup := by
    apply Finset.disjoint_left.mpr
    intro pr first second
    have atOne := (Finset.mem_filter.mp first).2
    have above := (Finset.mem_filter.mp second).2
    omega
  refine ⟨union, disjoint, split.1.trans (Nat.add_comm _ _), ?_, ?_, ?_⟩
  · exact split.2.elim Or.inr Or.inl
  · intro pr member
    have flags := Finset.mem_filter.mp member
    have same := congrArg (fun layer : AtomLayer N.data.layers.bounds => layer.val)
      (sameLayer pr flags.1)
    exact ⟨flags.2, by omega⟩
  · intro pr member
    have flags := Finset.mem_filter.mp member
    have same := congrArg (fun layer : AtomLayer N.data.layers.bounds => layer.val)
      (sameLayer pr flags.1)
    exact ⟨flags.2, by omega⟩

/-- The genuine arbitrary-support marked refinement supplies its SAME full
owner family and the actual Case B layer partition, while retaining every
branch of the original charge/occurrence/empty-charge packet. -/
theorem c12_recLarge_actual_marked_same_tally_full_owner_partition
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (one : AtomLayer M.data.layers.bounds)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (plus : ThinLayer N.data.layers.bounds)
    (sourceFull : M.data.IsFull)
    (sourceNoTwo : M.data.incidence.NoTwoOvSegments)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (L : ℕ) (lowest : M.data.layers.bounds.ellLo = 1)
    (highest : M.data.layers.bounds.ellHi ≤ L) :
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    let empty : R.deleted = ∅ := rfl
    let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
    let X := fun cluster : {cluster : M.data.ExactLayerCluster one //
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster} =>
        q97ActualRecLargeCyclicSeed M N trace one cluster.val
    ∀ ordered : ∀ a b : N.data.incidence.Atom, N.data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a),
    let Y := N.data.incidence.p1211MarkedUnion (R.atomsThinIcc bot plus) X
    let toy := (N.data.toyCutOutput N.wellFormed Y true).incidence
    let F := generalCutOutputData N.data N.wellFormed Y true
    ∀ T : toy.proposition1217Tally, T.start = Finset.univ →
      let actualT := q97ActualMarkedGeneralFreeTally N.data N.wellFormed R empty
        ordered bot plus X T
      ∀ (d : ℕ) (D : N.data.incidence.SplittingData d),
      let nativeD := p1218_actual_output_splittingData N.data N.wellFormed Y true D
      ∀ (support : Set (Definition94Variables d F.incidence))
        (gain : InitialGainSet F)
        (_phase : ∀ z ∈ support, ∀ e f,
          F.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
        (_monotone : TimeMonotone F.incidence support),
      let ctx : GoodnessContext d F.incidence :=
        ⟨nativeD.eps, support, F.links, F.layers⟩
      ∃ tree : OperationTree F.incidence (Definition94Variables d F.incidence),
        tree.subCases ≤ 8 ^ N.data.incidence.atomCount ∧
        OperationTree.P818.SplitCertified tree ∧
        ∀ branch : tree.Branch,
          let output := branch.run ⟨q1217TallyComponents actualT, support⟩
          let outputCtx : GoodnessContext d F.incidence :=
            { ctx with restriction := output.restriction }
          let good := (q1217ActualRefinementGoodPositions gain ctx output).card
          let bad := q1217FinalBadIndices F gain outputCtx output.molecule
          let decode := fun a : F.incidence.Atom =>
            (generalCutOutputAtomEquiv N.data N.wellFormed Y true a).val
          let originalCell := (q1217ActualOutputState N.data N.wellFormed Y true d) ⁻¹'
            output.restriction
          branch.Legal ⟨q1217TallyComponents actualT, support⟩ ∧
          output.molecule.Sound ∧ output.restriction ⊆ support ∧
          (∀ Z ∈ output.molecule, Z.IsElementary) ∧
          GoodnessContext.fourCount output.molecule = T.fourCount ∧
          T.toproposition1217Run.thirtyThreeACount ≤ good + bad.card ∧
          q97ActualProfileOwnerFamily N.data N.wellFormed Y D nativeD.eps gain output ∧
          (∀ Z ∈ output.molecule, 2 ≤ Z.atoms.card → Z ∈ q1217TallyComponents actualT) ∧
          (∃ index : ℕ → ℕ, StrictMono index ∧ ∀ j Z,
            List.get?Internal (α := F.incidence.CutComponent)
              (q1217TallyComponents actualT) j = some Z →
            InitialGainGoodness.Component.IsGood gain ctx
              ((q1217TallyComponents actualT).take j) Z →
            ∃ Z', output.molecule[index j]? = some Z' ∧
              InitialGainGoodness.Component.IsGood gain outputCtx
                (output.molecule.take (index j)) Z') ∧
          (q1217ActualRefinementChargedPositions gain ctx
            ⟨q1217TallyComponents actualT, ∅⟩).card ≤
            (q1217ActualRefinementChargedPositions gain ctx
              ⟨output.molecule, ∅⟩).card ∧
          proposition1217Gain d T.toproposition1217Run.thirtyThreeACount T.fourCount ≤
            proposition1217Gain d (good + bad.card) (GoodnessContext.fourCount output.molecule) ∧
          ∃ J : Finset (N.data.incidence.Atom × N.data.incidence.Atom),
            J.card = bad.card ∧
            J.image pairAtoms = bad.image
              (fun i => (output.molecule[i.val]'i.isLt).atoms.image decode) ∧
            (∀ pr ∈ J, pr.1 ∈ Y ∧ pr.2 ∈ Y ∧
              N.data.layers.atomLayer pr.1 = N.data.layers.atomLayer pr.2 ∧
              N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 ∧
              N.data.incidence.ActualUniformStrongPairPorts D originalCell pr.1 pr.2) ∧
            (∀ pr ∈ J, ∀ pr' ∈ J, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) ∧
            (∀ pr ∈ J,
              one.val ≤ (N.data.layers.atomLayer pr.1).val ∧
              one.val ≤ (N.data.layers.atomLayer pr.2).val) ∧
            let J1 := J.filter (fun pr => (N.data.layers.atomLayer pr.1).val = one.val)
            let Jup := J.filter (fun pr => one.val < (N.data.layers.atomLayer pr.1).val)
            J = J1 ∪ Jup ∧ Disjoint J1 Jup ∧
            J.card = J1.card + Jup.card ∧
            (J.card ≤ 2 * J1.card ∨ J.card ≤ 2 * Jup.card) ∧
            (∀ pr ∈ J1,
              (N.data.layers.atomLayer pr.1).val = one.val ∧
              (N.data.layers.atomLayer pr.2).val = one.val) ∧
            (∀ pr ∈ Jup,
              one.val < (N.data.layers.atomLayer pr.1).val ∧
              one.val < (N.data.layers.atomLayer pr.2).val) := by
  intro R empty bot X ordered Y toy F T start actualT d D nativeD support gain phase monotone ctx
  have fullN := trace.target_isFull sourceFull
  have noTwoN := q1218_actual_prefix_noTwo trace sourceNoTwo
  have forestsN : ∀ layer, N.data.ExactLayerClusterGraphIsForest N.wellFormed layer :=
    trace.exactLayerClusterGraphIsForest_allLayers_target sourceForests
  have lowestN : N.data.layers.bounds.ellLo = 1 :=
    (congrArg LayerBounds.ellLo trace.bounds_eq).symm.trans lowest
  have highestN : N.data.layers.bounds.ellHi ≤ L :=
    (congrArg LayerBounds.ellHi trace.bounds_eq).symm.le.trans highest
  obtain ⟨tree, cost, certified, outputs⟩ :=
    q97_actual_marked_free_same_tally_profile_charge_of_arbitrary_support
      N.data N.wellFormed fullN noTwoN forestsN R empty ordered bot plus X
      L lowestN highestN T start d D support gain phase monotone
  have geometric : ∀ atom ∈ Y, one.val ≤ (N.data.layers.atomLayer atom).val :=
    c12_recLarge_actual_marked_atom_layer_ge_one M N trace one indices plus
  refine ⟨tree, cost, certified, ?_⟩
  intro branch output outputCtx good bad decode originalCell
  obtain ⟨legal, sound, subset, elementary, four, count, owners, origins, kept,
    emptyCharges, payment⟩ := outputs branch
  refine ⟨legal, sound, subset, elementary, four, count, owners, origins, kept,
    emptyCharges, payment, ?_⟩
  obtain ⟨J, cardinal, image, owned, apart⟩ := owners
  have floor (pr : N.data.incidence.Atom × N.data.incidence.Atom) (member : pr ∈ J) :
      one.val ≤ (N.data.layers.atomLayer pr.1).val ∧
      one.val ≤ (N.data.layers.atomLayer pr.2).val :=
    ⟨geometric pr.1 (owned pr member).1, geometric pr.2 (owned pr member).2.1⟩
  refine ⟨J, cardinal, image, owned, apart, floor, ?_⟩
  exact c12MarkedOwnerFamilyLayerPartition M N one J floor
    (fun pr member => (owned pr member).2.2.1)

end

end Boltzmann.HardSphere.Proposition97Qualified
