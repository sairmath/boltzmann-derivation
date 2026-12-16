module

public import Boltzmann.Estimates.Section92ActualGoodThreeExternalTransferB

/-!
# The good `{4}` branches without initial links at the fold's isolated node

Locked arXiv:2408.07818v3: Definition 9.4(3e), (9.50) (printed pp. 83–84);
Proposition 9.2(2), (9.16)–(9.17) (p. 77); the fold (9.74)–(9.80) with the
local bounds (9.78) (pp. 88–89).

At the isolated node of a `{4}` block `{a}` the node's cut is unaffected and
its fixed output (the piece) has the one atom of the block. This module
identifies the Definition 9.4 ports of the `{4}` component with the slots of
the piece and derives the (9.16) near support of its non-link branches.

* `isolatedPieceEdgeB_portEdge`, `isolatedFreeEdgeB_portEdge`: the original
  edge read by the edge of an output port of an unaffected cut is the edge of
  the decoded port.
* `slotEdge_eq_portEdge`, `exists_slot_of_port`: the slot edges of a one-atom
  piece are the edges of its four presentation ports, and every port of the
  piece is one of them; `slots_serial`: the slot pairs `{0, 2}`, `{1, 3}` are
  serial ports.
* `goodFour_near_transferB` (the branches `BlockFourNearB`): an end pair
  `ei ≠ ej` of `a` (non-serial at an O atom) with `PositionsNear` or
  `VelocitiesNear` (Definition 9.4(3e)(ii)–(iii)), or a free end `e` of `a`
  with `PositionsNear` to a free end or bond `e′` of an earlier component
  (3e)(i), the external center being read at the free state. The isolated
  node transfers with the good `{4}` cost `ε^υ ε^(-(d-1)) |log ε|^K`.
* `GoodFourLinkTransfersB`, `goodFourTransfersB_of_linkTransfersB`: the named
  input `GoodFourTransfersB` of `Section92ActualEventDispatchB` follows from
  the transfers restricted to the `{4}` blocks that are good only through an
  initial link.

Nonclaims: the initial-link branches `(e, e′) ∈ L`, `(ei, ej) ∈ L` of
(3e) are not treated; no rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualGoodFourTransferB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2
open Section92ActualEventFoldB Section92ActualEventTransfersB
open Section92ActualPrefixBlockReaderB Section92ActualGoodThreeTransfersB
open Section92ActualGoodThreeEventParent Section92ActualGoodThreeEventChart
open Section92ActualEventDispatchB
open Section92ActualIsolatedGoodEventMass Section92ActualIsolatedEventTransfersB
open Section92ActualPrefixPortIdentificationB
open scoped ENNReal

noncomputable section

/-! ## Edges of the outputs of an unaffected cut -/

section Unaffected

-- copy of the private `inversePort_edge` in ComponentRestrictionBranchPresentation
private theorem inversePort_edge {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source target components)
    (port : target.incidence.Port) :
    source.incidence.portEdge (restriction.portEquiv.symm port).1 =
      (restriction.edgeEquiv.symm (target.incidence.portEdge port)).1 := by
  have same : (restriction.portEquiv.symm port).edge =
      restriction.edgeEquiv.symm (target.incidence.portEdge port) := by
    apply restriction.edgeEquiv.injective
    rw [← restriction.portEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact congrArg Subtype.val same

variable (M : MoleculeData) (path : M.WellFormed) (selection : Finset M.incidence.Atom)
  (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
    path.linePathWellFormed selection))

/-- **The piece edge of a piece port reads the edge of the decoded port.** -/
theorem isolatedPieceEdgeB_portEdge
    (q : (generalCutOutputData M path selection false).incidence.Port) :
    isolatedPieceEdgeB M path selection unaffected
        ((generalCutOutputData M path selection false).incidence.portEdge q) =
      M.incidence.portEdge (generalCutOutputPortEquiv M path selection false q).val := by
  unfold isolatedPieceEdgeB
  rw [generalCutOutputEdgeEquiv_val, ← inversePort_edge]
  change (unaffectedEdgeEquiv M path selection unaffected).symm
      ((generalCutData M path selection).incidence.portEdge
        (generalCutOutputPortEquiv M path selection false q).val) = _
  rw [portEdge_unaffected M path selection unaffected, Equiv.symm_apply_apply]

/-- **The free edge of a free-output port reads the edge of the decoded
port.** -/
theorem isolatedFreeEdgeB_portEdge
    (q : (generalCutOutputData M path selection true).incidence.Port) :
    isolatedFreeEdgeB M path selection unaffected
        ((generalCutOutputData M path selection true).incidence.portEdge q) =
      M.incidence.portEdge (generalCutOutputPortEquiv M path selection true q).val := by
  unfold isolatedFreeEdgeB
  rw [generalCutOutputEdgeEquiv_val, ← inversePort_edge]
  change (unaffectedEdgeEquiv M path selection unaffected).symm
      ((generalCutData M path selection).incidence.portEdge
        (generalCutOutputPortEquiv M path selection true q).val) = _
  rw [portEdge_unaffected M path selection unaffected, Equiv.symm_apply_apply]

end Unaffected

/-! ## The slots of a one-atom piece -/

section Slots

variable {F : RawIncidence}

/-- The slot edges of a one-atom piece are the edges of its presentation
ports, bottom first. -/
theorem slotEdge_eq_portEdge (schedule : F.Definition73AtomLinearization)
    (presentations : F.Definition73AtomBranchPresentationFamily) (one : F.atomCount = 1)
    (k : Fin 4) :
    slotEdge schedule presentations one k =
      F.portEdge (chartSlotPort (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))))
        .bottom k) := by
  fin_cases k <;> rfl

/-- Every port of a one-atom piece is a presentation port. -/
theorem exists_slot_of_port (schedule : F.Definition73AtomLinearization)
    (presentations : F.Definition73AtomBranchPresentationFamily) (one : F.atomCount = 1)
    (q : F.Port) :
    ∃ k, chartSlotPort (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))))
      .bottom k = q := by
  have cardinal : Fintype.card F.Atom = 1 := by simpa only [Identity.card] using one
  obtain ⟨_, unique⟩ := Fintype.card_eq_one_iff.mp cardinal
  exact exists_chartSlotPort _ .bottom q ((unique _).trans (unique _).symm)

/-- The slot pairs `{0, 2}` and `{1, 3}` are serial ports. -/
theorem slots_serial (schedule : F.Definition73AtomLinearization)
    (presentations : F.Definition73AtomBranchPresentationFamily) (one : F.atomCount = 1)
    {k l : Fin 4} (serial : SerialSlots k l) :
    F.SerialPortsAt
      (chartSlotPort (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))) .bottom k)
      (chartSlotPort (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))) .bottom l) := by
  have cardinal : Fintype.card F.Atom = 1 := by simpa only [Identity.card] using one
  obtain ⟨_, unique⟩ := Fintype.card_eq_one_iff.mp cardinal
  obtain ⟨sides, lines⟩ := chartSlotPort_serial _ .bottom serial
  exact ⟨(unique _).trans (unique _).symm, sides, lines⟩

/-- An illegal O pair of slots is serial. -/
theorem serialSlots_of_illegal {k l : Fin 4} (different : k ≠ l)
    (illegal : ¬ (({k, l} : Finset (Fin 4)) ≠ {0, 2} ∧ ({k, l} : Finset (Fin 4)) ≠ {1, 3})) :
    SerialSlots k l := by
  revert different illegal
  unfold SerialSlots
  fin_cases k <;> fin_cases l <;> decide

end Slots

/-! ## The non-link branches of a good `{4}` -/

section Branch

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The non-link branches of Definition 9.4(3e)** hold for the component
`{a}` of the block: the external position condition (3e)(i), or an end pair
of `a` with `VelocitiesNear` or `PositionsNear` (3e)(ii)–(iii). -/
def BlockFourNearB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (B : BlockB (output.word.target leaf.1).incidence) : Prop :=
  ∃ X, (outputMolecule output.word leaf)[B.source]? = some X ∧
    ∃ a, X.atoms = {a} ∧
      ((∃ (n' : (output.word.target leaf.1).incidence.Atom)
          (e' : (output.word.target leaf.1).incidence.Port),
          RawIncidence.GoodnessContext.EarlierLivePort
            ((outputMolecule output.word leaf).take B.source) n' e' ∧
          ∃ e : (output.word.target leaf.1).incidence.Port, X.IsFreePort e ∧
            (output.word.target leaf.1).incidence.portAtom e = a ∧
            (goodnessContext input output.word leaf).PositionsNear
              ((output.word.target leaf.1).incidence.portEdge e)
              ((output.word.target leaf.1).incidence.portEdge e')) ∨
        ∃ ei ej : (output.word.target leaf.1).incidence.Port, X.EndPairAt a ei ej ∧
          ((goodnessContext input output.word leaf).VelocitiesNear
              ((output.word.target leaf.1).incidence.portEdge ei)
              ((output.word.target leaf.1).incidence.portEdge ej) ∨
            (goodnessContext input output.word leaf).PositionsNear
              ((output.word.target leaf.1).incidence.portEdge ei)
              ((output.word.target leaf.1).incidence.portEdge ej)))

end Branch

section Transfer

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- The good `{4}` transfer at the isolated node of `univ.erase site`, from a
non-link branch at the target ports of the site. -/
private theorem goodFour_site_transferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (site : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf.linePathWellFormed
        (Finset.univ.erase site)))
    (nodeEq : actualPrefixNodeB output leaf select noTwo n more =
      PeelNodeB.ofKept _ (.isolated (Finset.univ.erase site) unaffected))
    (one : (prefixPieceB output leaf select noTwo n (Finset.univ.erase site)).incidence.atomCount =
      1)
    (small : p.epsilon ≤ Real.exp (-(goodFourThreshold d input.tau)))
    (Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (branch : (∃ (P' : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port),
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom P' ≠
          site ∧
        ∃ e : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port,
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom e =
            site ∧
          (goodnessContext input output.word leaf).PositionsNear
            ((output.word.target leaf.1).incidence.portEdge
              ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port e))
            ((output.word.target leaf.1).incidence.portEdge
              ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port P'))) ∨
      ∃ Pi Pj : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port,
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom Pi =
            site ∧
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom Pj =
            site ∧ Pi ≠ Pj ∧
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.atomKind
              site = .O →
            ¬ (actualBuildPrefixFreeRemainderB output leaf select noTwo
              n).data.incidence.SerialPortsAt Pi Pj) ∧
          ((goodnessContext input output.word leaf).VelocitiesNear
              ((output.word.target leaf.1).incidence.portEdge
                ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port Pi))
              ((output.word.target leaf.1).incidence.portEdge
                ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port Pj)) ∨
            (goodnessContext input output.word leaf).PositionsNear
              ((output.word.target leaf.1).incidence.portEdge
                ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port Pi))
              ((output.word.target leaf.1).incidence.portEdge
                ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port Pj)))) :
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv n more (goodFourCostB d p.epsilon Cx Cv) := by
  have bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 :=
    Or.inl (Nat.lt_of_succ_lt more)
  have portPhase := prefix_port_phaseB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive q ell before highest T horizon Bq
      BqNonnegative solutionBound alpha Cv n bound
  let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
  let pieceWf := generalCutOutputData_wellFormed R.data R.wf (Finset.univ.erase site) false
  let four : FourShapeB (prefixPieceB output leaf select noTwo n (Finset.univ.erase site)) :=
    ⟨canonicalSchedule pieceWf, canonicalFamily pieceWf, one⟩
  -- the slot of a port of the site
  have slotOf : ∀ P : R.data.incidence.Port, R.data.incidence.portAtom P = site →
      ∃ k, decodePort R.data R.wf site false
        (chartSlotPort (four.presentations (four.schedule.atomAt (Fin.cast four.one.symm
          (0 : Fin 1)))) .bottom k) = P := by
    intro P atSite
    obtain ⟨qP, decoded⟩ := exists_decodePort_of_site R.data R.wf site P atSite
    obtain ⟨k, slot⟩ := exists_slot_of_port four.schedule four.presentations four.one qP
    exact ⟨k, by rw [slot]; exact decoded⟩
  -- the piece reading at a slot is the restriction state at the target port
  have pieceRead : ∀ (k : Fin 4) (scalar : ℝ≥0∞) parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv n bound scalar parent ≠ 0 →
        ∃ z ∈ (goodnessContext input output.word leaf).restriction,
          (∀ P, parent.1 (R.data.incidence.portEdge P) =
            z.1 ((output.word.target leaf.1).incidence.portEdge (R.port P))) ∧
          (ThirtyThreeB.leafReader R.data R.wf (Finset.univ.erase site) d parent).1
              (four.slot k) =
            parent.1 (R.data.incidence.portEdge (decodePort R.data R.wf site false
              (chartSlotPort (four.presentations (four.schedule.atomAt (Fin.cast four.one.symm
                (0 : Fin 1)))) .bottom k))) := by
    intro k scalar parent nonzero
    obtain ⟨z, member, read⟩ := portPhase scalar parent nonzero
    refine ⟨z, member, read, ?_⟩
    have slotEq : four.slot k =
        (prefixPieceB output leaf select noTwo n (Finset.univ.erase site)).incidence.portEdge
          (chartSlotPort (four.presentations (four.schedule.atomAt (Fin.cast four.one.symm
            (0 : Fin 1)))) .bottom k) :=
      slotEdge_eq_portEdge four.schedule four.presentations four.one k
    rw [isolated_piece_phaseB R.data R.wf (Finset.univ.erase site) unaffected, slotEq,
      isolatedPieceEdgeB_portEdge R.data R.wf _ unaffected]
    rfl
  rcases branch with ⟨P', atP', e, atE, near⟩ | ⟨Pi, Pj, atI, atJ, different, nonserial, near⟩
  · -- the external position branch
    obtain ⟨k, slotK⟩ := slotOf e atE
    obtain ⟨j, kj, legal₁, legal₂⟩ := exists_legal_partner k
    let q₂ := (generalCutOutputPortEquiv R.data R.wf (Finset.univ.erase site) true).symm
      ⟨P', by simpa only [Finset.mem_erase, Finset.mem_univ, and_true, decide_eq_true_eq]
        using atP'⟩
    have decoded : (generalCutOutputPortEquiv R.data R.wf (Finset.univ.erase site) true q₂).val =
        P' := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    let external := (generalCutOutputData R.data R.wf (Finset.univ.erase site) true).incidence.portEdge
      q₂
    refine actual_prefix_isolated_good_four_transferB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell
      before highest T horizon Bq BqNonnegative solutionBound alpha Cv n more
      (Finset.univ.erase site) unaffected nodeEq four k j kj (fun _ => ⟨legal₁, legal₂⟩) small Cx
      radiusBound (fun free => (free.1 external).1) ?_
    intro scalar parent nonzero
    obtain ⟨z, member, read, pieceAt⟩ := pieceRead k scalar parent nonzero
    show _ ∨ _ ∨ _
    refine Or.inr (Or.inl ?_)
    rw [pieceAt, slotK, isolated_free_phaseB R.data R.wf (Finset.univ.erase site) unaffected,
      isolatedFreeEdgeB_portEdge R.data R.wf _ unaffected, decoded, read e, read P']
    exact near z member
  · -- the end-pair branch
    obtain ⟨ki, slotI⟩ := slotOf Pi atI
    obtain ⟨kj, slotJ⟩ := slotOf Pj atJ
    have kDifferent : ki ≠ kj := by
      intro same
      rw [same] at slotI
      exact different (slotI.symm.trans slotJ)
    have legal : (prefixPieceB output leaf select noTwo n (Finset.univ.erase site)).incidence.atomKind
        (four.schedule.atomAt (Fin.cast four.one.symm (0 : Fin 1))) = .O →
        ({ki, kj} : Finset (Fin 4)) ≠ {0, 2} ∧ ({ki, kj} : Finset (Fin 4)) ≠ {1, 3} := by
      intro kindO
      by_contra illegal
      have serial := serialSlots_of_illegal kDifferent illegal
      have pieceSerial := slots_serial four.schedule four.presentations four.one serial
      have decodedSerial := decodePort_serial R.data R.wf site _ _ pieceSerial.2.1 pieceSerial.2.2
      rw [slotI, slotJ] at decodedSerial
      apply nonserial _ decodedSerial
      have kind := generalCutOutput_atomKind R.data R.wf (Finset.univ.erase site) false
        (four.schedule.atomAt (Fin.cast four.one.symm (0 : Fin 1)))
      have atomSite : (generalCutOutputAtomEquiv R.data R.wf (Finset.univ.erase site) false
          (four.schedule.atomAt (Fin.cast four.one.symm (0 : Fin 1)))).val = site := by
        have outside := of_decide_eq_false (generalCutOutputAtomEquiv R.data R.wf
          (Finset.univ.erase site) false
            (four.schedule.atomAt (Fin.cast four.one.symm (0 : Fin 1)))).property
        by_contra notSite
        exact outside (Finset.mem_erase.mpr ⟨notSite, Finset.mem_univ _⟩)
      rw [kindO, atomSite] at kind
      exact kind.symm
    refine actual_prefix_isolated_good_four_transferB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell
      before highest T horizon Bq BqNonnegative solutionBound alpha Cv n more
      (Finset.univ.erase site) unaffected nodeEq four ki kj kDifferent legal small Cx
      radiusBound (fun _ => 0) ?_
    intro scalar parent nonzero
    obtain ⟨z, member, read, pieceI⟩ := pieceRead ki scalar parent nonzero
    obtain ⟨-, -, -, pieceJ⟩ := pieceRead kj scalar parent nonzero
    show _ ∨ _ ∨ _
    rw [pieceI, pieceJ, slotI, slotJ, read Pi, read Pj]
    rcases near with velocity | position
    · exact Or.inr (Or.inr (velocity z member))
    · exact Or.inl (position z member)

/-- The good `{4}` transfer at the isolated node of a selection equal to
`univ.erase site`. -/
private theorem goodFour_selection_transferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (site : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (selEq : selection = Finset.univ.erase site)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf.linePathWellFormed
        selection))
    (nodeEq : actualPrefixNodeB output leaf select noTwo n more =
      PeelNodeB.ofKept selection (.isolated selection unaffected))
    (one : (prefixPieceB output leaf select noTwo n selection).incidence.atomCount = 1)
    (small : p.epsilon ≤ Real.exp (-(goodFourThreshold d input.tau)))
    (Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (branch : (∃ (P' : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port),
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom P' ≠
          site ∧
        ∃ e : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port,
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom e =
            site ∧
          (goodnessContext input output.word leaf).PositionsNear
            ((output.word.target leaf.1).incidence.portEdge
              ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port e))
            ((output.word.target leaf.1).incidence.portEdge
              ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port P'))) ∨
      ∃ Pi Pj : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port,
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom Pi =
            site ∧
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom Pj =
            site ∧ Pi ≠ Pj ∧
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.atomKind
              site = .O →
            ¬ (actualBuildPrefixFreeRemainderB output leaf select noTwo
              n).data.incidence.SerialPortsAt Pi Pj) ∧
          ((goodnessContext input output.word leaf).VelocitiesNear
              ((output.word.target leaf.1).incidence.portEdge
                ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port Pi))
              ((output.word.target leaf.1).incidence.portEdge
                ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port Pj)) ∨
            (goodnessContext input output.word leaf).PositionsNear
              ((output.word.target leaf.1).incidence.portEdge
                ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port Pi))
              ((output.word.target leaf.1).incidence.portEdge
                ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port Pj)))) :
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv n more (goodFourCostB d p.epsilon Cx Cv) := by
  subst selEq
  exact goodFour_site_transferB p hd two f0 finite output leaf select noTwo choices orientations
    schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before highest T horizon
    Bq BqNonnegative solutionBound alpha Cv n more site unaffected nodeEq one small Cx radiusBound
    branch

/-- **A good `{4}` through a non-link branch of Definition 9.4(3e)** (the
external position condition or a near end pair): the isolated node of the
block transfers with the good `{4}` cost `ε^υ ε^(-(d-1)) |log ε|^K`. -/
theorem goodFour_near_transferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (isolated : B.tag = .isolated) (near : BlockFourNearB output leaf B)
    (small : p.epsilon ≤ Real.exp (-(goodFourThreshold d input.tau)))
    (Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx) :
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv n more (goodFourCostB d p.epsilon Cx Cv) := by
  have bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 :=
    Or.inl (Nat.lt_of_succ_lt more)
  obtain ⟨unaffected, nodeEq, atomsRead⟩ := actual_prefix_node_isolatedB output leaf select noTwo
    n more B block isolated
  obtain ⟨X, lookup, a, atomsX, nearBranch⟩ := near
  have inX := block_componentB output leaf select n B block X lookup
  obtain ⟨-, blockAtoms⟩ := refineComponentB_isolated inX isolated
  have atomsA : B.atoms = {a} := blockAtoms.trans atomsX
  obtain ⟨rest, -, disjoint, image, restEq, -, -⟩ :=
    actual_prefix_node_peelB output leaf select noTwo n more B block
  have aMem : a ∈ B.atoms := by
    rw [atomsA]
    exact Finset.mem_singleton_self _
  obtain ⟨site, siteEq⟩ := (image a).mp (Finset.mem_union_left _ aMem)
  have selEq : Finset.univ.filter (fun x =>
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom x ∉ B.atoms) =
      Finset.univ.erase site := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, atomsA,
      Finset.mem_singleton, ← siteEq]
    exact (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom.injective.ne_iff
  have one : (prefixPieceB output leaf select noTwo n (Finset.univ.filter (fun x =>
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom x ∉
        B.atoms))).incidence.atomCount = 1 := by
    have card := congrArg Finset.card atomsRead
    have single : B.atoms.card = 1 := by rw [atomsA, Finset.card_singleton]
    rw [Finset.card_map, Finset.card_map, Finset.card_univ, single] at card
    simpa only [Identity.card] using card
  -- the remainder ports of the target ports
  obtain ⟨-, faithful⟩ := prefix_remainder_portsB output leaf select noTwo n bound
  have portAt : ∀ e : (output.word.target leaf.1).incidence.Port,
      (output.word.target leaf.1).incidence.portAtom e = a →
      ∃ P, (actualBuildPrefixFreeRemainderB output leaf select noTwo n).port P = e ∧
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom P =
          site := fun e eAt =>
    prefix_port_of_target output leaf select noTwo n bound site e (by rw [eAt, siteEq])
  refine goodFour_selection_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before
    highest T horizon Bq BqNonnegative solutionBound alpha Cv n more site _ selEq unaffected nodeEq
    one small Cx radiusBound ?_
  rcases nearBranch with ⟨n', e', live, e, -, eAt, positionsNear⟩ | ⟨ei, ej, endPair, pairNear⟩
  · -- the external position condition
    left
    obtain ⟨Y, earlierY, n'In, e'At, -⟩ := live
    have n'Rest : n' ∈ rest := by
      rw [restEq]
      exact earlier_atoms_subset_remainingB select _ (output_elementaryCore output leaf) n B block
        Y earlierY n'In
    obtain ⟨y, hy⟩ := (image n').mp (Finset.mem_union_right _ n'Rest)
    have yNe : y ≠ site := by
      intro same
      subst same
      have siteMem : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom y ∈
          B.atoms := by
        rw [siteEq]
        exact aMem
      exact Finset.disjoint_left.mp disjoint siteMem (hy ▸ n'Rest)
    obtain ⟨P', hP', atP'⟩ := prefix_port_of_target output leaf select noTwo n bound y e'
      (by rw [e'At, hy])
    obtain ⟨Pe, hPe, atPe⟩ := portAt e eAt
    exact ⟨P', by rw [atP']; exact yNe, Pe, atPe, by rw [hPe, hP']; exact positionsNear⟩
  · -- the end pair
    right
    obtain ⟨atI, atJ, different, -, -, nonserial⟩ := endPair
    obtain ⟨Pi, hPi, atPi⟩ := portAt ei atI
    obtain ⟨Pj, hPj, atPj⟩ := portAt ej atJ
    refine ⟨Pi, Pj, atPi, atPj, fun same => different (by rw [← hPi, ← hPj, same]), ?_, ?_⟩
    · intro kindO serial
      have targetKind : (output.word.target leaf.1).incidence.atomKind a = .O := by
        rw [← siteEq, ← (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atomKind]
        exact kindO
      have targetSerial := (faithful Pi Pj).mp serial
      rw [hPi, hPj] at targetSerial
      exact nonserial targetKind targetSerial
    · rw [hPi, hPj]
      exact pairNear

end Transfer

/-! ## The named input of the dispatch, reduced to the initial-link branches -/

section Reduction

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **Named transfer: a good `{4}` only through an initial link** (Definition
9.4(3e), `(e, e′) ∈ L` or `(ei, ej) ∈ L`): the transfers of
`GoodFourTransfersB` at the good, unmarked `{4}` blocks without a non-link
branch. -/
def GoodFourLinkTransfersB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (beta Bq gamma : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) (Cv Cx : ℝ) : Prop :=
  ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence),
    (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B →
    B.tag = .isolated → BlockFourB output leaf B → BlockGoodB output leaf B →
    ¬ BlockGainMarkedB output leaf B → ¬ BlockFourNearB output leaf B →
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv n more (goodFourCostB d p.epsilon Cx Cv)

/-- **The named input `GoodFourTransfersB` from the initial-link branches.**
The non-link branches of (3e) are derived (`goodFour_near_transferB`). -/
theorem goodFourTransfersB_of_linkTransfersB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (Cv Cx : ℝ)
    (small : p.epsilon ≤ Real.exp (-(goodFourThreshold d input.tau)))
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (links : GoodFourLinkTransfersB p hd two f0 finite output leaf select noTwo beta Bq gamma q
      ell before highest Cv Cx) :
    GoodFourTransfersB p hd two f0 finite output leaf select noTwo beta Bq gamma q ell before
      highest Cv Cx := by
  intro alpha choices orientations schedule theta n more B block isolated four good notGain
  by_cases near : BlockFourNearB output leaf B
  · exact goodFour_near_transferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before highest T
      horizon Bq BqNonnegative solutionBound alpha Cv n more B block isolated near small Cx
      radiusBound
  · exact links alpha choices orientations schedule theta n more B block isolated four good
      notGain near

end Reduction

end

end Boltzmann.Estimates.Section92ActualGoodFourTransferB
