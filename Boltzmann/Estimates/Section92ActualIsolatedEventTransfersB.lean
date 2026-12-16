module

public import Boltzmann.Estimates.Section92ActualEventTransfersB
public import Boltzmann.Estimates.Section92ActualIsolatedGoodEventMass
public import Boltzmann.Estimates.Section92ActualThirtyThreeBLeafTimeDomainB

/-!
# Isolated good `{4}`, good `{44}` and bad `{4}` node transfers

Locked arXiv:2408.07818v3: Definition 9.4(2a),(3d),(3e) (printed p. 76 and
pp. 83–84), Propositions 9.1(3), 9.2(2), 9.3(3) (pp. 75–83), the fold
(9.74)–(9.80) with the local bounds (9.78) (pp. 88–89).

The isolated event transfer `actual_prefix_isolated_event_transferB` of
`Section92ActualEventTransfersB`, instantiated with the event masses of
`Section92ActualIsolatedGoodEventMass` on the fold's own isolated kernel.

* `covered_speed_gaussian_actual_prefix_piece_boxB` (derived support): on the
  support of the prefix lift, the piece reading lies in `boxEvent` of the
  piece's layers with the original width `input.tau`: the strict time domain
  (7.5) (`covered_speed_gaussian_actual_prefix_leaf_time_domainB`), the
  velocity cap on every piece edge and the position box around the prefix
  lattice center, each read through the unaffected cut
  (`isolated_piece_phaseB`), given `radiusBound` (the prefix box radius
  `originalLineTubeRadius` at the cap is at most `|log ε|^Cx`).
* `covered_speed_gaussian_actual_prefix_piece_restrictionB` (derived
  support): the piece reading is the reading of a state of the leaf's
  goodness restriction, edge by edge at the target edges
  `prefixPieceTargetEdgeB`. Hence the Definition 9.4 pair conditions on those
  target edges give the (9.49) event of a `{44}`
  (`covered_speed_gaussian_actual_prefix_piece_fortyFour_nearB`) and the pair
  alternatives of the (9.16) event of a `{4}`
  (`covered_speed_gaussian_actual_prefix_piece_four_pair_nearB`).
* `actual_prefix_isolated_bad_four_transferB`: cost
  `ε^(-(d-1)) |log ε|^K` on the box.
* `actual_prefix_isolated_good_four_transferB`: cost
  `ε^υ ε^(-(d-1)) |log ε|^K` on box ∩ (9.16), with the near support as the
  premise `near` (it allows the external alternative with a center `xStar f`
  read at the free state); `actual_prefix_isolated_good_four_pair_transferB`
  derives `near` from a position-pair or velocity-pair condition and
  `actual_prefix_isolated_good_four_external_transferB` from the external
  position condition (3e)(i) with an edge of the free output, read through
  the unaffected cut (`isolated_free_phaseB`).
* `actual_prefix_isolated_good_fortyFour_transferB`: cost `ε^υ |log ε|^K` on
  box ∩ (9.49), the near support derived from `PositionsNear` and
  `VelocitiesNearWeak` at the target edges of the piece's two free ports.

## Premises left open

* `{4}`: the piece has exactly one atom (`one`, in `FourShapeB` with a
  free choice of schedule and presentations naming the slots). The fullness
  of the piece (`isolated_piece_isFullB`, from the unaffected cut of the full
  remainder) and its bottom shape (`fixed_output_single_bottom_shapeB`, the
  fixed output has no empty edge) are derived.
* `{44}`: the certificate `FortyFourShapeB` (the whole pair, its two free
  ports, regular after fixing, `{33A}` after fixing, the bond, a single
  component).
* Neither is derived from the classification: no public reader exposes the
  plan block of a prefix index (`actual_build_prefix_headB` exposes only the
  node).
* The identification of the Definition 9.4 ports of the leaf's component with
  the piece's slots/ports: the pair conditions are stated at the target edges
  read from the piece (`prefixPieceTargetEdgeB`).
* `radiusBound`, a numerical condition on the constants and `ε` only; it
  holds with `Cx = Cv + 1` as soon as `|log ε| ≥ 1` and
  `√d + H·(1 + 2N) ≤ |log ε|` on every line
  (`originalLineTubeRadius_le_log_power`).
* The initial-link and initial-gain branches of (3e) (the weighted masses
  of `Section92ActualIsolatedGoodEventMass`) are not instantiated: they need
  the initial-link factor of the integrand as a multiplicative weight, which
  the fold's test does not expose.

## Nonclaims

No goodness classification of the actual node, no whole (9.78) rate, no
(9.54) absorption, no Proposition 9.7.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualIsolatedEventTransfersB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2 Section92ActualPrefixRestrictionSupportB
open Section92ActualEventFoldB Section92ActualEventTransfersB
open Section92ActualIsolatedGoodEventMass Section92ActualThirtyThreeBLeafTimeDomainB
open scoped ENNReal

noncomputable section

/-! ## The piece reading of an isolated cut -/

section Piece

/-- The original edge read by an edge of the fixed output of an unaffected
cut (the isolated piece). -/
def isolatedPieceEdgeB (M : MoleculeData) (path : M.WellFormed)
    (selection : Finset M.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      path.linePathWellFormed selection))
    (edge : (generalCutOutputData M path selection false).incidence.Edge) : M.incidence.Edge :=
  (MixedFixedRootComposition.unaffectedEdgeEquiv M path selection unaffected).symm
    (generalCutOutputEdgeEquiv M path selection false edge).val

/-- Every edge of the isolated piece carries the phase of its original edge. -/
theorem isolated_piece_phaseB (M : MoleculeData) (path : M.WellFormed)
    (selection : Finset M.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      path.linePathWellFormed selection)) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d M.incidence)
    (edge : (generalCutOutputData M path selection false).incidence.Edge) :
    (ThirtyThreeB.leafReader M path selection d state).1 edge =
      state.1 (isolatedPieceEdgeB M path selection unaffected edge) := by
  have read := MixedFixedRootComposition.phaseReader_unaffectedEdgeEquiv M path selection
    unaffected d state.1 (isolatedPieceEdgeB M path selection unaffected edge)
  dsimp only [isolatedPieceEdgeB] at read
  rw [Equiv.apply_symm_apply] at read
  exact read


/-- The original edge read by an edge of the free output of an unaffected
cut. -/
def isolatedFreeEdgeB (M : MoleculeData) (path : M.WellFormed)
    (selection : Finset M.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      path.linePathWellFormed selection))
    (edge : (generalCutOutputData M path selection true).incidence.Edge) : M.incidence.Edge :=
  (MixedFixedRootComposition.unaffectedEdgeEquiv M path selection unaffected).symm
    (generalCutOutputEdgeEquiv M path selection true edge).val

/-- Every edge of the free output of an unaffected cut carries the phase of
its original edge. -/
theorem isolated_free_phaseB (M : MoleculeData) (path : M.WellFormed)
    (selection : Finset M.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      path.linePathWellFormed selection)) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d M.incidence)
    (edge : (generalCutOutputData M path selection true).incidence.Edge) :
    (ActualNativeKeptFreeReadback.freeReader M path selection d state).1 edge =
      state.1 (isolatedFreeEdgeB M path selection unaffected edge) := by
  have read := MixedFixedRootComposition.phaseReader_unaffectedEdgeEquiv M path selection
    unaffected d state.1 (isolatedFreeEdgeB M path selection unaffected edge)
  dsimp only [isolatedFreeEdgeB] at read
  rw [Equiv.apply_symm_apply] at read
  exact read

end Piece

/-! ## The prefix box radius at a logarithmic power -/

/-- **The prefix box radius is a logarithmic power** for `ε` small: if
`|log ε| ≥ 1`, `Cv ≥ 0` and `√d + H·(1 + 2N) ≤ |log ε|` (with `H` the
original clock horizon and `N` the atom count of the line, both fixed before
`ε`), then the radius `originalLineTubeRadius` at the cap `|log ε|^Cv` is at
most `|log ε|^(Cv + 1)`. This discharges `radiusBound` below with
`Cx = Cv + 1`. -/
theorem originalLineTubeRadius_le_log_power (d : ℕ) (data : MoleculeData)
    (hpath : data.incidence.LinePathWellFormed) (tau : PositiveLayerWidth)
    {epsilon Cv : ℝ} (CvNonnegative : 0 ≤ Cv) (logOne : 1 ≤ |Real.log epsilon|)
    (line : data.incidence.Line)
    (small : Real.sqrt (d : ℝ) + ActualOriginalClockHorizon.originalClockHorizon data tau *
      (1 + 2 * (ActualOriginalClockHorizon.originalLineAtomCount hpath line : ℝ)) ≤
        |Real.log epsilon|) :
    ActualOriginalClockHorizon.originalLineTubeRadius d data hpath tau
        (|Real.log epsilon| ^ Cv) line ≤ |Real.log epsilon| ^ (Cv + 1) := by
  have powerOne : 1 ≤ |Real.log epsilon| ^ Cv := Real.one_le_rpow logOne CvNonnegative
  have horizonNonnegative : 0 ≤ ActualOriginalClockHorizon.originalClockHorizon data tau := by
    unfold ActualOriginalClockHorizon.originalClockHorizon
    positivity
  have sqrtNonnegative : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have countNonnegative :
      0 ≤ (ActualOriginalClockHorizon.originalLineAtomCount hpath line : ℝ) := by positivity
  rw [Real.rpow_add_one (by positivity : |Real.log epsilon| ≠ 0)]
  unfold ActualOriginalClockHorizon.originalLineTubeRadius
  set L := |Real.log epsilon| ^ Cv
  set H := ActualOriginalClockHorizon.originalClockHorizon data tau
  set N := (ActualOriginalClockHorizon.originalLineAtomCount hpath line : ℝ)
  have scaled := mul_le_mul_of_nonneg_left small (zero_le_one.trans powerOne)
  nlinarith [mul_nonneg sqrtNonnegative (sub_nonneg.mpr powerOne)]

/-! ## The isolated piece at a prefix index -/

section PrefixPiece

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- The isolated piece (fixed output) of a selection at the prefix index `n`. -/
abbrev prefixPieceB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom) :
    MoleculeData :=
  generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
    (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection false

/-- The word-leaf target edge read by an edge of the isolated piece at the
prefix index `n` (through the unaffected cut and the literal prefix walk). -/
abbrev prefixPieceTargetEdgeB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf.linePathWellFormed
        selection))
    (edge : (prefixPieceB output leaf select noTwo n selection).incidence.Edge) :
    (output.word.target leaf.1).incidence.Edge :=
  actualBuildPrefixOriginalEdgeB output leaf select noTwo n
    (isolatedPieceEdgeB (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection unaffected edge)

end PrefixPiece

/-! ## Structural facts of the fixed output -/

section Structure

/-- The fixed output of a general cut has no empty edge: every empty edge is
allocated to the free output. -/
theorem fixed_output_no_emptyB (M : MoleculeData) (path : M.WellFormed)
    (selection : Finset M.incidence.Atom)
    (edge : (generalCutOutputData M path selection false).incidence.Edge) :
    (generalCutOutputData M path selection false).incidence.edgeForm edge ≠ .emptyEnd := by
  intro empty
  have whole := MoleculeData.GeneralCutOutputCarriers.generalCutOutputEdgeEquiv_edgeForm M path
    selection false edge
  rw [empty] at whole
  have free := MoleculeData.GeneralCutComponents.generalCutEdgeFree_of_emptyEnd M path selection
    _ whole
  have allocation := MoleculeData.GeneralCutOutputCarriers.generalCutOutputEdgeEquiv_allocation
    M path selection false edge
  exact (of_decide_eq_false allocation) free

/-- **The isolated piece of a full molecule is full.** Every piece edge
carries the edge form of its original edge (the cut is unaffected), and the
original has no fixed end. -/
theorem isolated_piece_isFullB (M : MoleculeData) (path : M.WellFormed) (full : M.IsFull)
    (selection : Finset M.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      path.linePathWellFormed selection)) :
    (generalCutOutputData M path selection false).incidence.IsFull := by
  have noFixed : ∀ edge : M.incidence.Edge, M.incidence.edgeForm edge ≠ .nonemptyEnd .fixed := by
    intro edge fixed
    have member : edge ∈ M.incidence.fixedEndEdges :=
      (RawIncidence.mem_fixedEndEdges _ edge).mpr fixed
    have empty : M.incidence.fixedEndEdges = ∅ := full
    rw [empty] at member
    exact Finset.notMem_empty edge member
  show (generalCutOutputData M path selection false).incidence.fixedEndEdges = ∅
  apply Finset.eq_empty_of_forall_notMem
  intro edge member
  rw [RawIncidence.mem_fixedEndEdges] at member
  have whole := MoleculeData.GeneralCutOutputCarriers.generalCutOutputEdgeEquiv_edgeForm M path
    selection false edge
  have same : (generalCutOutputEdgeEquiv M path selection false edge).val =
      MixedFixedRootComposition.unaffectedEdgeEquiv M path selection unaffected
        (isolatedPieceEdgeB M path selection unaffected edge) := by
    unfold isolatedPieceEdgeB
    rw [Equiv.apply_symm_apply]
  rw [same, MixedFixedRootComposition.edgeForm_unaffectedEdgeEquiv M path selection unaffected,
    member] at whole
  exact noFixed _ whole

/-- **A one-atom fixed output has the bottom shape of its atom**, for every
schedule and presentation family: its bottom ends are the two bottom slots of
the atom (no empty edge, `fixed_output_no_emptyB`). -/
theorem fixed_output_single_bottom_shapeB (M : MoleculeData) (path : M.WellFormed)
    (selection : Finset M.incidence.Atom)
    (schedule : (generalCutOutputData M path selection false).incidence.Definition73AtomLinearization)
    (presentations :
      (generalCutOutputData M path selection false).incidence.Definition73AtomBranchPresentationFamily)
    (one : (generalCutOutputData M path selection false).incidence.atomCount = 1)
    (edge : (generalCutOutputData M path selection false).incidence.Edge) :
    (generalCutOutputData M path selection false).incidence.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
        edge = (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1 := by
  have pieceWellFormed := generalCutOutputData_wellFormed M path selection false
  have cardinal :
      Fintype.card (generalCutOutputData M path selection false).incidence.Atom = 1 := by
    simpa only [Identity.card] using one
  obtain ⟨_chosen, unique⟩ := Fintype.card_eq_one_iff.mp cardinal
  have onlyAtom (other : (generalCutOutputData M path selection false).incidence.Atom) :
      other = schedule.atomAt (Fin.cast one.symm (0 : Fin 1)) :=
    (unique other).trans (unique _).symm
  exact OrientedTwoAtomCutCarriers.single_atom_bottom_shape pieceWellFormed.linePathWellFormed
    pieceWellFormed.parentAcyclic _ onlyAtom (fixed_output_no_emptyB M path selection)
      (presentations _) edge

end Structure

/-! ## Shape certificates of the piece -/

section Shapes

/-- **The `{4}` slot data of an isolated piece**: a schedule and a presentation
family of the piece (any; they only name the four original slots) and the
one premise that is not derived, `one`: the piece has exactly one atom. The
fullness and the bottom shape of the event-mass bounds are derived
(`isolated_piece_isFullB`, `fixed_output_single_bottom_shapeB`). `one` is not
derived: no public reader exposes the plan block of a prefix index. -/
structure FourShapeB (B : MoleculeData) where
  schedule : B.incidence.Definition73AtomLinearization
  presentations : B.incidence.Definition73AtomBranchPresentationFamily
  one : B.incidence.atomCount = 1

/-- The original slot edge `i` of the single atom of a `{4}` piece. -/
abbrev FourShapeB.slot {B : MoleculeData} (four : FourShapeB B) (i : Fin 4) : B.incidence.Edge :=
  slotEdge four.schedule four.presentations four.one i

/-- **The `{44}` shape certificate of an isolated piece**: the structural
premises of `isolated_good_fortyFour_kernel_event_mass_le` (the whole `{44}`
pair, its two free ports, regular after fixing, `{33A}` after fixing, the
bond, a single molecule component). The regularity after fixing is not a
clause of Definition 9.4(3d). Not derived here. -/
structure FortyFourShapeB (B : MoleculeData) where
  pieceShape : B.incidence.PieceIsFortyFour Finset.univ Finset.univ
  F : B.incidence.Atom
  G : B.incidence.Atom
  different : F ≠ G
  wholePair : ({F, G} : Finset B.incidence.Atom) = Finset.univ
  first : B.incidence.Port
  last : B.incidence.Port
  firstOwner : B.incidence.portAtom first = F
  lastOwner : B.incidence.portAtom last = G
  firstFree : (B.incidence.pairPiece F G).IsFreePort first
  lastFree : (B.incidence.pairPiece F G).IsFreePort last
  firstRegular : (B.incidence.pairPiece F G).RegularAfterFixing first
  lastRegular : (B.incidence.pairPiece F G).RegularAfterFixing last
  after : B.incidence.IsThirtyThreeAAfterFixing Finset.univ F G last ∨
    B.incidence.IsThirtyThreeAAfterFixing Finset.univ G F first
  bond : B.incidence.Edge
  bondForm : B.incidence.edgeForm bond = .bond
  single : ∀ c : B.incidence.MoleculeComponent, c = B.incidence.moleculeComponentOfEdge bond

end Shapes

/-! ## The support of the piece reading -/

section Support

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- The prefix box center of an edge of the isolated piece: the lattice point
of the bottom end of its original line, as in the default fold. -/
def prefixPieceCenterB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (n : ℕ)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf.linePathWellFormed
        selection))
    (edge : (prefixPieceB output leaf select noTwo n selection).incidence.Edge) : Position d :=
  latticePosition (alpha (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
    (source.molecule.data.incidence.lineOfEdge (actualPrefixSourceEdgeB p output leaf select noTwo n
      (isolatedPieceEdgeB (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection unaffected
          edge)))))

/-- **The box of the isolated piece on the support.** On the support of the
prefix lift, the piece reading lies in `boxEvent` of the piece's layers with
the original width: the strict time domain (7.5)
(`covered_speed_gaussian_actual_prefix_leaf_time_domainB`), the velocity cap
on every piece edge and the position box around the prefix lattice center
(read through the unaffected cut), provided the prefix box radius is at most
`|log ε|^Cx` (`radiusBound`, a condition on the constants and `ε` only). -/
theorem covered_speed_gaussian_actual_prefix_piece_boxB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ)
    (bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf.linePathWellFormed
        selection))
    (Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx) :
    ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv n bound scalar parent ≠ 0 →
        ThirtyThreeB.leafReader (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection d parent ∈
          boxEvent (prefixPieceB output leaf select noTwo n selection).layers input.tau p.epsilon
            Cx Cv (prefixPieceCenterB p output leaf select noTwo alpha n selection unaffected) := by
  intro scalar parent nonzero
  have nonzero' : (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta q ell before highest n bound).1.lift
        (fun b original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
          select noTwo choices orientations schedule theta beta Bq alpha Cv original *
            (fun _ _ => (1 : ℝ≥0∞)) b original) scalar parent ≠ 0 := by
    simpa only [mul_one] using nonzero
  have domain := covered_speed_gaussian_actual_prefix_leaf_time_domainB p hd two f0 finite output
    leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv n bound selection _ scalar parent
        nonzero'
  have capped := covered_speed_gaussian_actual_prefix_velocity_capB p hd two f0 finite output
    leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv n bound _ scalar parent nonzero'
  have boxed := covered_speed_gaussian_actual_prefix_position_boxB p hd two f0 finite output
    leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv n bound _ scalar parent nonzero'
  simp only [boxEvent, Set.mem_ofPred_eq]
  refine ⟨domain, fun edge => ⟨?_, ?_⟩⟩
  · rw [isolated_piece_phaseB _ _ _ unaffected]
    exact (boxed _).trans (radiusBound _)
  · rw [isolated_piece_phaseB _ _ _ unaffected]
    exact capped _

/-- **The goodness restriction read on the piece.** On the support of the
prefix lift, the piece reading is the reading of a state `z` of the leaf's
goodness restriction: every piece edge carries the phase of `z` at its target
edge. Every Definition 9.4 condition on those target edges therefore reaches
the piece reading. -/
theorem covered_speed_gaussian_actual_prefix_piece_restrictionB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ)
    (bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf.linePathWellFormed
        selection)) :
    ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv n bound scalar parent ≠ 0 →
        ∃ z ∈ (goodnessContext input output.word leaf).restriction,
          ∀ edge, (ThirtyThreeB.leafReader
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection d
              parent).1 edge =
            z.1 (prefixPieceTargetEdgeB output leaf select noTwo n selection unaffected edge) := by
  intro scalar parent nonzero
  obtain ⟨z, member, _regular, read⟩ := covered_speed_gaussian_actual_prefix_restrictionB p hd two
    f0 finite output leaf select noTwo choices orientations schedule theta tau_same beta
      betaPositive q ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv n bound
        (fun _ _ => 1) scalar parent (by simpa only [mul_one] using nonzero)
  refine ⟨z, member, fun edge => ?_⟩
  rw [isolated_piece_phaseB _ _ _ unaffected, ← read]
  exact actual_build_prefix_all_edge_phase_readbackB output leaf select noTwo n d z _

/-- **The (9.49) near event of a `{44}` piece on the support**, from the
Definition 9.4(3d) conditions `PositionsNear` and `VelocitiesNearWeak` of the
leaf's goodness context, read at the target edges of the two piece edges. -/
theorem covered_speed_gaussian_actual_prefix_piece_fortyFour_nearB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ)
    (bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf.linePathWellFormed
        selection))
    (a b : (prefixPieceB output leaf select noTwo n selection).incidence.Edge)
    (positionsNear : (goodnessContext input output.word leaf).PositionsNear
      (prefixPieceTargetEdgeB output leaf select noTwo n selection unaffected a)
      (prefixPieceTargetEdgeB output leaf select noTwo n selection unaffected b))
    (velocitiesNear : (goodnessContext input output.word leaf).VelocitiesNearWeak
      (prefixPieceTargetEdgeB output leaf select noTwo n selection unaffected a)
      (prefixPieceTargetEdgeB output leaf select noTwo n selection unaffected b)) :
    ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv n bound scalar parent ≠ 0 →
        ThirtyThreeB.leafReader (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection d parent ∈
          fortyFourNearEvent p.epsilon a b := by
  intro scalar parent nonzero
  obtain ⟨z, member, read⟩ := covered_speed_gaussian_actual_prefix_piece_restrictionB p hd two
    f0 finite output leaf select noTwo choices orientations schedule theta tau_same beta
      betaPositive q ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv n bound
        selection unaffected scalar parent nonzero
  show _ ∧ _
  rw [read a, read b]
  exact ⟨positionsNear z member, velocitiesNear z member⟩

/-- **A pair alternative of the (9.16) near event of a `{4}` piece on the
support**, from the Definition 9.4(3e) pair conditions `PositionsNear` or
`VelocitiesNear` of the leaf's goodness context, read at the target edges of
the two piece edges. The external center is arbitrary. -/
theorem covered_speed_gaussian_actual_prefix_piece_four_pair_nearB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ)
    (bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf.linePathWellFormed
        selection))
    (a b : (prefixPieceB output leaf select noTwo n selection).incidence.Edge)
    (pairNear : (goodnessContext input output.word leaf).PositionsNear
        (prefixPieceTargetEdgeB output leaf select noTwo n selection unaffected a)
        (prefixPieceTargetEdgeB output leaf select noTwo n selection unaffected b) ∨
      (goodnessContext input output.word leaf).VelocitiesNear
        (prefixPieceTargetEdgeB output leaf select noTwo n selection unaffected a)
        (prefixPieceTargetEdgeB output leaf select noTwo n selection unaffected b))
    (xStar : Position d) :
    ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv n bound scalar parent ≠ 0 →
        ThirtyThreeB.leafReader (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection d parent ∈
          fourNearEvent p.epsilon a b xStar := by
  intro scalar parent nonzero
  obtain ⟨z, member, read⟩ := covered_speed_gaussian_actual_prefix_piece_restrictionB p hd two
    f0 finite output leaf select noTwo choices orientations schedule theta tau_same beta
      betaPositive q ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv n bound
        selection unaffected scalar parent nonzero
  show _ ∨ _ ∨ _
  rw [read a, read b]
  rcases pairNear with near | near
  · exact Or.inl (near z member)
  · exact Or.inr (Or.inr (near z member))


/-- **The external alternative of the (9.16) near event of a `{4}` piece on
the support**, from the Definition 9.4(3e)(i) condition `PositionsNear` of the
leaf's goodness context between the target edge of a piece edge `a` and the
target edge of an edge `external` of the free output (an edge of an earlier
component, still free at this node). The external center is the position of
`external` in the free reading of the parent. -/
theorem covered_speed_gaussian_actual_prefix_piece_four_external_nearB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ)
    (bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf.linePathWellFormed
        selection))
    (a b : (prefixPieceB output leaf select noTwo n selection).incidence.Edge)
    (external : (generalCutOutputData
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection true).incidence.Edge)
    (positionsNear : (goodnessContext input output.word leaf).PositionsNear
      (prefixPieceTargetEdgeB output leaf select noTwo n selection unaffected a)
      (actualBuildPrefixOriginalEdgeB output leaf select noTwo n
        (isolatedFreeEdgeB (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection unaffected
            external))) :
    ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv n bound scalar parent ≠ 0 →
        ThirtyThreeB.leafReader (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection d parent ∈
          fourNearEvent p.epsilon a b
            ((ActualNativeKeptFreeReadback.freeReader
              (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
              (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection d
                parent).1 external).1 := by
  intro scalar parent nonzero
  obtain ⟨z, member, _regular, read⟩ := covered_speed_gaussian_actual_prefix_restrictionB p hd two
    f0 finite output leaf select noTwo choices orientations schedule theta tau_same beta
      betaPositive q ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv n bound
        (fun _ _ => 1) scalar parent (by simpa only [mul_one] using nonzero)
  show _ ∨ _ ∨ _
  refine Or.inr (Or.inl ?_)
  rw [isolated_piece_phaseB _ _ _ unaffected, isolated_free_phaseB _ _ _ unaffected, ← read,
    actual_build_prefix_all_edge_phase_readbackB, actual_build_prefix_all_edge_phase_readbackB]
  exact positionsNear z member

end Support

/-! ## The isolated `{4}` and `{44}` node transfers -/

section Transfers

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **Bad `{4}` (Definition 9.4(2a), Proposition 9.1(3)).** At an isolated
node whose piece has one atom (`one`), the piece reading lies on the support
in the box event (derived), whose normalized mass is at most
`ε^(-(d-1)) |log ε|^K` (`isolated_four_kernel_box_mass_le`, with the
canonical schedule and presentations of the piece; fullness and bottom shape
derived). -/
theorem actual_prefix_isolated_bad_four_transferB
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
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf.linePathWellFormed
        selection))
    (nodeEq : actualPrefixNodeB output leaf select noTwo index more =
      PeelNodeB.ofKept selection (.isolated selection unaffected))
    (one : (prefixPieceB output leaf select noTwo index selection).incidence.atomCount = 1)
    (small : p.epsilon ≤ Real.exp (-(fourThreshold d input.tau)))
    (Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx) :
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv index more
      (ENNReal.ofReal (p.epsilon ^ (-((d : ℝ) - 1)) *
        |Real.log p.epsilon| ^ fourLogExponent d Cx Cv)) :=
  actual_prefix_isolated_event_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv index more selection unaffected
        nodeEq
        (fun _ => boxEvent (prefixPieceB output leaf select noTwo index selection).layers
          input.tau p.epsilon Cx Cv
            (prefixPieceCenterB p output leaf select noTwo alpha index selection unaffected))
        (fun _ => measurableSet_boxEvent _ _ _ _ _ _)
        (covered_speed_gaussian_actual_prefix_piece_boxB p hd two f0 finite output leaf select
          noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
            highest T horizon Bq BqNonnegative solutionBound alpha Cv index
              (Or.inl (Nat.lt_of_succ_lt more)) selection unaffected Cx radiusBound)
        _ (fun _ boundary => isolated_four_kernel_box_mass_le
          (prefixPieceB output leaf select noTwo index selection)
          (generalCutOutputData_wellFormed
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection false)
          (by omega) (canonicalSchedule (generalCutOutputData_wellFormed
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection false))
          (isolated_piece_isFullB _ _
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).full selection
              unaffected)
          (canonicalFamily (generalCutOutputData_wellFormed
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection false))
          one (fixed_output_single_bottom_shapeB _ _ selection _ _ one)
          (prefixPieceB output leaf select noTwo index selection).layers input.tau
          p.epsilon_positive small Cx Cv _ boundary)

/-- **Good `{4}` (Definition 9.4(3e), Proposition 9.2(2)), with a near
support.** At an isolated node whose piece has one atom (`four.one`; the
slots are named by `four.schedule`, `four.presentations`; fullness and bottom
shape derived), for a legal slot pair `(i, j)` and an external center `xStar f`
read at the free state `f`, with the support statement `near` of the (9.16)
alternatives ("the prefix lift is nonzero ⇒ the piece reading lies in
`fourNearEvent` of the slots and `xStar` of the free reading"), the box being
derived, the node transfers with cost
`ε^υ · ε^(-(d-1)) · |log ε|^K` (`isolated_good_four_kernel_event_mass_le`). -/
theorem actual_prefix_isolated_good_four_transferB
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
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf.linePathWellFormed
        selection))
    (nodeEq : actualPrefixNodeB output leaf select noTwo index more =
      PeelNodeB.ofKept selection (.isolated selection unaffected))
    (four : FourShapeB (prefixPieceB output leaf select noTwo index selection))
    (i j : Fin 4) (hij : i ≠ j)
    (hlegal : (prefixPieceB output leaf select noTwo index selection).incidence.atomKind
        (four.schedule.atomAt (Fin.cast four.one.symm (0 : Fin 1))) = .O →
      ({i, j} : Finset (Fin 4)) ≠ {0, 2} ∧ ({i, j} : Finset (Fin 4)) ≠ {1, 3})
    (small : p.epsilon ≤ Real.exp (-(goodFourThreshold d input.tau)))
    (Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (xStar : Definition73AllEdgeRealAssociatedVariables d
      ((actualBuildPrefixFreeRemainderB output leaf select noTwo index).peel
        selection).data.incidence → Position d)
    (near : ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv index
          (Or.inl (Nat.lt_of_succ_lt more)) scalar parent ≠ 0 →
        ThirtyThreeB.leafReader (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection d
              parent ∈
          fourNearEvent p.epsilon (four.slot i) (four.slot j)
            (xStar (ActualNativeKeptFreeReadback.freeReader
              (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
              (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection d
                parent))) :
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv index more
      (ENNReal.ofReal (p.epsilon ^ RawIncidence.upsilon d * p.epsilon ^ (-((d : ℝ) - 1)) *
        |Real.log p.epsilon| ^ goodFourLogExponent d Cx Cv)) :=
  actual_prefix_isolated_event_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv index more selection unaffected
        nodeEq
        (fun free => goodFourEvent (prefixPieceB output leaf select noTwo index selection).layers
          input.tau p.epsilon Cx Cv
            (prefixPieceCenterB p output leaf select noTwo alpha index selection unaffected)
            (four.slot i) (four.slot j) (xStar free))
        (fun _ => measurableSet_goodFourEvent _ _ _ _ _ _ _ _ _)
        (fun scalar parent nonzero =>
          ⟨covered_speed_gaussian_actual_prefix_piece_boxB p hd two f0 finite output leaf select
            noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
              highest T horizon Bq BqNonnegative solutionBound alpha Cv index
                (Or.inl (Nat.lt_of_succ_lt more)) selection unaffected Cx radiusBound scalar parent
                  nonzero,
            near scalar parent nonzero⟩)
        _ (fun free boundary => isolated_good_four_kernel_event_mass_le
          (prefixPieceB output leaf select noTwo index selection)
          (generalCutOutputData_wellFormed
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection false)
          hd four.schedule
          (isolated_piece_isFullB _ _
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).full selection
              unaffected)
          four.presentations four.one
          (fixed_output_single_bottom_shapeB _ _ selection four.schedule four.presentations
            four.one) i j hij hlegal
          (prefixPieceB output leaf select noTwo index selection).layers input.tau
          p.epsilon_positive small Cx Cv _ (xStar free) boundary)

/-- **Good `{4}` through a pair condition** (Definition 9.4(3e), the position
pair or the velocity pair alternative): the near support is derived from the
leaf's goodness context, read at the target edges of the two slots. -/
theorem actual_prefix_isolated_good_four_pair_transferB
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
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf.linePathWellFormed
        selection))
    (nodeEq : actualPrefixNodeB output leaf select noTwo index more =
      PeelNodeB.ofKept selection (.isolated selection unaffected))
    (four : FourShapeB (prefixPieceB output leaf select noTwo index selection))
    (i j : Fin 4) (hij : i ≠ j)
    (hlegal : (prefixPieceB output leaf select noTwo index selection).incidence.atomKind
        (four.schedule.atomAt (Fin.cast four.one.symm (0 : Fin 1))) = .O →
      ({i, j} : Finset (Fin 4)) ≠ {0, 2} ∧ ({i, j} : Finset (Fin 4)) ≠ {1, 3})
    (small : p.epsilon ≤ Real.exp (-(goodFourThreshold d input.tau)))
    (Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (pairNear : (goodnessContext input output.word leaf).PositionsNear
        (prefixPieceTargetEdgeB output leaf select noTwo index selection unaffected (four.slot i))
        (prefixPieceTargetEdgeB output leaf select noTwo index selection unaffected
          (four.slot j)) ∨
      (goodnessContext input output.word leaf).VelocitiesNear
        (prefixPieceTargetEdgeB output leaf select noTwo index selection unaffected (four.slot i))
        (prefixPieceTargetEdgeB output leaf select noTwo index selection unaffected
          (four.slot j))) :
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv index more
      (ENNReal.ofReal (p.epsilon ^ RawIncidence.upsilon d * p.epsilon ^ (-((d : ℝ) - 1)) *
        |Real.log p.epsilon| ^ goodFourLogExponent d Cx Cv)) :=
  actual_prefix_isolated_good_four_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv index more selection unaffected
        nodeEq four i j hij hlegal small Cx radiusBound (fun _ => 0)
        (covered_speed_gaussian_actual_prefix_piece_four_pair_nearB p hd two f0 finite output leaf
          select noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
            highest T horizon Bq BqNonnegative solutionBound alpha Cv index
              (Or.inl (Nat.lt_of_succ_lt more)) selection unaffected (four.slot i) (four.slot j)
                pairNear 0)

/-- **Good `{44}` (Definition 9.4(3d), Proposition 9.3(3)).** At an isolated
node whose piece carries the `{44}` shape certificate, the (9.49) near event
of its two free ports on the support is derived from the Definition 9.4(3d)
conditions `PositionsNear` and `VelocitiesNearWeak` of the leaf's goodness
context at the target edges of the two ports, the box being derived; the node
transfers with cost `ε^υ |log ε|^K`
(`isolated_good_fortyFour_kernel_event_mass_le`). -/
theorem actual_prefix_isolated_good_fortyFour_transferB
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
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf.linePathWellFormed
        selection))
    (nodeEq : actualPrefixNodeB output leaf select noTwo index more =
      PeelNodeB.ofKept selection (.isolated selection unaffected))
    (fortyFour : FortyFourShapeB (prefixPieceB output leaf select noTwo index selection))
    (small : p.epsilon ≤ Real.exp (-(goodFortyFourThreshold d input.tau)))
    (Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (positionsNear : (goodnessContext input output.word leaf).PositionsNear
      (prefixPieceTargetEdgeB output leaf select noTwo index selection unaffected
        ((prefixPieceB output leaf select noTwo index selection).incidence.portEdge
          fortyFour.first))
      (prefixPieceTargetEdgeB output leaf select noTwo index selection unaffected
        ((prefixPieceB output leaf select noTwo index selection).incidence.portEdge
          fortyFour.last)))
    (velocitiesNear : (goodnessContext input output.word leaf).VelocitiesNearWeak
      (prefixPieceTargetEdgeB output leaf select noTwo index selection unaffected
        ((prefixPieceB output leaf select noTwo index selection).incidence.portEdge
          fortyFour.first))
      (prefixPieceTargetEdgeB output leaf select noTwo index selection unaffected
        ((prefixPieceB output leaf select noTwo index selection).incidence.portEdge
          fortyFour.last))) :
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv index more
      (ENNReal.ofReal (p.epsilon ^ RawIncidence.upsilon d *
        |Real.log p.epsilon| ^ goodFortyFourLogExponent d Cx Cv)) :=
  actual_prefix_isolated_event_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv index more selection unaffected
        nodeEq
        (fun _ => goodFortyFourEvent (prefixPieceB output leaf select noTwo index selection).layers
          input.tau p.epsilon Cx Cv
            (prefixPieceCenterB p output leaf select noTwo alpha index selection unaffected)
            ((prefixPieceB output leaf select noTwo index selection).incidence.portEdge
              fortyFour.first)
            ((prefixPieceB output leaf select noTwo index selection).incidence.portEdge
              fortyFour.last))
        (fun _ => measurableSet_goodFortyFourEvent _ _ _ _ _ _ _ _)
        (fun scalar parent nonzero =>
          ⟨covered_speed_gaussian_actual_prefix_piece_boxB p hd two f0 finite output leaf select
            noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
              highest T horizon Bq BqNonnegative solutionBound alpha Cv index
                (Or.inl (Nat.lt_of_succ_lt more)) selection unaffected Cx radiusBound scalar parent
                  nonzero,
            covered_speed_gaussian_actual_prefix_piece_fortyFour_nearB p hd two f0 finite output
              leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q
                ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv index
                  (Or.inl (Nat.lt_of_succ_lt more)) selection unaffected _ _ positionsNear
                    velocitiesNear scalar parent nonzero⟩)
        _ (fun _ boundary => isolated_good_fortyFour_kernel_event_mass_le hd
          (prefixPieceB output leaf select noTwo index selection)
          (generalCutOutputData_wellFormed
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection false)
          fortyFour.pieceShape fortyFour.F fortyFour.G fortyFour.different fortyFour.wholePair
          fortyFour.first fortyFour.last fortyFour.firstOwner fortyFour.lastOwner
          fortyFour.firstFree fortyFour.lastFree fortyFour.firstRegular fortyFour.lastRegular
          fortyFour.after fortyFour.bond fortyFour.bondForm fortyFour.single input.tau
          p.epsilon_positive small Cx Cv _ boundary)

/-- **Good `{4}` through the external alternative** (Definition 9.4(3e)(i),
position branch): a piece slot `i` near an edge `external` of the free
output (an earlier component, still free at this node); the external center
is read at the free state, and the near support is derived from the leaf's
goodness context at the two target edges. The second slot `j` only fixes the
legal pair of the event-mass bound. -/
theorem actual_prefix_isolated_good_four_external_transferB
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
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf.linePathWellFormed
        selection))
    (nodeEq : actualPrefixNodeB output leaf select noTwo index more =
      PeelNodeB.ofKept selection (.isolated selection unaffected))
    (four : FourShapeB (prefixPieceB output leaf select noTwo index selection))
    (i j : Fin 4) (hij : i ≠ j)
    (hlegal : (prefixPieceB output leaf select noTwo index selection).incidence.atomKind
        (four.schedule.atomAt (Fin.cast four.one.symm (0 : Fin 1))) = .O →
      ({i, j} : Finset (Fin 4)) ≠ {0, 2} ∧ ({i, j} : Finset (Fin 4)) ≠ {1, 3})
    (small : p.epsilon ≤ Real.exp (-(goodFourThreshold d input.tau)))
    (Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (external : (generalCutOutputData
      (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection
        true).incidence.Edge)
    (positionsNear : (goodnessContext input output.word leaf).PositionsNear
      (prefixPieceTargetEdgeB output leaf select noTwo index selection unaffected (four.slot i))
      (actualBuildPrefixOriginalEdgeB output leaf select noTwo index
        (isolatedFreeEdgeB (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection unaffected
            external))) :
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv index more
      (ENNReal.ofReal (p.epsilon ^ RawIncidence.upsilon d * p.epsilon ^ (-((d : ℝ) - 1)) *
        |Real.log p.epsilon| ^ goodFourLogExponent d Cx Cv)) :=
  actual_prefix_isolated_good_four_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv index more selection unaffected
        nodeEq four i j hij hlegal small Cx radiusBound (fun free => (free.1 external).1)
        (covered_speed_gaussian_actual_prefix_piece_four_external_nearB p hd two f0 finite output
          leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell
            before highest T horizon Bq BqNonnegative solutionBound alpha Cv index
              (Or.inl (Nat.lt_of_succ_lt more)) selection unaffected (four.slot i) (four.slot j)
                external positionsNear)

end Transfers

end

end Boltzmann.Estimates.Section92ActualIsolatedEventTransfersB
