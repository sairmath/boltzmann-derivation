module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBStatement
public import Boltzmann.Molecule.Section14RawPhaseShift
public import Boltzmann.Molecule.Section14LocalKernelShift

/-!
# Common phase translation of the explicit `{33B}` leaf densities

Locked arXiv:2408.07818v3, Definition 7.3 (printed p. 64) and
Proposition 9.3(2), Cases 1 and 2 with the stated symmetry (pp. 79–81).

A common translation `z ↦ z + (a, u)` of every edge phase, with every atom
clock kept, is the Galilean change of frame in the associated variables of
Definition 7.3. This file proves that every building block of the three
explicit serial `{33B}` densities commutes with it:

* the contact joints `outputJoint`, `forwardJoint`, their reversal and
  orientation, and the output normal (which is invariant);
* the complete two-atom terminal decoder `terminalPairDecoder`, through the
  existing terminal chart, line chart and zero history;
* the three ordered native densities: for every test `Q`, every boundary
  pair and every offset, the density of `Q` at the translated pair is the
  density of the translated test `Q ∘ shift` at the pair
  (`opposed_orderedBoundaryDensity_shift`,
  `crossBottom_orderedBoundaryDensity_shift`,
  `crossTop_orderedBoundaryDensity_shift`).

Case 1 contains the inverse clock gap `(timeG - timeF)⁻¹`; its identity holds
off the clock diagonal and therefore as an identity of the integrated
density (the diagonal is a single time).

Nonclaims: no source law, no estimate, nothing about Case 3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open Classical MeasureTheory
open FixedTopContactSurface SlotZeroOutputJoint SerialOutputBoundaryChart
open HardSphere.ActualOutputNormal OpposedCCCrossBottomResidual TwoContactJointReversal
open FixedTopSlotSurface CollisionJointReversal Section14RootPhaseShift
open TerminalFixedTopRawSurface BackwardPrefixBase IncomingOMixedTopChart
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## Contact joints -/

/-- The common phase translation of a contact joint; its clock is kept. -/
def jointShift (offset : PhasePoint d) (joint : ContactJoint d) : ContactJoint d :=
  (joint.1, ((joint.2.1.1 + offset, joint.2.1.2 + offset),
    (joint.2.2.1 + offset, joint.2.2.2 + offset)))

@[simp] theorem jointShift_fst (offset : PhasePoint d) (joint : ContactJoint d) :
    (jointShift offset joint).1 = joint.1 := rfl

@[simp] theorem jointShift_snd_fst_fst (offset : PhasePoint d) (joint : ContactJoint d) :
    (jointShift offset joint).2.1.1 = joint.2.1.1 + offset := rfl

@[simp] theorem jointShift_snd_fst_snd (offset : PhasePoint d) (joint : ContactJoint d) :
    (jointShift offset joint).2.1.2 = joint.2.1.2 + offset := rfl

@[simp] theorem jointShift_snd_snd_fst (offset : PhasePoint d) (joint : ContactJoint d) :
    (jointShift offset joint).2.2.1 = joint.2.2.1 + offset := rfl

@[simp] theorem jointShift_snd_snd_snd (offset : PhasePoint d) (joint : ContactJoint d) :
    (jointShift offset joint).2.2.2 = joint.2.2.2 + offset := rfl

/-- The output normal reads only a velocity difference. -/
theorem outputNormal_shift (omega0 : HardSphere.CollisionNormal d) (v y u : Velocity d) :
    outputNormal omega0 (v + u) (y + u) = outputNormal omega0 v y := by
  apply Subtype.ext
  simp only [outputNormal, add_left_inj, add_sub_add_right_eq_sub]

/-- Off the clock diagonal the recovered first output is translated. -/
theorem recoverFirstOutput_shift {timeF timeG : ℝ} (different : timeF ≠ timeG)
    (anchor offset : PhasePoint d) (yG : Velocity d) (xG : Position d) :
    recoverFirstOutput timeF timeG (anchor + offset) (yG + offset.2) (xG + offset.1) =
      recoverFirstOutput timeF timeG anchor yG xG + offset.2 := by
  have gap : timeG - timeF ≠ 0 := sub_ne_zero.mpr (Ne.symm different)
  unfold recoverFirstOutput
  have split : xG + offset.1 + timeG • (yG + offset.2) -
      ((anchor + offset).1 + timeF • (anchor + offset).2) =
        (xG + timeG • yG - (anchor.1 + timeF • anchor.2)) + (timeG - timeF) • offset.2 := by
    simp only [Prod.fst_add, Prod.snd_add, smul_add, sub_smul]
    abel
  rw [split, smul_add, smul_smul, inv_mul_cancel₀ gap, one_smul]

/-- The slot-zero output joint is translated. -/
theorem outputJoint_shift (epsilon : ℝ) (anchor offset : PhasePoint d) (time : ℝ)
    (omega : HardSphere.CollisionNormal d) (u y : Velocity d) :
    outputJoint epsilon (anchor + offset) time omega (u + offset.2) (y + offset.2) =
      jointShift offset (outputJoint epsilon anchor time omega u y) := by
  unfold outputJoint jointShift
  refine Prod.ext rfl (Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
    (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))) <;>
    simp only [Prod.fst_add, Prod.snd_add] <;> module

/-- The forward joint is translated; its serial output uses the existing
covariance of the C serial update. -/
theorem forwardJoint_shift (epsilon : ℝ) (z7 offset : PhasePoint d) (timeG : ℝ)
    (eta : HardSphere.CollisionNormal d) (v6 : Velocity d) :
    forwardJoint epsilon (z7 + offset) timeG eta (v6 + offset.2) =
      jointShift offset (forwardJoint epsilon z7 timeG eta v6) := by
  have z6 : (((z7 + offset).1 - timeG • (v6 + offset.2 - (z7 + offset).2) -
      epsilon • (eta : Velocity d), v6 + offset.2) : PhasePoint d) =
      ((z7.1 - timeG • (v6 - z7.2) - epsilon • (eta : Velocity d), v6) : PhasePoint d) +
        offset := by
    refine Prod.ext ?_ (by simp only [Prod.snd_add])
    simp only [Prod.fst_add, Prod.snd_add]
    module
  unfold forwardJoint jointShift
  simp only [z6]
  have serial := Section14LocalKernelShift.serialOutput_shift AtomKind.C epsilon timeG offset
    ((z7.1 - timeG • (v6 - z7.2) - epsilon • (eta : Velocity d), v6), z7)
  simp only [Section14LocalKernelShift.pairShift] at serial
  rw [serial]

/-- The output joint with a translated perpendicular velocity, in the form
it takes inside the densities. -/
theorem outputJoint_shift_add (epsilon : ℝ) (anchor offset : PhasePoint d) (time : ℝ)
    (omega : HardSphere.CollisionNormal d) (y w : Velocity d) :
    outputJoint epsilon (anchor + offset) time omega (y + offset.2 + w) (y + offset.2) =
      jointShift offset (outputJoint epsilon anchor time omega (y + w) y) := by
  rw [show y + offset.2 + w = y + w + offset.2 by abel]
  exact outputJoint_shift epsilon anchor offset time omega (y + w) y

/-- The same, with the anchor written as a pair of translated components. -/
theorem outputJoint_shift_mk (epsilon : ℝ) (x a : Position d) (v u : Velocity d) (time : ℝ)
    (omega : HardSphere.CollisionNormal d) (y w : Velocity d) :
    outputJoint epsilon (x + a, v + u) time omega (y + u + w) (y + u) =
      jointShift (a, u) (outputJoint epsilon (x, v) time omega (y + w) y) :=
  outputJoint_shift_add epsilon (x, v) (a, u) time omega y w

/-- The forward joint in the form it takes inside the Case 2 densities. -/
theorem forwardJoint_shift_add (epsilon : ℝ) (z7 offset : PhasePoint d) (timeG : ℝ)
    (eta : HardSphere.CollisionNormal d) (alpha : ℝ) (sigma : Velocity d) :
    forwardJoint epsilon (z7 + offset) timeG eta
        (z7.2 + offset.2 + alpha • (eta : Velocity d) + sigma) =
      jointShift offset (forwardJoint epsilon z7 timeG eta
        (z7.2 + alpha • (eta : Velocity d) + sigma)) := by
  rw [show z7.2 + offset.2 + alpha • (eta : Velocity d) + sigma =
    z7.2 + alpha • (eta : Velocity d) + sigma + offset.2 by abel]
  exact forwardJoint_shift epsilon z7 offset timeG eta _

theorem forwardJoint_shift_mk (epsilon : ℝ) (x a : Position d) (v u : Velocity d) (timeG : ℝ)
    (eta : HardSphere.CollisionNormal d) (alpha : ℝ) (sigma : Velocity d) :
    forwardJoint epsilon (x + a, v + u) timeG eta (v + u + alpha • (eta : Velocity d) + sigma) =
      jointShift (a, u) (forwardJoint epsilon (x, v) timeG eta
        (v + alpha • (eta : Velocity d) + sigma)) :=
  forwardJoint_shift_add epsilon (x, v) (a, u) timeG eta alpha sigma

/-- Velocity reversal turns a translation by `(a, u)` into one by `(a, -u)`. -/
theorem reverseSwapJoint_shift (offset : PhasePoint d) (joint : ContactJoint d) :
    reverseSwapJoint (jointShift offset joint) =
      jointShift (offset.1, -offset.2) (reverseSwapJoint joint) := by
  unfold reverseSwapJoint jointShift reversePair
  refine Prod.ext rfl (Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
    (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))) <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.swap, neg_add]

theorem orientJoint_shift (slot : Fin 2) (offset : PhasePoint d) (joint : ContactJoint d) :
    orientJoint slot (jointShift offset joint) = jointShift offset (orientJoint slot joint) := by
  unfold orientJoint jointShift
  split_ifs <;> rfl

/-! ## The complete two-atom terminal decoder -/

section Decoder

variable {M : RawIncidence}

/-- The existing terminal chart commutes with the common translation. -/
theorem terminalRawChart_shift (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed) (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (last : index.val + 1 = M.atomCount) (offset : PhasePoint d)
    (history : Definition73GrowingHistoryPrefix d M (index.val + 1)) :
    terminalRawChart schedule hpath presentations index last
        (section14HistoryPhaseShift (index.val + 1) offset history) =
      stateShift offset (terminalRawChart schedule hpath presentations index last history) := by
  apply (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).injective
  rw [terminalRawChart_coordinates]
  have base := terminalRawChart_coordinates schedule hpath presentations index last history
  rw [definition73AtomOutputHistoryMeasurableEquiv_apply] at base ⊢
  apply Prod.ext
  · funext bottom
    have read := congrFun (congrArg Prod.fst base) bottom
    change history.1 bottom + offset =
      (terminalRawChart schedule hpath presentations index last history).1 bottom.1 + offset
    rw [← read]
    rfl
  · funext atom
    have read : (presentations atom).kernelOutputCoordinates
        (terminalRawChart schedule hpath presentations index last history) =
          history.2 (Fin.cast last.symm (schedule.indexOf atom)) :=
      congrFun (congrArg Prod.snd base) atom
    simp only [section14HistoryPhaseShift]
    rw [← read]
    rfl

/-- The terminal chart at a history equal to a translated history. -/
theorem terminalRawChart_shift_of_eq (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed) (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (last : index.val + 1 = M.atomCount) (offset : PhasePoint d)
    (history shifted : Definition73GrowingHistoryPrefix d M (index.val + 1))
    (same : shifted = section14HistoryPhaseShift (index.val + 1) offset history) :
    terminalRawChart schedule hpath presentations index last shifted =
      stateShift offset (terminalRawChart schedule hpath presentations index last history) := by
  subst same
  exact terminalRawChart_shift schedule hpath presentations index last offset history

/-- The zero history of translated lines is the translated zero history. -/
theorem backwardZeroHistory_shift (hpath : M.LinePathWellFormed) (offset : PhasePoint d)
    (live : Definition73LinePhaseConfiguration d M) :
    backwardZeroHistory hpath (fun line => live line + offset) =
      section14HistoryPhaseShift 0 offset (backwardZeroHistory hpath live) := by
  apply Prod.ext
  · funext bottom
    rfl
  · funext index
    exact Fin.elim0 index

/-- Appending a translated output to a translated history. -/
theorem historyAppend_shift (count : ℕ) (offset : PhasePoint d)
    (past : Definition73GrowingHistoryPrefix d M count)
    (first second : PhasePoint d) (time : ℝ) :
    definition73GrowingHistoryAppend count (section14HistoryPhaseShift count offset past,
        ((first + offset, second + offset), time)) =
      section14HistoryPhaseShift (count + 1) offset
        (definition73GrowingHistoryAppend count (past, ((first, second), time))) := by
  apply Prod.ext
  · rfl
  · funext index
    refine Fin.lastCases ?_ (fun earlier => ?_) index
    · simp only [section14HistoryPhaseShift, definition73GrowingHistoryAppend, Fin.snoc_last]
    · simp only [section14HistoryPhaseShift, definition73GrowingHistoryAppend, Fin.snoc_castSucc]

theorem update_shift {α : Type*} [DecidableEq α] (f : α → PhasePoint d) (a : α)
    (value offset : PhasePoint d) :
    Function.update (fun x => f x + offset) a (value + offset) =
      fun x => Function.update f a value x + offset := by
  funext x
  by_cases h : x = a
  · subst h
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

end Decoder

section PairDecoder

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (F G : data.incidence.Atom) (different : F ≠ G)
  (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (bond : data.incidence.Edge)
  (bondForm : data.incidence.edgeForm bond = .bond)
  (uniqueBond : ∀ edge : data.incidence.Edge,
    data.incidence.edgeForm edge = .bond → edge = bond)
  (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
  (schedule : data.incidence.Definition73AtomLinearization)

/-- The original top triple chart is a relabelling, hence translated. -/
theorem originalTopTripleChart_symm_shift (offset first second third : PhasePoint d) :
    (originalTopTripleChart data wellFormed F G different exhaustive presentations bond
        bondForm uniqueBond secondBond noEmpty d).symm
        (first + offset, (second + offset, third + offset)) =
      fun line => (originalTopTripleChart data wellFormed F G different exhaustive
        presentations bond bondForm uniqueBond secondBond noEmpty d).symm
          (first, (second, third)) line + offset := by
  apply (originalTopTripleChart data wellFormed F G different exhaustive presentations bond
    bondForm uniqueBond secondBond noEmpty d).injective
  rw [MeasurableEquiv.apply_symm_apply, originalTopTripleChart_apply]
  have read := originalTopTripleChart_symm_apply data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d (first, (second, third))
  dsimp only at read ⊢
  have first_read := congrArg Prod.fst read
  have second_read := congrArg (fun triple => triple.2.1) read
  have third_read := congrArg (fun triple => triple.2.2) read
  dsimp only at first_read second_read third_read
  rw [first_read, second_read, third_read]

/-- **The complete two-atom decoder commutes with the common translation**:
translating every phase of both proposed joints translates every edge of the
decoded original state, with both clocks kept. -/
theorem terminalPairDecoder_shift (offset : PhasePoint d)
    (first second : ContactJoint d) :
    OpposedCCJointPairSource.terminalPairDecoder data wellFormed F G different exhaustive
        presentations bond bondForm uniqueBond secondBond noEmpty schedule
        (jointShift offset first, jointShift offset second) =
      stateShift offset (OpposedCCJointPairSource.terminalPairDecoder data wellFormed F G
        different exhaustive presentations bond bondForm uniqueBond secondBond noEmpty schedule
        (first, second)) := by
  unfold OpposedCCJointPairSource.terminalPairDecoder
  dsimp only [jointShift]
  apply terminalRawChart_shift_of_eq
  show @Eq (Definition73GrowingHistoryPrefix d data.incidence (1 + 1)) _
    (section14HistoryPhaseShift (1 + 1) offset _)
  simp only [originalTopTripleChart_symm_shift, update_shift, backwardZeroHistory_shift,
    historyAppend_shift]

/-! ## The three explicit serial densities

The rewriting lemmas below are stated in the literal projection forms that
the densities take after their `let`s are unfolded, so that each rewrite is
applied uniformly, including inside the dependent integration domains and the
decidability instances. -/

theorem phase_snd_sub_shift (a b offset : PhasePoint d) :
    (b + offset).2 - (a + offset).2 = b.2 - a.2 := by
  simp only [Prod.snd_add, add_sub_add_right_eq_sub]

theorem outputNormal_shift_phase (omega0 : HardSphere.CollisionNormal d)
    (a b offset : PhasePoint d) :
    outputNormal omega0 (a + offset).2 (b + offset).2 = outputNormal omega0 a.2 b.2 := by
  simp only [Prod.snd_add]
  exact outputNormal_shift omega0 a.2 b.2 offset.2

theorem outputJoint_shift_phase (epsilon : ℝ) (anchor offset : PhasePoint d) (time : ℝ)
    (omega : HardSphere.CollisionNormal d) (y : PhasePoint d) (w : Velocity d) :
    outputJoint epsilon (anchor + offset) time omega ((y + offset).2 + w) (y + offset).2 =
      jointShift offset (outputJoint epsilon anchor time omega (y.2 + w) y.2) := by
  simp only [Prod.snd_add]
  exact outputJoint_shift_add epsilon anchor offset time omega y.2 w

theorem forwardJoint_shift_phase (epsilon : ℝ) (z7 offset : PhasePoint d) (timeG : ℝ)
    (eta : HardSphere.CollisionNormal d) (alpha : ℝ) (sigma : Velocity d) :
    forwardJoint epsilon (z7 + offset) timeG eta
        ((z7 + offset).2 + alpha • (eta : Velocity d) + sigma) =
      jointShift offset (forwardJoint epsilon z7 timeG eta
        (z7.2 + alpha • (eta : Velocity d) + sigma)) := by
  simp only [Prod.snd_add]
  exact forwardJoint_shift_add epsilon z7 offset timeG eta alpha sigma

theorem crossBottom_zeta_shift (z1 z7 offset : PhasePoint d) (timeF : ℝ) :
    (z7 + offset).1 - (z1 + offset).1 + timeF • ((z7 + offset).2 - (z1 + offset).2) =
      z7.1 - z1.1 + timeF • (z7.2 - z1.2) := by
  simp only [Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]

theorem velocity_sub_shift_left (y : Velocity d) (a offset : PhasePoint d) :
    y + offset.2 - (a + offset).2 = y - a.2 := by
  simp only [Prod.snd_add, add_sub_add_right_eq_sub]

theorem velocity_sub_shift_right (y : Velocity d) (b offset : PhasePoint d) :
    (b + offset).2 - (y + offset.2) = b.2 - y := by
  simp only [Prod.snd_add, add_sub_add_right_eq_sub]

theorem outputNormal_shift_left (omega0 : HardSphere.CollisionNormal d) (a offset : PhasePoint d)
    (y : Velocity d) :
    outputNormal omega0 (a + offset).2 (y + offset.2) = outputNormal omega0 a.2 y := by
  simp only [Prod.snd_add]
  exact outputNormal_shift omega0 a.2 y offset.2

theorem outputNormal_shift_right (omega0 : HardSphere.CollisionNormal d) (y : Velocity d)
    (b offset : PhasePoint d) :
    outputNormal omega0 (y + offset.2) (b + offset).2 = outputNormal omega0 y b.2 := by
  simp only [Prod.snd_add]
  exact outputNormal_shift omega0 y b.2 offset.2

theorem recoverFirstOutput_shift_phase {timeF timeG : ℝ} (different : timeF ≠ timeG)
    (anchor boundary offset : PhasePoint d) :
    recoverFirstOutput timeF timeG (anchor + offset) (boundary + offset).2 (boundary + offset).1 =
      recoverFirstOutput timeF timeG anchor boundary.2 boundary.1 + offset.2 := by
  simp only [Prod.fst_add, Prod.snd_add]
  exact recoverFirstOutput_shift different anchor offset boundary.2 boundary.1

/-- Integral over the orthogonal complement of a normal, of a velocity test
(the native perpendicular integrals of the explicit densities). -/
def perpIntegral (n : HardSphere.CollisionNormal d) (G : Velocity d → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ w : (Submodule.span ℝ {(n : Velocity d)})ᗮ, G (w : Velocity d)

/-- The native height-sphere integral of the Case 2 densities, of a test of
the actual collision normal `eta`. -/
def heightSphereIntegral (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (zeta : Velocity d) (H : HardSphere.CollisionNormal d → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ theta : Metric.sphere
      (0 : (Submodule.span ℝ {(outputNormal omega0 0 zeta : Velocity d)})ᗮ) 1,
    H (HardSphere.NativeSphereExactHeightLaw.heightChart (outputNormal omega0 0 zeta)
      (epsilon / ‖zeta‖) theta)
    ∂((volume : Measure (Submodule.span ℝ
      {(outputNormal omega0 0 zeta : Velocity d)})ᗮ).toSphere)

/-- The Case 1 integrand at two clocks, with the recovered first output `yF`
as a parameter (it is a clock-dependent function of the boundary). -/
def opposedBranch (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (anchor boundary : PhasePoint d) (timeF timeG : ℝ) (yF : Velocity d) : ℝ≥0∞ :=
  (ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹ *
    (ENNReal.ofReal (‖yF - anchor.2‖ ^ (-((d : ℝ) - 2))) *
      ENNReal.ofReal (‖boundary.2 - yF‖ ^ (-((d : ℝ) - 2))) *
        perpIntegral (outputNormal omega0 anchor.2 yF) (fun wF =>
          perpIntegral (outputNormal omega0 yF boundary.2) (fun wG =>
            Q (OpposedCCJointPairSource.terminalPairDecoder data wellFormed F G different
              exhaustive presentations bond bondForm uniqueBond secondBond noEmpty schedule
              (outputJoint epsilon anchor timeF (outputNormal omega0 anchor.2 yF) (yF + wF) yF,
                outputJoint epsilon
                  (outputJoint epsilon anchor timeF (outputNormal omega0 anchor.2 yF)
                    (yF + wF) yF).2.1.1 timeG
                  (outputNormal omega0 yF boundary.2) (boundary.2 + wG) boundary.2)))))

/-- The Case 1 density in branch form (definitional). -/
theorem opposed_orderedBoundaryDensity_eq (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (pair : PhasePoint d × PhasePoint d) :
    OpposedCCNativeBoundaryProfile.orderedBoundaryDensity data wellFormed F G different
        exhaustive presentations bond bondForm uniqueBond secondBond noEmpty schedule
        epsilon omega0 Q pair =
      ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ,
          opposedBranch data wellFormed F G different exhaustive presentations bond bondForm
            uniqueBond secondBond noEmpty schedule epsilon omega0 Q pair.1 pair.2 timeF timeG
            (recoverFirstOutput timeF timeG pair.1 pair.2.2 pair.2.1) := rfl

theorem opposedBranch_shift (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (anchor boundary offset : PhasePoint d) (timeF timeG : ℝ) (yF : Velocity d) :
    opposedBranch data wellFormed F G different exhaustive presentations bond bondForm
        uniqueBond secondBond noEmpty schedule epsilon omega0 Q (anchor + offset)
        (boundary + offset) timeF timeG (yF + offset.2) =
      opposedBranch data wellFormed F G different exhaustive presentations bond bondForm
        uniqueBond secondBond noEmpty schedule epsilon omega0
        (fun state => Q (stateShift offset state)) anchor boundary timeF timeG yF := by
  unfold opposedBranch
  rw [velocity_sub_shift_left, velocity_sub_shift_right, outputNormal_shift_left,
    outputNormal_shift_right]
  congr 1
  congr 1
  congr 1
  funext wF
  rw [outputJoint_shift_add, jointShift_snd_fst_fst]
  congr 1
  funext wG
  rw [outputJoint_shift_phase, terminalPairDecoder_shift]

/-- **Case 1 density under translation.** -/
theorem opposed_orderedBoundaryDensity_shift (epsilon : ℝ)
    (omega0 : HardSphere.CollisionNormal d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (anchor boundary offset : PhasePoint d) :
    OpposedCCNativeBoundaryProfile.orderedBoundaryDensity data wellFormed F G different
        exhaustive presentations bond bondForm uniqueBond secondBond noEmpty schedule
        epsilon omega0 Q (anchor + offset, boundary + offset) =
      OpposedCCNativeBoundaryProfile.orderedBoundaryDensity data wellFormed F G different
        exhaustive presentations bond bondForm uniqueBond secondBond noEmpty schedule
        epsilon omega0 (fun state => Q (stateShift offset state)) (anchor, boundary) := by
  rw [opposed_orderedBoundaryDensity_eq, opposed_orderedBoundaryDensity_eq]
  dsimp only
  congr 1
  congr 1
  funext timeF
  apply lintegral_congr_ae
  filter_upwards [(volume : Measure ℝ).ae_ne timeF] with timeG different
  rw [recoverFirstOutput_shift_phase (Ne.symm different), opposedBranch_shift]

/-- The Case 2 integrand at two clocks and one height parameter, with the
clock-dependent relative displacement `zeta` as a parameter. -/
def crossBottomBranch (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (z1 z7 : PhasePoint d) (timeF timeG alpha : ℝ) (zeta : Velocity d) : ℝ≥0∞ :=
  if epsilon < ‖zeta‖ then
    (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹ *
      (ENNReal.ofReal (max alpha 0) *
        (ENNReal.ofReal (‖zeta‖⁻¹) *
          ENNReal.ofReal ((1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
            heightSphereIntegral epsilon omega0 zeta (fun eta =>
              ENNReal.ofReal (‖(forwardJoint epsilon z7 timeG eta
                  (z7.2 + alpha • (eta : Velocity d) +
                    (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta))).2.2.1.2 -
                  z1.2‖ ^ (-((d : ℝ) - 2))) *
                perpIntegral (outputNormal omega0 z1.2 (forwardJoint epsilon z7 timeG eta
                    (z7.2 + alpha • (eta : Velocity d) +
                      (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta))).2.2.1.2)
                  (fun w => Q (OpposedCCJointPairSource.terminalPairDecoder data wellFormed F G
                    different exhaustive presentations bond bondForm uniqueBond secondBond noEmpty
                    schedule
                    (outputJoint epsilon z1 timeF
                      (outputNormal omega0 z1.2 (forwardJoint epsilon z7 timeG eta
                        (z7.2 + alpha • (eta : Velocity d) +
                          (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta))).2.2.1.2)
                      ((forwardJoint epsilon z7 timeG eta
                        (z7.2 + alpha • (eta : Velocity d) +
                          (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta))).2.2.1.2 + w)
                      (forwardJoint epsilon z7 timeG eta
                        (z7.2 + alpha • (eta : Velocity d) +
                          (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta))).2.2.1.2,
                    forwardJoint epsilon z7 timeG eta
                      (z7.2 + alpha • (eta : Velocity d) +
                        (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta))))))))
  else 0

/-- The Case 2 density in branch form (definitional). -/
theorem crossBottom_orderedBoundaryDensity_eq (epsilon : ℝ)
    (omega0 : HardSphere.CollisionNormal d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (pair : PhasePoint d × PhasePoint d) :
    OriginalCrossBottomNativeBoundaryProfile.orderedBoundaryDensity data wellFormed F G
        different exhaustive presentations bond bondForm uniqueBond secondBond noEmpty schedule
        epsilon omega0 Q pair =
      ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ, ∫⁻ alpha : ℝ,
          crossBottomBranch data wellFormed F G different exhaustive presentations bond bondForm
            uniqueBond secondBond noEmpty schedule epsilon omega0 Q pair.1 pair.2 timeF timeG
            alpha (pair.2.1 - pair.1.1 + timeF • (pair.2.2 - pair.1.2)) := rfl

theorem crossBottomBranch_shift (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (z1 z7 offset : PhasePoint d) (timeF timeG alpha : ℝ) (zeta : Velocity d) :
    crossBottomBranch data wellFormed F G different exhaustive presentations bond bondForm
        uniqueBond secondBond noEmpty schedule epsilon omega0 Q (z1 + offset) (z7 + offset)
        timeF timeG alpha zeta =
      crossBottomBranch data wellFormed F G different exhaustive presentations bond bondForm
        uniqueBond secondBond noEmpty schedule epsilon omega0
        (fun state => Q (stateShift offset state)) z1 z7 timeF timeG alpha zeta := by
  unfold crossBottomBranch
  congr 1
  congr 1
  congr 1
  congr 1
  congr 1
  funext eta
  rw [forwardJoint_shift_phase, jointShift_snd_snd_fst, phase_snd_sub_shift,
    outputNormal_shift_phase]
  congr 1
  congr 1
  funext w
  rw [outputJoint_shift_phase, terminalPairDecoder_shift]

/-- **Case 2 density under translation** (no clock-gap division occurs in a
phase, so the identity holds at every clock). -/
theorem crossBottom_orderedBoundaryDensity_shift (epsilon : ℝ)
    (omega0 : HardSphere.CollisionNormal d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (z1 z7 offset : PhasePoint d) :
    OriginalCrossBottomNativeBoundaryProfile.orderedBoundaryDensity data wellFormed F G
        different exhaustive presentations bond bondForm uniqueBond secondBond noEmpty schedule
        epsilon omega0 Q (z1 + offset, z7 + offset) =
      OriginalCrossBottomNativeBoundaryProfile.orderedBoundaryDensity data wellFormed F G
        different exhaustive presentations bond bondForm uniqueBond secondBond noEmpty schedule
        epsilon omega0 (fun state => Q (stateShift offset state)) (z1, z7) := by
  rw [crossBottom_orderedBoundaryDensity_eq, crossBottom_orderedBoundaryDensity_eq]
  dsimp only
  congr 1
  congr 1
  funext timeF
  congr 1
  funext timeG
  congr 1
  funext alpha
  rw [crossBottom_zeta_shift, crossBottomBranch_shift]

/-- Velocity reversal of a translated phase is a translated reversed phase. -/
theorem reversedPhase_shift (z offset : PhasePoint d) :
    (((z + offset).1, -(z + offset).2) : PhasePoint d) =
      ((z.1, -z.2) : PhasePoint d) + (offset.1, -offset.2) := by
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add]
  · simp only [Prod.snd_add, neg_add]

theorem reverseSwapJoint_shift_reversed (offset : PhasePoint d) (joint : ContactJoint d) :
    reverseSwapJoint (jointShift (offset.1, -offset.2) joint) =
      jointShift offset (reverseSwapJoint joint) := by
  rw [reverseSwapJoint_shift]
  simp only [neg_neg]

theorem crossTop_zeta_shift (t beta offset : PhasePoint d) (timeF : ℝ) :
    (t + offset).1 - (beta + offset).1 + timeF • (-(t + offset).2 - -(beta + offset).2) =
      t.1 - beta.1 + timeF • (-t.2 - -beta.2) := by
  simp only [Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub, neg_add,
    sub_neg_eq_add]

end PairDecoder

section ReflectedDensity

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (F G : data.incidence.Atom) (different : F ≠ G)
  (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
  (swapped : data.incidence.Definition73AtomBranchPresentationFamily)
  (bond : data.incidence.Edge)
  (bondForm : data.incidence.edgeForm bond = .bond)
  (uniqueBond : ∀ edge : data.incidence.Edge,
    data.incidence.edgeForm edge = .bond → edge = bond)
  (swappedSecondBond : (swapped G).topEdgeAtSlot 0 = bond)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
  (schedule : data.incidence.Definition73AtomLinearization)

/-- The reflected Case 2 integrand, in the reversed coordinates `z1`, `z7`. -/
def crossTopBranch (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (z1 z7 : PhasePoint d) (timeF timeG alpha : ℝ) (zeta : Velocity d) : ℝ≥0∞ :=
  if epsilon < ‖zeta‖ then
    (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹ *
      (ENNReal.ofReal (max alpha 0) *
        (ENNReal.ofReal (‖zeta‖⁻¹) *
          ENNReal.ofReal ((1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
            heightSphereIntegral epsilon omega0 zeta (fun eta =>
              ENNReal.ofReal (‖(forwardJoint epsilon z7 timeG eta
                  (z7.2 + alpha • (eta : Velocity d) +
                    (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta))).2.2.1.2 -
                  z1.2‖ ^ (-((d : ℝ) - 2))) *
                perpIntegral (outputNormal omega0 z1.2 (forwardJoint epsilon z7 timeG eta
                    (z7.2 + alpha • (eta : Velocity d) +
                      (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta))).2.2.1.2)
                  (fun w => Q (OpposedCCJointPairSource.terminalPairDecoder data wellFormed F G
                    different exhaustive swapped bond bondForm uniqueBond swappedSecondBond noEmpty
                    schedule
                    (reverseSwapJoint (forwardJoint epsilon z7 timeG eta
                      (z7.2 + alpha • (eta : Velocity d) +
                        (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta))),
                    orientJoint 0 (reverseSwapJoint (outputJoint epsilon z1 timeF
                      (outputNormal omega0 z1.2 (forwardJoint epsilon z7 timeG eta
                        (z7.2 + alpha • (eta : Velocity d) +
                          (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta))).2.2.1.2)
                      ((forwardJoint epsilon z7 timeG eta
                        (z7.2 + alpha • (eta : Velocity d) +
                          (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta))).2.2.1.2 + w)
                      (forwardJoint epsilon z7 timeG eta
                        (z7.2 + alpha • (eta : Velocity d) +
                          (timeF - timeG)⁻¹ •
                            (epsilon • (eta : Velocity d) - zeta))).2.2.1.2))))))))
  else 0

/-- The reflected Case 2 density in branch form (definitional). -/
theorem crossTop_orderedBoundaryDensity_eq (epsilon : ℝ)
    (omega0 : HardSphere.CollisionNormal d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (pair : PhasePoint d × PhasePoint d) :
    OriginalCrossTopActualDensityGain.orderedBoundaryDensity data wellFormed F G different
        exhaustive swapped bond bondForm uniqueBond swappedSecondBond noEmpty schedule
        epsilon omega0 Q pair =
      ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ, ∫⁻ alpha : ℝ,
          crossTopBranch data wellFormed F G different exhaustive swapped bond bondForm
            uniqueBond swappedSecondBond noEmpty schedule epsilon omega0 Q
            (pair.2.1, -pair.2.2) (pair.1.1, -pair.1.2) timeF timeG alpha
            (pair.1.1 - pair.2.1 + timeF • (-pair.1.2 - -pair.2.2)) := rfl

theorem crossTopBranch_shift (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (z1 z7 offset : PhasePoint d) (timeF timeG alpha : ℝ) (zeta : Velocity d) :
    crossTopBranch data wellFormed F G different exhaustive swapped bond bondForm
        uniqueBond swappedSecondBond noEmpty schedule epsilon omega0 Q
        (z1 + (offset.1, -offset.2)) (z7 + (offset.1, -offset.2)) timeF timeG alpha zeta =
      crossTopBranch data wellFormed F G different exhaustive swapped bond bondForm
        uniqueBond swappedSecondBond noEmpty schedule epsilon omega0
        (fun state => Q (stateShift offset state)) z1 z7 timeF timeG alpha zeta := by
  unfold crossTopBranch
  congr 1
  congr 1
  congr 1
  congr 1
  congr 1
  funext eta
  rw [forwardJoint_shift_phase, jointShift_snd_snd_fst, phase_snd_sub_shift,
    outputNormal_shift_phase]
  congr 1
  congr 1
  funext w
  rw [outputJoint_shift_phase, reverseSwapJoint_shift_reversed, reverseSwapJoint_shift_reversed,
    orientJoint_shift, terminalPairDecoder_shift]

/-- **Reflected Case 2 density under translation.** -/
theorem crossTop_orderedBoundaryDensity_shift (epsilon : ℝ)
    (omega0 : HardSphere.CollisionNormal d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (t beta offset : PhasePoint d) :
    OriginalCrossTopActualDensityGain.orderedBoundaryDensity data wellFormed F G different
        exhaustive swapped bond bondForm uniqueBond swappedSecondBond noEmpty schedule
        epsilon omega0 Q (t + offset, beta + offset) =
      OriginalCrossTopActualDensityGain.orderedBoundaryDensity data wellFormed F G different
        exhaustive swapped bond bondForm uniqueBond swappedSecondBond noEmpty schedule
        epsilon omega0 (fun state => Q (stateShift offset state)) (t, beta) := by
  rw [crossTop_orderedBoundaryDensity_eq, crossTop_orderedBoundaryDensity_eq]
  dsimp only
  rw [reversedPhase_shift beta offset, reversedPhase_shift t offset]
  congr 1
  congr 1
  funext timeF
  congr 1
  funext timeG
  congr 1
  funext alpha
  rw [crossTop_zeta_shift, crossTopBranch_shift]

end ReflectedDensity


end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
