module

public import Boltzmann.Molecule.ActualJointNativeProfileConsumer
public import Boltzmann.Molecule.FiniteOriginalRadialRemainder
public import Boltzmann.Molecule.ActualNativePolarPrefix
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The actual finite polar-prefix integral and its original-source base

Angular parameters belong only to the attached actual `take m` prefix.
Their base measure uses PLAIN positive-radius volume: the existing C2068
step weight already includes the radius Jacobian. The two retained finite
Pi sources are written with `lmarginal` on their actual complementary
coordinates, filled by zero only before the genuine reconstruction.

The zero-prefix identity uses the empty angular product and the original
full spectator/clock products. The final theorem consumes the SAME existing
C2054 source law with one actual witness selection, including empty active.
No successor extraction, contact limit or native singular law is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFinitePrefixIntegral

open Classical MeasureTheory Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualCutTreeRegularContact ActualTerminalClassStarSource
open ActualTerminalPartnerSourceChart ActualTerminalAtomPartition
open ActualTerminalLocalLaws ActualTreeConsumedMasks ActualNonownerNativeCopyFactor
open ActualOrderedNativeElimination ActualOrderedComplementZero ActualNativePolarPrefix
open ActualJointNativeProfileConsumer FiniteOriginalRadialRemainder MaskedVectorRemainder
open scoped ENNReal BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

/-- One original velocity/signed-time/positive-radius/normal tuple. -/
abbrev Angular (d : ℕ) :=
  Velocity d × (ℝ × (Ioi (0 : ℝ) × HardSphere.CollisionNormal d))

/-- No radius density is present: C2068 keeps `r^(d-1)` in its weight. -/
def angularBaseMeasure (d : ℕ) : Measure (Angular d) :=
  (volume : Measure (Velocity d)).prod ((volume : Measure ℝ).prod
    (((volume : Measure ℝ).comap (Subtype.val : Ioi (0 : ℝ) → ℝ)).prod
      (HardSphere.collisionSphereMeasure d)))

private instance positiveRadiusSigmaFinite :
    SigmaFinite ((volume : Measure ℝ).comap (Subtype.val : Ioi (0 : ℝ) → ℝ)) := by
  simpa only [Measure.volumeIoiPow, pow_zero, ENNReal.ofReal_one,
    withDensity_const, one_smul] using
      (inferInstance : SigmaFinite (Measure.volumeIoiPow 0))

instance angularBaseMeasure_sigmaFinite (d : ℕ) : SigmaFinite (angularBaseMeasure d) := by
  letI : SigmaFinite (volume : Measure (Velocity d)) := inferInstance
  letI : SigmaFinite (volume : Measure ℝ) := inferInstance
  letI : SigmaFinite (HardSphere.collisionSphereMeasure d) := inferInstance
  unfold angularBaseMeasure
  infer_instance

/-- Only the actual finite prefix, not the whole selected carrier. -/
abbrev PrefixIndex {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree)) (m : ℕ) :=
  {i : ↥active // i ∈ (selectedExecutionOrder tree active).take m}

/-- The exact attached-prefix version of the existing native polar fold.
There is no outside angular completion and no outside angular integral. -/
def prefixReconstruction
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (d : ℕ) (epsilon : ℝ) (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (residual : ↥active → PhasePoint d) (m : ℕ)
    (theta : PrefixIndex tree active m → Angular d)
    (spectators : {r : RootCoordinate tree // r ∉ Set.range outgoing} → PhasePoint d) :
    ({r : RootCoordinate tree // r ∉ Set.range outgoing} → PhasePoint d) × ℝ≥0∞ :=
  ((selectedExecutionOrder tree active).take m).attach.foldl
    (fun current i =>
      let step := nativePolarStep tree active incoming outgoing different ownIncoming ownOutgoing
        atom copy d epsilon radial residual
        (fun _ => (theta i).1) (fun _ => (theta i).2.1)
        (fun _ => (theta i).2.2.1) (fun _ => (theta i).2.2.2) current.1 i.val
      (step.1, current.2 * step.2))
    (spectators, 1)

/-- Each selected original signed clock is inserted once at its own atom.
All complementary original clocks remain in the incoming complete tuple. -/
def prefixClocks
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (d : ℕ) (m : ℕ) (theta : PrefixIndex tree active m → Angular d)
    (times : data.incidence.Atom → ℝ) : data.incidence.Atom → ℝ :=
  ((selectedExecutionOrder tree active).take m).attach.foldl
    (fun current i => Function.update current
      (terminalAtomSigmaEquiv tree ⟨i.val.val, atom i.val⟩) (theta i).2.1) times

/-- Genuine retained finite-Pi source after exactly the actual first m
polar steps. The extraction union for vector rows stays fixed throughout;
only the finite radial/flux remainder grows with the prefix. -/
def finitePrefixIntegral
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (common : data.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence) (epsilon : ℝ)
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (m : ℕ) : ℝ≥0∞ :=
  let S := {r : RootCoordinate tree // r ∉ Set.range outgoing}
  let order := (selectedExecutionOrder tree active).take m
  let selected := fun i : ↥active => (⟨incoming i,
    incoming_not_selected tree active incoming outgoing different ownIncoming ownOutgoing i⟩ : S)
  let originalAtom := fun i : ↥active => terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩
  let removedSpectators := order.toFinset.image selected
  let extracted := order.toFinset.image originalAtom
  let extractionMask := treeConsumedMask tree common ∪ Finset.univ.image
    (fun i : ↥active => (originalAtom i, true))
  let chart := simultaneousResidualChart tree active incoming outgoing different
    ownIncoming ownOutgoing d
  ∫⁻ residual : ↥active → PhasePoint d,
    (∫⁻ theta : PrefixIndex tree active m → Angular d,
      lmarginal (fun _ : S => (volume : Measure (PhasePoint d)))
        (Finset.univ \ removedSpectators)
        (fun spectators =>
          lmarginal (fun _ : data.incidence.Atom => (volume : Measure ℝ))
            (Finset.univ \ extracted)
            (fun times =>
              let rebuilt := prefixReconstruction tree active incoming outgoing different
                ownIncoming ownOutgoing atom copy d epsilon radial residual m theta spectators
              let clocks := prefixClocks tree active atom d m theta times
              rebuilt.2 * ((∏ i : ↥active, vectors (originalAtom i) true (residual i)) *
                remainingAfterFiniteRadialFlux common epsilon extractionMask vectors radial
                  extracted Q
                  (allEdgeReader tree d fixed
                    (rootBlockReader tree d (chart.symm (residual, rebuilt.1))), clocks)))
            (fun _ => 0))
        (fun _ => 0)
      ∂Measure.pi (fun _ : PrefixIndex tree active m => angularBaseMeasure d))
    ∂Measure.pi (fun _ : ↥active => (volume : Measure (PhasePoint d)))

/-- Zero actual steps leave the full spectator tuple and weight one. -/
theorem prefixReconstruction_zero
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (d : ℕ) (epsilon : ℝ) (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (residual : ↥active → PhasePoint d)
    (theta : PrefixIndex tree active 0 → Angular d)
    (spectators : {r : RootCoordinate tree // r ∉ Set.range outgoing} → PhasePoint d) :
    prefixReconstruction tree active incoming outgoing different ownIncoming ownOutgoing
      atom copy d epsilon radial residual 0 theta spectators = (spectators, 1) := by
  simp only [prefixReconstruction, List.take_zero, List.attach_nil]
  rfl

/-- Zero actual steps retain every original signed clock. -/
theorem prefixClocks_zero
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (d : ℕ) (theta : PrefixIndex tree active 0 → Angular d)
    (times : data.incidence.Atom → ℝ) :
    prefixClocks tree active atom d 0 theta times = times := by
  simp only [prefixClocks, List.take_zero, List.attach_nil]
  rfl

/-- The empty angular product and full retained marginals give exactly
the existing all-residual/full-spectator/full-clock masked source, with no
selected terminal required and no outside angular mass factor. -/
theorem finitePrefixIntegral_zero
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (common : data.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence) (epsilon : ℝ)
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) :
    finitePrefixIntegral tree active incoming outgoing different ownIncoming ownOutgoing
      atom copy common d fixed epsilon vectors radial Q 0 =
    ∫⁻ residual : ↥active → PhasePoint d,
      (∫⁻ spectators,
        (∫⁻ times : data.incidence.Atom → ℝ,
          (∏ i : ↥active, vectors (terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩) true (residual i)) *
            maskedRemainderDensity common epsilon
              (treeConsumedMask tree common ∪ Finset.univ.image
                (fun i : ↥active => (terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩, true)))
              vectors radial Q
              (allEdgeReader tree d fixed (rootBlockReader tree d
                ((simultaneousResidualChart tree active incoming outgoing different
                  ownIncoming ownOutgoing d).symm (residual, spectators))), times)
          ∂Measure.pi (fun _ : data.incidence.Atom => (volume : Measure ℝ)))
        ∂Measure.pi (fun _ : {r : RootCoordinate tree // r ∉ Set.range outgoing} =>
          (volume : Measure (PhasePoint d))))
      ∂Measure.pi (fun _ : ↥active => (volume : Measure (PhasePoint d))) := by
  letI : IsEmpty (PrefixIndex tree active 0) := ⟨fun i => by
    simpa only [PrefixIndex, List.take_zero, List.not_mem_nil] using i.property⟩
  unfold finitePrefixIntegral
  simp only [List.take_zero, List.toFinset_nil, Finset.image_empty, Finset.sdiff_empty,
    prefixReconstruction_zero, prefixClocks_zero, one_mul,
    remainingAfterFiniteRadialFlux_empty, lmarginal_univ]
  apply lintegral_congr
  intro residual
  rw [lintegral_const, Measure.pi_empty_univ, mul_one]

/-- The actual C2054 producer closes the zero-prefix source equality for
the SAME witnesses selected before all analytical inputs. This includes an
empty active carrier and retains native readback for the later successor. -/
theorem exists_actual_source_eq_zero_prefix
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))
    (original : data.incidence.Definition73AtomBranchPresentationFamily)
    (shape : ∀ i : {t : TerminalComponent tree // t ∈ parts},
      (terminalData tree i.val).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : (i : {t : TerminalComponent tree // t ∈ parts}) → NonOwnerBondAt tree i.val) :
    ∃ (atom : (i : {t : TerminalComponent tree // t ∈ parts}) →
        (terminalData tree i.val).incidence.Atom)
      (common : data.incidence.Definition73AtomBranchPresentationFamily)
      (active : Finset (TerminalComponent tree)) (inside : active ⊆ parts)
      (incoming outgoing : ↥active → RootCoordinate tree)
      (different : ∀ i : ↥active, incoming i ≠ outgoing i)
      (ownIncoming : ∀ i : ↥active, rootCoordinateOwner tree (incoming i) = i.val)
      (ownOutgoing : ∀ i : ↥active, rootCoordinateOwner tree (outgoing i) = i.val),
      (∀ i : {t : TerminalComponent tree // t ∈ parts},
        (terminalData tree i.val).incidence.atomKind (atom i) = .O) ∧
      (∀ i : {t : TerminalComponent tree // t ∈ parts}, i.val ∈ active ↔
        (terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩, true) ∉ treeConsumedMask tree common) ∧
      (∀ a : data.incidence.Atom,
        ((terminalAtomSigmaEquiv tree).symm a).1 ∉ parts → common a = original a) ∧
      (∀ (i : ↥active) (d : ℕ)
        (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (times : data.incidence.Atom → ℝ) (roots : RootBlocks tree d),
        let keep : {t : TerminalComponent tree // t ∈ parts} := ⟨i.val, inside i.property⟩
        let native := terminalState tree d fixed
          (starReader tree d (rootBlockReader tree d roots), times) i.val
        (terminalPresentations tree common i.val (atom keep)).incomingPhasePair native.1 =
          (roots.2 (copy keep).1.val, Sum.elim roots.1 roots.2 (incoming i))) ∧
      ∀ (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (epsilon : ℝ) (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
        (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
        (_hv : ∀ a b, Measurable (vectors a b)) (_hr : ∀ a, Measurable (radial a))
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
        (_hQ : Measurable Q),
        (∫⁻ roots,
          (∫⁻ times : data.incidence.Atom → ℝ,
            maskedRemainderDensity common epsilon (treeConsumedMask tree common) vectors radial Q
              (allEdgeReader tree d fixed (rootBlockReader tree d roots), times)
            ∂Measure.pi (fun _ : data.incidence.Atom => (volume : Measure ℝ)))
          ∂rootBlockMeasure tree d) =
        finitePrefixIntegral tree active incoming outgoing different ownIncoming ownOutgoing
          (fun i => atom ⟨i.val, inside i.property⟩)
          (fun i => copy ⟨i.val, inside i.property⟩) common d fixed epsilon vectors radial Q 0 := by
  obtain ⟨atom, common, active, inside, incoming, outgoing, different, ownIncoming,
    ownOutgoing, kind, activeIff, outside, nativeIncoming, profileLaw, _polarLaw⟩ :=
    exists_actual_joint_native_profile_pairing tree parts original shape copy
  refine ⟨atom, common, active, inside, incoming, outgoing, different, ownIncoming,
    ownOutgoing, kind, activeIff, outside, nativeIncoming, ?_⟩
  intro d fixed epsilon vectors radial hv hr Q hQ
  exact (profileLaw d fixed epsilon vectors radial hv hr Q hQ).trans
    (finitePrefixIntegral_zero tree active incoming outgoing different ownIncoming ownOutgoing
      (fun i => atom ⟨i.val, inside i.property⟩)
      (fun i => copy ⟨i.val, inside i.property⟩) common d fixed epsilon vectors radial Q).symm

end

end Boltzmann.Molecule.ActualFinitePrefixIntegral
