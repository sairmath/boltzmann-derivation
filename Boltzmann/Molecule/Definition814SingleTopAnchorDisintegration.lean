module

public import Boltzmann.Molecule.Definition814FixedTopPinnedEndpoint

/-!
# One actual top anchor as the outer native-volume coordinate

Locked source: Definition 7.3(4), Definition 8.12 and Proposition 8.14,
equations (7.3) and (8.5)--(8.6). The proved full-top-pair disintegration
is reindexed by the selected actual top slot. The selected phase is the
outer native-volume variable and the OTHER phase is the inner native-volume
variable. The ordered top pair is assembled by identity or swap, with
actual native measure preservation proved in both cases.

The inner kernel retains the real reverse C contact law and the genuine
original-bond pinned fiber. The SAME joint test retains original incoming
phases, signed time, both outgoing phases and every original bond. The
selected coordinate, including its geometric singleton-lowest consumer,
is exactly the original pinned root; no new anchor volume is inserted.

This isolates one actual fixed-top parameter, not all fixed ends. It does
not assert compatibility with mixed original fixed-bottom inputs, the
unrestricted Delta product, or global Proposition 8.14. Only the copy fiber
is Markov: the actual reverse contact zero fibers are not normalized away.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.SingleTopAnchorDisintegration

open Classical MeasureTheory ProbabilityTheory
open EndpointRegularPinnedChain FixedTopPinnedEndpoint OriginalBondPinnedDisintegration
open EndpointVectorCopyChain
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Assemble the literal ordered top pair from its selected-slot anchor
and the other top phase. Slot zero is identity; slot one is the pair swap. -/
def assembleTop {d : ℕ} (slot : Fin 2) (anchor partner : PhasePoint d) :
    PhasePoint d × PhasePoint d :=
  if slot = 0 then (anchor, partner) else (partner, anchor)

theorem measurable_assembleTop {d : ℕ} (slot : Fin 2) :
    Measurable (fun pair : PhasePoint d × PhasePoint d => assembleTop slot pair.1 pair.2) := by
  unfold assembleTop
  split_ifs <;> fun_prop

/-- The selected original output slot reads exactly the outer anchor,
irrespective of which of the two serial branches it names. -/
theorem selectedSlot_assembleTop {d : ℕ} (slot : Fin 2) (anchor partner : PhasePoint d) :
    definition73PhasePairAtSlot (assembleTop slot anchor partner) slot = anchor := by
  unfold assembleTop definition73PhasePairAtSlot
  split_ifs <;> rfl

/-- The reindexing is an involution of the actual ordered phase-pair
carrier, not a quotient or an identification of the two output phases. -/
theorem assembleTop_involutive {d : ℕ} (slot : Fin 2) :
    Function.Involutive
      (fun pair : PhasePoint d × PhasePoint d => assembleTop slot pair.1 pair.2) := by
  intro pair
  unfold assembleTop
  split_ifs <;> rfl

/-- True preservation of native ordered pair-phase volume. There is no
Jacobian factor, radial normalization, or independent extra anchor volume. -/
theorem measurePreserving_assembleTop {d : ℕ} (slot : Fin 2) :
    MeasurePreserving
      (fun pair : PhasePoint d × PhasePoint d => assembleTop slot pair.1 pair.2)
      (volume : Measure (PhasePoint d × PhasePoint d)) volume := by
  by_cases first : slot = 0
  · simp only [assembleTop, ite_eq_left first, Prod.mk.eta]
    change MeasurePreserving id
      (volume : Measure (PhasePoint d × PhasePoint d)) volume
    exact MeasurePreserving.id _
  · simp only [assembleTop, ite_eq_right first]
    change MeasurePreserving Prod.swap
      ((volume : Measure (PhasePoint d)).prod volume)
      ((volume : Measure (PhasePoint d)).prod volume)
    exact Measure.measurePreserving_swap

/-- Full pair volume equals the literal selected-anchor OUTER and partner
INNER native volumes for every measurable nonnegative joint test. -/
theorem lintegral_topPair_eq_anchor_partner {d : ℕ} (slot : Fin 2)
    {F : PhasePoint d × PhasePoint d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ top, F top ∂(volume : Measure (PhasePoint d × PhasePoint d))) =
      ∫⁻ anchor : PhasePoint d, ∫⁻ partner : PhasePoint d,
        F (assembleTop slot anchor partner) := by
  have htest : Measurable (fun pair : PhasePoint d × PhasePoint d =>
      F (assembleTop slot pair.1 pair.2)) := hF.comp (measurable_assembleTop slot)
  calc
    _ = ∫⁻ pair : PhasePoint d × PhasePoint d, F (assembleTop slot pair.1 pair.2) :=
      ((measurePreserving_assembleTop slot).lintegral_comp hF).symm
    _ = _ := lintegral_prod _ htest.aemeasurable

variable {M : RawIncidence}
variable (segment : M.OvSegment) (d n : ℕ)
  (lengthEq : (bondEdgesHighToLow segment).length = n + 1)
  (pivot : OriginalBond segment) (slot : Fin 2)

local notation "Pair" => PhasePoint d × PhasePoint d
local notation "Output" => ℝ × Pair
local notation "Bonds" => OriginalBond segment → PhasePoint d

/-- After the exact native-volume reindexing, the genuine residual kernel
is literally pinned to the SAME outer anchor. The other top phase and the
recovered bottom pair do not replace this root. -/
theorem reverseCopyKernel_assembleTop (anchor partner : PhasePoint d) (output : Output) :
    reverseEndpointPinnedCopyKernel segment d n lengthEq pivot slot
      (assembleTop slot anchor partner, output) =
        pinnedOriginalBondCopyFiber segment d n lengthEq pivot anchor := by
  change pinnedOriginalBondCopyFiber segment d n lengthEq pivot
    (definition73PhasePairAtSlot (assembleTop slot anchor partner) slot) = _
  rw [selectedSlot_assembleTop]

/-- At one supplied top anchor, integrate the other original top phase
against native phase volume, then use the already constructed genuine
reverse contact/pinned-chain kernel for the assembled ordered top pair. -/
def singleTopAnchorKernel (epsilon : ℝ) :
    Kernel (PhasePoint d) (PhasePoint d × (Output × Bonds)) :=
  (Kernel.const (PhasePoint d) (volume : Measure (PhasePoint d))).compProd
    ((reverseEndpointPinnedChainKernel segment d n lengthEq pivot slot epsilon).comap
      (fun pair : Pair => assembleTop slot pair.1 pair.2) (measurable_assembleTop slot))

theorem isSFiniteKernel_singleTopAnchorKernel (epsilon : ℝ) :
    IsSFiniteKernel (singleTopAnchorKernel segment d n lengthEq pivot slot epsilon) := by
  letI := isSFiniteKernel_reverseEndpointPinnedChainKernel segment d n lengthEq pivot slot epsilon
  unfold singleTopAnchorKernel
  infer_instance

/-- The single-anchor kernel is the exact partner-volume/reverse-contact
iterated measure, with s-finiteness proved for both composition factors. -/
theorem lintegral_singleTopAnchorKernel (epsilon : ℝ) (anchor : PhasePoint d)
    (Q : PhasePoint d × (Output × Bonds) → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ joint, Q joint
      ∂singleTopAnchorKernel segment d n lengthEq pivot slot epsilon anchor) =
      ∫⁻ partner : PhasePoint d, ∫⁻ pair, Q (partner, pair)
        ∂reverseEndpointPinnedChainKernel segment d n lengthEq pivot slot epsilon
          (assembleTop slot anchor partner) := by
  letI := isSFiniteKernel_reverseEndpointPinnedChainKernel segment d n lengthEq pivot slot epsilon
  rw [singleTopAnchorKernel, Kernel.lintegral_compProd _ _ _ hQ]
  rfl

/-- Exact SAME-Q identity with the selected top anchor outermost, followed
by the other original top phase and the genuine reverse conditional kernel.
All original incoming, time, both outgoing and bond coordinates remain. -/
theorem lintegral_regularEndpointPinnedChain_eq_anchor_partner (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Pair × (Output × Bonds) → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ bottom : Pair, ∫⁻ pair, Q (bottom, pair)
      ∂regularEndpointPinnedChainKernel segment d n lengthEq pivot slot .C (epsilon, bottom)) =
      ∫⁻ anchor : PhasePoint d, ∫⁻ partner : PhasePoint d, ∫⁻ pair,
        Q (pair.1.2, ((pair.1.1, assembleTop slot anchor partner), pair.2))
          ∂reverseEndpointPinnedChainKernel segment d n lengthEq pivot slot epsilon
            (assembleTop slot anchor partner) := by
  letI := isSFiniteKernel_reverseEndpointPinnedChainKernel segment d n lengthEq pivot slot epsilon
  have hcoordinates : Measurable (fun pair : Pair × (Output × Bonds) =>
      (pair.2.1.2, ((pair.2.1.1, pair.1), pair.2.2))) := by fun_prop
  have htest : Measurable (fun top : Pair =>
      ∫⁻ pair, Q (pair.1.2, ((pair.1.1, top), pair.2))
        ∂reverseEndpointPinnedChainKernel segment d n lengthEq pivot slot epsilon top) :=
    (hQ.comp hcoordinates).lintegral_kernel_prod_right'
  rw [lintegral_regularEndpointPinnedChain_eq_reverse segment d n lengthEq pivot slot hd he Q hQ]
  exact lintegral_topPair_eq_anchor_partner slot htest

/-- The same disintegration as native anchor volume followed by the
constructed single-anchor kernel. The partner phase is retained as a
coordinate, so neither top branch nor the SAME joint test is discarded. -/
theorem lintegral_regularEndpointPinnedChain_eq_singleTopAnchorKernel (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Pair × (Output × Bonds) → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ bottom : Pair, ∫⁻ pair, Q (bottom, pair)
      ∂regularEndpointPinnedChainKernel segment d n lengthEq pivot slot .C (epsilon, bottom)) =
      ∫⁻ anchor : PhasePoint d, ∫⁻ joint,
        Q (joint.2.1.2, ((joint.2.1.1, assembleTop slot anchor joint.1), joint.2.2))
          ∂singleTopAnchorKernel segment d n lengthEq pivot slot epsilon anchor := by
  rw [lintegral_regularEndpointPinnedChain_eq_anchor_partner
    segment d n lengthEq pivot slot hd he Q hQ]
  apply lintegral_congr
  intro anchor
  have assembledMeasurable : Measurable (fun joint : PhasePoint d × (Output × Bonds) =>
      assembleTop slot anchor joint.1) :=
    (measurable_assembleTop slot).comp (measurable_const.prodMk measurable_fst)
  have coordinatesMeasurable : Measurable (fun joint : PhasePoint d × (Output × Bonds) =>
      (joint.2.1.2, ((joint.2.1.1, assembleTop slot anchor joint.1), joint.2.2))) :=
    (measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk
      (((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
        assembledMeasurable).prodMk (measurable_snd.comp measurable_snd))
  exact (lintegral_singleTopAnchorKernel segment d n lengthEq pivot slot epsilon anchor
    (fun joint => Q (joint.2.1.2,
      ((joint.2.1.1, assembleTop slot anchor joint.1), joint.2.2)))
      (hQ.comp coordinatesMeasurable)).symm

/-- Full joint measure disintegration by the actual selected top anchor.
The displayed reader keeps both top phases, the entire recovered bottom,
the original signed time and all original bond coordinates. -/
theorem regularEndpointPinnedChain_jointMeasure_singleTopAnchor (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon) :
    (volume : Measure Pair) ⊗ₘ
      (regularEndpointPinnedChainKernel segment d n lengthEq pivot slot .C).comap
        (fun bottom : Pair => (epsilon, bottom))
        (measurable_const.prodMk measurable_id) =
      ((volume : Measure (PhasePoint d)) ⊗ₘ
        singleTopAnchorKernel segment d n lengthEq pivot slot epsilon).map
          (fun joint : PhasePoint d × (PhasePoint d × (Output × Bonds)) =>
            (joint.2.2.1.2,
              ((joint.2.2.1.1, assembleTop slot joint.1 joint.2.1), joint.2.2.2))) := by
  letI := isSFiniteKernel_definition73RegularContactKernel d .C
  letI := isMarkovKernel_endpointPinnedCopyKernel segment d n lengthEq pivot slot
  letI : IsSFiniteKernel (regularEndpointPinnedChainKernel segment d n lengthEq pivot slot .C) := by
    unfold regularEndpointPinnedChainKernel
    infer_instance
  letI := isSFiniteKernel_singleTopAnchorKernel segment d n lengthEq pivot slot epsilon
  have assembledMeasurable : Measurable
      (fun joint : PhasePoint d × (PhasePoint d × (Output × Bonds)) =>
        assembleTop slot joint.1 joint.2.1) :=
    (measurable_assembleTop slot).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have readMeasurable : Measurable
      (fun joint : PhasePoint d × (PhasePoint d × (Output × Bonds)) =>
        (joint.2.2.1.2,
          ((joint.2.2.1.1, assembleTop slot joint.1 joint.2.1), joint.2.2.2))) := by
    fun_prop
  apply Measure.ext_of_lintegral _
  intro Q hQ
  have testMeasurable : Measurable
      (fun joint : PhasePoint d × (PhasePoint d × (Output × Bonds)) =>
        Q (joint.2.2.1.2,
          ((joint.2.2.1.1, assembleTop slot joint.1 joint.2.1), joint.2.2.2))) :=
    hQ.comp readMeasurable
  rw [lintegral_map hQ readMeasurable, Measure.lintegral_compProd hQ,
    Measure.lintegral_compProd testMeasurable]
  exact lintegral_regularEndpointPinnedChain_eq_singleTopAnchorKernel
    segment d n lengthEq pivot slot hd he Q hQ

/-- For every supplied anchor, the genuine single-anchor kernel keeps
ALL original bond phases at that anchor almost everywhere. This follows
from the constructed residual fiber, not a support assumption on contact. -/
theorem ae_singleTopAnchorKernel_bonds_eq_anchor (epsilon : ℝ) (anchor : PhasePoint d) :
    ∀ᵐ joint ∂singleTopAnchorKernel segment d n lengthEq pivot slot epsilon anchor,
      joint.2.2 = (fun _ : OriginalBond segment => anchor) := by
  letI := isSFiniteKernel_reverseEndpointPinnedChainKernel segment d n lengthEq pivot slot epsilon
  unfold singleTopAnchorKernel
  apply Kernel.ae_compProd_of_ae_ae
    (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const)
  apply Filter.Eventually.of_forall
  intro partner
  change ∀ᵐ pair ∂reverseEndpointPinnedChainKernel segment d n lengthEq pivot slot epsilon
    (assembleTop slot anchor partner), pair.2 = (fun _ : OriginalBond segment => anchor)
  rw [reverseEndpointPinnedChainKernel_eq_map]
  have graphMeasurable : Measurable (fun output : Output =>
      (output, fun _ : OriginalBond segment =>
        definition73PhasePairAtSlot (assembleTop slot anchor partner) slot)) :=
    measurable_id.prodMk measurable_const
  apply (ae_map_iff graphMeasurable.aemeasurable
    (measurableSet_eq_fun measurable_snd measurable_const)).mpr
  exact Filter.Eventually.of_forall (fun _ => by rw [selectedSlot_assembleTop])

/-- Reading all original bonds yields a Dirac weighted by the ACTUAL
single-anchor kernel mass, including zero or infinite mass. It is not
silently normalized to a probability measure. -/
theorem singleTopAnchorKernel_map_bonds (epsilon : ℝ) (anchor : PhasePoint d) :
    (singleTopAnchorKernel segment d n lengthEq pivot slot epsilon anchor).map
      (fun joint => joint.2.2) =
        (singleTopAnchorKernel segment d n lengthEq pivot slot epsilon anchor Set.univ) •
          Measure.dirac (fun _ : OriginalBond segment => anchor) := by
  rw [Measure.map_congr
    (ae_singleTopAnchorKernel_bonds_eq_anchor segment d n lengthEq pivot slot epsilon anchor)]
  exact Measure.map_const _ _

/-- At the geometrically derived singleton-lowest port, the actual
all-edge update writes the outer anchor to the SAME raw original bond. -/
theorem singletonAnchorUpdate_read
    (hpath : M.LinePathWellFormed) (nonempty : segment.bondsInSegment.Nonempty)
    (first : M.Atom) (rest : List M.Atom) (order : segment.atomsLowToHigh = first :: rest)
    (presentation : M.Definition73AtomBranchPresentation first)
    (source : Definition73AllEdgePhaseConfiguration d M) (anchor partner : PhasePoint d) :
    presentation.updateOutgoingAllEdgePhase source
      (assembleTop (singletonEndpointAnchorSlot hpath segment nonempty first rest order presentation)
        anchor partner)
      (singletonFirstIncomingBond hpath segment nonempty first rest order).val.val = anchor := by
  rw [singletonEndpointAnchorSlot_update_phase hpath segment nonempty first rest order presentation]
  exact selectedSlot_assembleTop _ anchor partner

/-- The same native single-anchor disintegration at the ACTUAL derived
singleton pivot and output slot. The C-kind premise identifies the genuine
endpoint kind; no independently supplied anchor or slot match is required. -/
theorem lintegral_singletonEndpointPinnedChain_eq_anchor_partner
    (hpath : M.LinePathWellFormed) (nonempty : segment.bondsInSegment.Nonempty)
    (first : M.Atom) (rest : List M.Atom) (order : segment.atomsLowToHigh = first :: rest)
    (presentation : M.Definition73AtomBranchPresentation first) (isC : M.atomKind first = .C)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Pair × (Output × Bonds) → ℝ≥0∞) (hQ : Measurable Q) :
    let actualPivot := singletonFirstIncomingBond hpath segment nonempty first rest order
    let actualSlot := singletonEndpointAnchorSlot hpath segment nonempty first rest order presentation
    (∫⁻ bottom : Pair, ∫⁻ pair, Q (bottom, pair)
      ∂regularEndpointPinnedChainKernel segment d n lengthEq actualPivot actualSlot
        (M.atomKind first) (epsilon, bottom)) =
      ∫⁻ anchor : PhasePoint d, ∫⁻ partner : PhasePoint d, ∫⁻ pair,
        Q (pair.1.2, ((pair.1.1, assembleTop actualSlot anchor partner), pair.2))
          ∂reverseEndpointPinnedChainKernel segment d n lengthEq actualPivot actualSlot epsilon
            (assembleTop actualSlot anchor partner) := by
  dsimp only
  rw [isC]
  exact lintegral_regularEndpointPinnedChain_eq_anchor_partner segment d n lengthEq
    (singletonFirstIncomingBond hpath segment nonempty first rest order)
    (singletonEndpointAnchorSlot hpath segment nonempty first rest order presentation) hd he Q hQ

end
end Boltzmann.Molecule.RawIncidence.OvSegment.SingleTopAnchorDisintegration
