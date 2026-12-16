module

public import Boltzmann.HardSphere.ExactDefinition320TFinite
public import Boltzmann.Molecule.ExactDefinition320TruncationSizeBound

/-!
# Finite fixed-root fibers of a bounded corrected truncation-error subcarrier

Locked source: arXiv:2408.07818v3, Definition 3.20(4) and equation (3.7),
printed page 32:

> "(4) ... Moreover the layer `M_ell` is connected (apart from possible empty
> ends which are root particle lines) and has only C-atoms, and satisfies that
> `|M_ell|_p <= 3 Lambda_ell`, and `rho(M_ell) <= 2 Gamma`; moreover, either
> `|M_ell|_p > Lambda_ell` or `rho(M_ell) > Gamma`."

Scope of this file.  Equation (3.7) bounds the complete top layer, whereas
the proof below consumes the explicit per-cluster conjunct
`Definition320TruncationTopClusterCaps`.  The paper allows isolated empty
root ends outside the connected atom-bearing part; thus a complete
line-based layer must not simply be identified with one C-skeleton cluster.
The correspondence between complete-layer and per-cluster caps, including
those empty root ends, is proved separately in
`Proposition325TruncationCarrierCoverage`.
`ExactIsFTruncationErrorRepresentativeBounded` is the existing corrected
predicate conjoined with those caps. The separate coverage theorem proves
equality with the full predicate and its literal fixed-root fibers, so this
enumeration covers that full corrected family after the proved transport.

For this bounded subcarrier all five raw carriers are bounded.  Below the top layer the
regular clauses (1a)-(1c) give the regular bounds.  At the top layer the
occurring lines are capped by `3 Lambda_ell` directly, the layer has no
O-atoms because it is all C-atoms, and its C-atoms are capped through the
per-cluster recollision cap `2 Gamma`.  Every fixed-root fiber is then finite
by the same code as the regular family.

No cardinality estimate, no equation (3.20), no integral realization, and no
Proposition 3.25 statement follows.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere

noncomputable section

namespace MoleculeData

/-! ## The per-cluster reading of equation (3.7) -/

/-- Equation (3.7) read on each Definition-3.11 cluster of the top layer. -/
def Definition320TruncationTopClusterCaps
    (parameters : Definition320Parameters) (data : MoleculeData)
    (h : data.WellFormed) : Prop :=
  ExactLayerClusterCapped data h data.layers.bounds.top
    (3 * parameters.clusterCap parameters.ell) (2 * parameters.recollisionCap)

/-- The corrected truncation-error predicate under the per-cluster reading. -/
def ExactIsFTruncationErrorRepresentativeBounded
    (parameters : Definition320Parameters) (M : LabeledMolecule) : Prop :=
  ExactIsFTruncationErrorRepresentative parameters M ∧
    Definition320TruncationTopClusterCaps parameters M.data M.wellFormed

theorem ExactIsFTruncationErrorRepresentativeBounded.layers_bounds_eq
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFTruncationErrorRepresentativeBounded parameters M) :
    M.data.layers.bounds = parameters.exactFBounds :=
  LayerBounds.ext' hF.1.1 hF.1.2.1

/-- A layer index equal to the upper bound names the top layer. -/
theorem ExactIsFTruncationErrorRepresentativeBounded.eq_top_of_not_lt
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFTruncationErrorRepresentativeBounded parameters M)
    {layer : AtomLayer M.data.layers.bounds} (hlt : ¬ layer.1 < parameters.ell) :
    layer = M.data.layers.bounds.top := by
  have hle : layer.1 ≤ M.data.layers.bounds.ellHi := (Finset.mem_Icc.mp layer.2).2
  have hell : M.data.layers.bounds.ellHi = parameters.ell := hF.1.2.1
  exact Subtype.ext (show layer.1 = M.data.layers.bounds.ellHi by omega)

/-! ## The atom bound -/

/-- The atom cap of one layer of a corrected truncation-error
representative. -/
def Definition320Parameters.truncationLayerAtomBound
    (parameters : Definition320Parameters) (k : ℕ) : ℕ :=
  if k < parameters.ell then
    parameters.particleCap k * parameters.clusterCap k ^ 2 *
        (1 + parameters.recollisionCap) +
      parameters.particleCap k * parameters.clusterCap k
  else 3 * parameters.clusterCap parameters.ell * (1 + 2 * parameters.recollisionCap)

/-- The atom bound of gate B2.1 for the truncation-error family. -/
def Definition320Parameters.exactFTruncationErrorAtomBound
    (parameters : Definition320Parameters) : ℕ :=
  ∑ k ∈ Finset.Icc 1 parameters.ell, parameters.truncationLayerAtomBound k

theorem ExactIsFTruncationErrorRepresentativeBounded.card_atomsAt_le
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFTruncationErrorRepresentativeBounded parameters M)
    (layer : AtomLayer M.data.layers.bounds) :
    (M.data.layers.atomsAt layer).card ≤
      parameters.truncationLayerAtomBound layer.1 := by
  classical
  unfold Definition320Parameters.truncationLayerAtomBound
  by_cases hlt : layer.1 < parameters.ell
  · rw [ite_eq_left hlt]
    exact card_atomsAt_le_of_bounded M layer
      (exactLayerCarrierBounded_of_clauseA parameters M.data M.wellFormed layer
        (hF.1.2.2.2.1 layer hlt))
      (hF.1.2.2.2.2.1 layer hlt) (hF.1.2.2.2.2.2.1 layer hlt)
  · rw [ite_eq_right hlt]
    have htop := hF.eq_top_of_not_lt hlt
    rw [htop]
    refine le_trans (card_atomsAt_le_of_capped_of_isCAtomSet M M.data.layers.bounds.top
      hF.2 hF.1.2.2.2.2.2.2.2.2.2.1) ?_
    exact Nat.mul_le_mul_right _ hF.1.2.2.2.2.2.2.2.2.2.2.1

theorem ExactIsFTruncationErrorRepresentativeBounded.atomCount_le
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFTruncationErrorRepresentativeBounded parameters M) :
    M.data.incidence.atomCount ≤ parameters.exactFTruncationErrorAtomBound := by
  classical
  calc
    M.data.incidence.atomCount
        = ∑ layer : AtomLayer M.data.layers.bounds, (M.data.layers.atomsAt layer).card :=
          M.data.atomCount_eq_sum_card_atomsAt
    _ ≤ ∑ layer : AtomLayer M.data.layers.bounds,
          parameters.truncationLayerAtomBound layer.1 :=
          Finset.sum_le_sum fun layer _ => hF.card_atomsAt_le layer
    _ = ∑ k ∈ Finset.Icc M.data.layers.bounds.ellLo M.data.layers.bounds.ellHi,
          parameters.truncationLayerAtomBound k :=
          LayerBounds.sum_atomLayer_eq_sum_Icc M.data.layers.bounds
            parameters.truncationLayerAtomBound
    _ = parameters.exactFTruncationErrorAtomBound := by
          unfold Definition320Parameters.exactFTruncationErrorAtomBound
          rw [hF.1.1, hF.1.2.1]

/-! ## The remaining raw carriers -/

theorem ExactIsFTruncationErrorRepresentativeBounded.lineCount_le
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFTruncationErrorRepresentativeBounded parameters M) :
    M.data.incidence.lineCount ≤ parameters.exactFTruncationErrorLineBound :=
  hF.1.lineCount_le_exactFTruncationErrorLineBound

theorem ExactIsFTruncationErrorRepresentativeBounded.portCount_le
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFTruncationErrorRepresentativeBounded parameters M) :
    M.data.incidence.portCount ≤ 4 * parameters.exactFTruncationErrorAtomBound := by
  rw [M.data.incidence.portCount_eq_four_mul_atomCount
    M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts]
  exact Nat.mul_le_mul_left 4 hF.atomCount_le

theorem ExactIsFTruncationErrorRepresentativeBounded.edgeCount_le
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFTruncationErrorRepresentativeBounded parameters M) :
    M.data.incidence.edgeCount ≤
      4 * parameters.exactFTruncationErrorAtomBound +
        parameters.exactFTruncationErrorLineBound :=
  le_trans (M.data.incidence.edgeCount_le_portCount_add_lineCount
      M.wellFormed.linePathWellFormed)
    (Nat.add_le_add hF.portCount_le hF.lineCount_le)

theorem ExactIsFTruncationErrorRepresentativeBounded.linkCount_le
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFTruncationErrorRepresentativeBounded parameters M) :
    M.data.incidence.linkCount ≤ parameters.truncationLayerLineBound 1 := by
  have hbottom : (M.data.layers.bounds.bottom).1 = 1 := hF.1.1
  refine le_trans (M.data.linkCount_le_card_linesOccurringAt_bottom M.wellFormed hF.1.1
    hF.1.2.2.2.2.2.2.1) ?_
  have hlayer := hF.1.card_linesOccurringAt_le M.data.layers.bounds.bottom
  rw [hbottom] at hlayer
  exact hlayer

/-- The five raw counts of a bounded corrected truncation-error
representative, packaged. -/
def Definition320Parameters.ExactFTruncationErrorRawBounded
    (parameters : Definition320Parameters) (raw : RawIncidence) : Prop :=
  raw.atomCount ≤ parameters.exactFTruncationErrorAtomBound ∧
    raw.edgeCount ≤ 4 * parameters.exactFTruncationErrorAtomBound +
        parameters.exactFTruncationErrorLineBound ∧
    raw.portCount ≤ 4 * parameters.exactFTruncationErrorAtomBound ∧
    raw.lineCount ≤ parameters.exactFTruncationErrorLineBound ∧
    raw.linkCount ≤ parameters.truncationLayerLineBound 1

theorem ExactIsFTruncationErrorRepresentativeBounded.rawBounded
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFTruncationErrorRepresentativeBounded parameters M) :
    parameters.ExactFTruncationErrorRawBounded M.data.incidence :=
  ⟨hF.atomCount_le, hF.edgeCount_le, hF.portCount_le, hF.lineCount_le, hF.linkCount_le⟩

end MoleculeData

open MoleculeData

/-! ## The finite code and the fibers -/

abbrev ExactFTruncationErrorBoundedRawIncidence (parameters : Definition320Parameters) :=
  RawIncidenceWithBoundedCounts parameters.exactFTruncationErrorAtomBound
    (4 * parameters.exactFTruncationErrorAtomBound +
      parameters.exactFTruncationErrorLineBound)
    (4 * parameters.exactFTruncationErrorAtomBound)
    parameters.exactFTruncationErrorLineBound
    (parameters.truncationLayerLineBound 1)

abbrev ExactFTruncationErrorMoleculeDataCode (parameters : Definition320Parameters) :=
  Σ raw : ExactFTruncationErrorBoundedRawIncidence parameters,
    LayerDataWithBounds raw.1 parameters.exactFBounds × InitialLinkData raw.1

abbrev ExactFTruncationErrorRootFiberCode
    (parameters : Definition320Parameters) (H : Finset ℕ) :=
  Σ code : ExactFTruncationErrorMoleculeDataCode parameters,
    (code.1.1.Line → Option {n : ℕ // n ∈ H})

theorem exactFTruncationErrorRootFiberCode_finite
    (parameters : Definition320Parameters) (H : Finset ℕ) :
    Finite (ExactFTruncationErrorRootFiberCode parameters H) := by
  letI : Finite (ExactFTruncationErrorBoundedRawIncidence parameters) :=
    rawIncidenceWithBoundedCounts_finite _ _ _ _ _
  letI (raw : ExactFTruncationErrorBoundedRawIncidence parameters) :
      Finite (LayerDataWithBounds raw.1 parameters.exactFBounds) :=
    layerDataWithBounds_finite raw.1 parameters.exactFBounds
  letI (raw : ExactFTruncationErrorBoundedRawIncidence parameters) :
      Finite (InitialLinkData raw.1) := initialLinkData_finite raw.1
  letI : Finite (ExactFTruncationErrorMoleculeDataCode parameters) := by infer_instance
  infer_instance

/-- The fixed-root fiber of the bounded corrected truncation-error
quotient. -/
abbrev ExactDefinition320FTruncationErrorRootFiber
    (parameters : Definition320Parameters) (H : Finset ℕ) :=
  Definition320RootFiber (ExactIsFTruncationErrorRepresentativeBounded parameters) H

def exactFTruncationErrorRepresentativeCode
    {parameters : Definition320Parameters} {H : Finset ℕ}
    (M : {M : LabeledMolecule //
      ExactIsFTruncationErrorRepresentativeBounded parameters M})
    (hH : M.1.labels.rootLabelSet M.1.data.layers = H) :
    ExactFTruncationErrorRootFiberCode parameters H :=
  ⟨⟨⟨M.1.data.incidence, M.2.rawBounded⟩,
      (⟨M.1.data.layers, M.2.layers_bounds_eq⟩, M.1.data.links)⟩,
    fun line =>
      if hroot : M.1.data.layers.IsRootLine line then
        some ⟨M.1.labels line, by
          rw [← hH]
          exact Finset.mem_image_of_mem _
            ((M.1.data.layers.mem_rootLines line).mpr hroot)⟩
      else none⟩

theorem labeledMoleculeEquivalent_of_exactFTruncationErrorRepresentativeCode_eq
    {parameters : Definition320Parameters} {H : Finset ℕ}
    (M N : {M : LabeledMolecule //
      ExactIsFTruncationErrorRepresentativeBounded parameters M})
    (hM : M.1.labels.rootLabelSet M.1.data.layers = H)
    (hN : N.1.labels.rootLabelSet N.1.data.layers = H)
    (hcode : exactFTruncationErrorRepresentativeCode M hM =
      exactFTruncationErrorRepresentativeCode N hN) :
    LabeledMoleculeEquivalent M.1 N.1 := by
  rcases M with ⟨⟨⟨incidenceM, layersM, linksM⟩, wellFormedM, labelsM⟩, hFM⟩
  rcases N with ⟨⟨⟨incidenceN, layersN, linksN⟩, wellFormedN, labelsN⟩, hFN⟩
  unfold exactFTruncationErrorRepresentativeCode at hcode
  obtain ⟨hdata, hlabels⟩ := Sigma.mk.inj_iff.mp hcode
  obtain ⟨hraw, hrest⟩ := Sigma.mk.inj_iff.mp hdata
  have hincidence : incidenceM = incidenceN := Subtype.ext_iff.mp hraw
  subst hincidence
  have hrest' := eq_of_heq hrest
  obtain ⟨hlayers, hlinks⟩ := Prod.mk.inj hrest'
  have hlayers' : layersM = layersN := Subtype.ext_iff.mp hlayers
  subst hlayers'
  subst hlinks
  have hlabels' := eq_of_heq hlabels
  apply labeledMoleculeEquivalent_of_eq_data_of_rootLabels
  intro line hroot
  have hline := congrFun hlabels' line
  simp only [dite_eq_left hroot, Option.some.injEq, Subtype.mk.injEq] at hline
  exact hline.symm

theorem exactFTruncationError_rootLabelSet_out_eq
    {parameters : Definition320Parameters} {H : Finset ℕ}
    (fiber : ExactDefinition320FTruncationErrorRootFiber parameters H) :
    (Quotient.out fiber.1).1.labels.rootLabelSet
        (Quotient.out fiber.1).1.data.layers = H := by
  have hclass := fiber.2
  rw [← Quotient.out_eq fiber.1] at hclass
  exact hclass

def exactFTruncationErrorRootFiberEncode
    {parameters : Definition320Parameters} {H : Finset ℕ}
    (fiber : ExactDefinition320FTruncationErrorRootFiber parameters H) :
    ExactFTruncationErrorRootFiberCode parameters H :=
  exactFTruncationErrorRepresentativeCode (Quotient.out fiber.1)
    (exactFTruncationError_rootLabelSet_out_eq fiber)

theorem exactFTruncationErrorRootFiberEncode_injective
    (parameters : Definition320Parameters) (H : Finset ℕ) :
    Function.Injective
      (exactFTruncationErrorRootFiberEncode (parameters := parameters) (H := H)) := by
  intro first second hcode
  apply Subtype.ext
  have hequivalent :=
    labeledMoleculeEquivalent_of_exactFTruncationErrorRepresentativeCode_eq
      (Quotient.out first.1) (Quotient.out second.1)
      (exactFTruncationError_rootLabelSet_out_eq first)
      (exactFTruncationError_rootLabelSet_out_eq second) hcode
  calc
    first.1 = Quotient.mk _ (Quotient.out first.1) := (Quotient.out_eq first.1).symm
    _ = Quotient.mk _ (Quotient.out second.1) := Quotient.sound hequivalent
    _ = second.1 := Quotient.out_eq second.1

/-- **Every fixed-root fiber of the bounded corrected truncation-error
quotient is finite.** -/
theorem exactDefinition320FTruncationErrorRootFiber_finite
    (parameters : Definition320Parameters) (H : Finset ℕ) :
    Finite (ExactDefinition320FTruncationErrorRootFiber parameters H) := by
  letI : Finite (ExactFTruncationErrorRootFiberCode parameters H) :=
    exactFTruncationErrorRootFiberCode_finite parameters H
  exact Finite.of_injective _ (exactFTruncationErrorRootFiberEncode_injective parameters H)

instance instFiniteExactDefinition320FTruncationErrorRootFiber
    (parameters : Definition320Parameters) (H : Finset ℕ) :
    Finite (ExactDefinition320FTruncationErrorRootFiber parameters H) :=
  exactDefinition320FTruncationErrorRootFiber_finite parameters H

/-- A finite enumeration of every bounded corrected truncation-error root
fiber. -/
def exactDefinition320FTruncationErrorRootFiberEnumeration
    (parameters : Definition320Parameters) (H : Finset ℕ) :
    FiniteEnumeration (ExactDefinition320FTruncationErrorRootFiber parameters H) :=
  FiniteEnumeration.ofFinite _

end

end Boltzmann.Molecule
