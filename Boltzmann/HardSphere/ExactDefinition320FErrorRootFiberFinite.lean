import Boltzmann.HardSphere.ExactLayerCarrierBounds
import Boltzmann.HardSphere.ExactDefinition320FRootFiberFinite

/-!
# Finite fixed-root fibers of the corrected error family `F^err`

Locked source: arXiv:2408.07818v3, Definition 3.20(2), printed page 32:

> "(2) The set `F^err_{Lambda_ell}`.  `F^err_{Lambda_ell}` is the set of
> equivalence classes `[M]` as in (1) that satisfy conditions (1a)-(1d),
> except that (1d) is assumed only for `ell' <= ell - 1`.  Moreover, for
> `ell' = ell`, instead of (1a) we assume that each component of `M_ell`
> contains `<= Lambda_ell` clusters and there exists a unique component that
> contains exactly `Lambda_ell` clusters."

Reading adopted here.  The printed sentence replaces (1a) at the top layer.
Read with (1a) replaced in full, the top-layer per-cluster caps
`|M_j|_p <= Lambda_ell` and `rho(M_j) <= Gamma` and the root cap
`|r(M_ell)| <= A_ell` all disappear, the top-layer clusters carry no size
bound, and no raw carrier bound and no fiber finiteness can hold.  The reading
used below replaces only the conjunct the sentence actually restates, namely
the count of clusters per component, which changes from the strict `<` of
(1a) to `<=` together with a unique maximizer, and retains the other conjuncts
of (1a) at the top layer.  This is the reading under which the error family is
a bounded family, matching its role as the Penrose truncation error, where the
truncation caps the cluster count and nothing else.

`ExactIsFErrorRepresentativeBounded` is the committed literal predicate
`ExactIsFErrorRepresentative` conjoined with the retained caps, so it refines
the committed predicate rather than replacing it, and every consumer of the
committed predicate still applies.

Under this reading every layer satisfies the same shared per-layer hypothesis
`ExactLayerCarrierBounded` with the same caps as a regular-`F` representative,
so the five raw carrier bounds and the finite code of gates B2.1-B2.3 are the
regular-`F` ones verbatim, and every fixed-root fiber is finite.

No cardinality estimate, no equation (3.17)-(3.20), no integral realization,
and no Proposition 3.25 statement follows.  The truncation-error and `T^err`
families are not treated here.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere

noncomputable section

namespace MoleculeData

/-! ## The bounded reading of Definition 3.20(2) -/

/-- The conjuncts of clause (1a) that the literal reading of Definition
3.20(2) drops at the top layer: the root cap and the per-cluster caps. -/
def ExactDefinition320TopErrorRetainedCaps
    (parameters : Definition320Parameters) (data : MoleculeData)
    (h : data.WellFormed) : Prop :=
  (data.layers.linesCrossingAt data.layers.bounds.top).card ≤
      parameters.particleCap parameters.ell ∧
    ∀ cluster : data.ExactLayerCluster data.layers.bounds.top,
      data.exactLayerClusterParticleNumber data.layers.bounds.top cluster ≤
          parameters.clusterCap parameters.ell ∧
        data.exactLayerClusterRecollisionNumber h data.layers.bounds.top cluster ≤
          (parameters.recollisionCap : ℤ)

/-- The corrected `F^err` predicate under the bounded reading. -/
def ExactIsFErrorRepresentativeBounded
    (parameters : Definition320Parameters) (M : LabeledMolecule) : Prop :=
  ExactIsFErrorRepresentative parameters M ∧
    ExactDefinition320TopErrorRetainedCaps parameters M.data M.wellFormed

/-- The bounded reading refines the committed literal predicate. -/
theorem ExactIsFErrorRepresentativeBounded.exactIsFErrorRepresentative
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFErrorRepresentativeBounded parameters M) :
    ExactIsFErrorRepresentative parameters M := hF.1

/-- A bounded corrected `F^err` representative has exactly the interval
`[1 : ell]`. -/
theorem ExactIsFErrorRepresentativeBounded.layers_bounds_eq
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFErrorRepresentativeBounded parameters M) :
    M.data.layers.bounds = parameters.exactFBounds :=
  LayerBounds.ext' hF.1.1 hF.1.2.1

/-! ## The shared per-layer hypothesis at every layer -/

/-- Under the bounded reading every layer, top included, carries the shared
per-layer hypothesis with the regular caps. -/
theorem ExactIsFErrorRepresentativeBounded.exactLayerCarrierBounded
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFErrorRepresentativeBounded parameters M)
    (layer : AtomLayer M.data.layers.bounds) :
    ExactLayerCarrierBounded M.data M.wellFormed layer
      (parameters.particleCap layer.1) (parameters.clusterCap layer.1)
      parameters.recollisionCap := by
  by_cases hlt : layer.1 < parameters.ell
  · exact exactLayerCarrierBounded_of_clauseA parameters M.data M.wellFormed layer
      (hF.1.2.2.2.1 layer hlt)
  · have hle : layer.1 ≤ M.data.layers.bounds.ellHi := (Finset.mem_Icc.mp layer.2).2
    have hell : M.data.layers.bounds.ellHi = parameters.ell := hF.1.2.1
    have hval : layer.1 = parameters.ell := by omega
    have htop : layer = M.data.layers.bounds.top :=
      Subtype.ext (show layer.1 = M.data.layers.bounds.ellHi by omega)
    rw [hval, htop]
    exact ⟨hF.2.1, hF.1.2.2.2.2.1.1, hF.2.2⟩

/-! ## The five raw carrier bounds -/

theorem ExactIsFErrorRepresentativeBounded.lineCount_le_exactFLineBound
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFErrorRepresentativeBounded parameters M) :
    M.data.incidence.lineCount ≤ parameters.exactFLineBound := by
  classical
  calc
    M.data.incidence.lineCount
        ≤ ∑ layer : AtomLayer M.data.layers.bounds,
            (M.data.layers.linesOccurringAt layer).card :=
          M.data.layers.lineCount_le_sum_card_linesOccurringAt_of_allParticleLines
            hF.1.allParticleLinesHaveNonemptyLifespan
    _ ≤ ∑ layer : AtomLayer M.data.layers.bounds,
          parameters.particleCap layer.1 * parameters.clusterCap layer.1 ^ 2 :=
          Finset.sum_le_sum fun layer _ =>
            card_linesOccurringAt_le_of_bounded M.data M.wellFormed layer
              (hF.exactLayerCarrierBounded layer) (hF.1.2.2.2.2.2.1 layer)
    _ = ∑ k ∈ Finset.Icc M.data.layers.bounds.ellLo M.data.layers.bounds.ellHi,
          parameters.particleCap k * parameters.clusterCap k ^ 2 :=
          LayerBounds.sum_atomLayer_eq_sum_Icc M.data.layers.bounds
            (fun k => parameters.particleCap k * parameters.clusterCap k ^ 2)
    _ = parameters.exactFLineBound := by
          unfold Definition320Parameters.exactFLineBound
          rw [hF.1.1, hF.1.2.1]

theorem ExactIsFErrorRepresentativeBounded.atomCount_le_exactFAtomBound
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFErrorRepresentativeBounded parameters M) :
    M.data.incidence.atomCount ≤ parameters.exactFAtomBound := by
  classical
  calc
    M.data.incidence.atomCount
        = ∑ layer : AtomLayer M.data.layers.bounds, (M.data.layers.atomsAt layer).card :=
          M.data.atomCount_eq_sum_card_atomsAt
    _ ≤ ∑ layer : AtomLayer M.data.layers.bounds,
          (parameters.particleCap layer.1 * parameters.clusterCap layer.1 ^ 2 *
              (1 + parameters.recollisionCap) +
            parameters.particleCap layer.1 * parameters.clusterCap layer.1) :=
          Finset.sum_le_sum fun layer _ =>
            card_atomsAt_le_of_bounded M layer (hF.exactLayerCarrierBounded layer)
              (hF.1.2.2.2.2.2.1 layer) (hF.1.2.2.2.2.2.2.1.1 layer)
    _ = ∑ k ∈ Finset.Icc M.data.layers.bounds.ellLo M.data.layers.bounds.ellHi,
          (parameters.particleCap k * parameters.clusterCap k ^ 2 *
              (1 + parameters.recollisionCap) +
            parameters.particleCap k * parameters.clusterCap k) :=
          LayerBounds.sum_atomLayer_eq_sum_Icc M.data.layers.bounds
            (fun k => parameters.particleCap k * parameters.clusterCap k ^ 2 *
                (1 + parameters.recollisionCap) +
              parameters.particleCap k * parameters.clusterCap k)
    _ = parameters.exactFAtomBound := by
          unfold Definition320Parameters.exactFAtomBound
          rw [hF.1.1, hF.1.2.1]

theorem ExactIsFErrorRepresentativeBounded.portCount_le_four_mul_exactFAtomBound
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFErrorRepresentativeBounded parameters M) :
    M.data.incidence.portCount ≤ 4 * parameters.exactFAtomBound := by
  rw [M.data.incidence.portCount_eq_four_mul_atomCount
    M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts]
  exact Nat.mul_le_mul_left 4 hF.atomCount_le_exactFAtomBound

theorem ExactIsFErrorRepresentativeBounded.edgeCount_le
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFErrorRepresentativeBounded parameters M) :
    M.data.incidence.edgeCount ≤
      4 * parameters.exactFAtomBound + parameters.exactFLineBound :=
  le_trans (M.data.incidence.edgeCount_le_portCount_add_lineCount
      M.wellFormed.linePathWellFormed)
    (Nat.add_le_add hF.portCount_le_four_mul_exactFAtomBound
      hF.lineCount_le_exactFLineBound)

theorem ExactIsFErrorRepresentativeBounded.linkCount_le
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFErrorRepresentativeBounded parameters M) :
    M.data.incidence.linkCount ≤
      parameters.particleCap 1 * parameters.clusterCap 1 ^ 2 := by
  have hbottom : (M.data.layers.bounds.bottom).1 = 1 := hF.1.1
  refine le_trans (M.data.linkCount_le_card_linesOccurringAt_bottom M.wellFormed hF.1.1
    hF.1.2.2.2.2.2.2.1.2) ?_
  have hlayer := card_linesOccurringAt_le_of_bounded M.data M.wellFormed
    M.data.layers.bounds.bottom (hF.exactLayerCarrierBounded _)
    (hF.1.2.2.2.2.2.1 _)
  rw [hbottom] at hlayer
  exact hlayer

/-- Gate B2.1 for the bounded error family, in the regular-`F` packaged
form. -/
theorem ExactIsFErrorRepresentativeBounded.exactFRawBounded
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFErrorRepresentativeBounded parameters M) :
    parameters.ExactFRawBounded M.data.incidence :=
  ⟨hF.atomCount_le_exactFAtomBound, hF.edgeCount_le,
    hF.portCount_le_four_mul_exactFAtomBound, hF.lineCount_le_exactFLineBound,
    hF.linkCount_le⟩

end MoleculeData

open MoleculeData

/-! ## The fixed-root fiber and its finiteness -/

/-- The fixed-root fiber of the bounded corrected `F^err` quotient. -/
abbrev ExactDefinition320FErrorRootFiber
    (parameters : Definition320Parameters) (H : Finset ℕ) :=
  Definition320RootFiber (ExactIsFErrorRepresentativeBounded parameters) H

/-- The code of one bounded corrected error representative whose literal
root-label set is `H`.  The code type is the regular-`F` one, because the raw
carrier bounds coincide. -/
def exactFErrorRepresentativeCode {parameters : Definition320Parameters} {H : Finset ℕ}
    (M : {M : LabeledMolecule // ExactIsFErrorRepresentativeBounded parameters M})
    (hH : M.1.labels.rootLabelSet M.1.data.layers = H) :
    ExactFRootFiberCode parameters H :=
  ⟨⟨⟨M.1.data.incidence, M.2.exactFRawBounded⟩,
      (⟨M.1.data.layers, M.2.layers_bounds_eq⟩, M.1.data.links)⟩,
    fun line =>
      if hroot : M.1.data.layers.IsRootLine line then
        some ⟨M.1.labels line, by
          rw [← hH]
          exact Finset.mem_image_of_mem _
            ((M.1.data.layers.mem_rootLines line).mpr hroot)⟩
      else none⟩

/-- Representatives with the same code are equivalent. -/
theorem labeledMoleculeEquivalent_of_exactFErrorRepresentativeCode_eq
    {parameters : Definition320Parameters} {H : Finset ℕ}
    (M N : {M : LabeledMolecule // ExactIsFErrorRepresentativeBounded parameters M})
    (hM : M.1.labels.rootLabelSet M.1.data.layers = H)
    (hN : N.1.labels.rootLabelSet N.1.data.layers = H)
    (hcode : exactFErrorRepresentativeCode M hM = exactFErrorRepresentativeCode N hN) :
    LabeledMoleculeEquivalent M.1 N.1 := by
  rcases M with ⟨⟨⟨incidenceM, layersM, linksM⟩, wellFormedM, labelsM⟩, hFM⟩
  rcases N with ⟨⟨⟨incidenceN, layersN, linksN⟩, wellFormedN, labelsN⟩, hFN⟩
  unfold exactFErrorRepresentativeCode at hcode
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
  simp only [dif_pos hroot, Option.some.injEq, Subtype.mk.injEq] at hline
  exact hline.symm

/-- A representative of a class in the fiber over `H` has literal root-label
set `H`. -/
theorem exactFError_rootLabelSet_out_eq {parameters : Definition320Parameters}
    {H : Finset ℕ} (fiber : ExactDefinition320FErrorRootFiber parameters H) :
    (Quotient.out fiber.1).1.labels.rootLabelSet
        (Quotient.out fiber.1).1.data.layers = H := by
  have hclass := fiber.2
  rw [← Quotient.out_eq fiber.1] at hclass
  exact hclass

/-- The code of a class: the code of a chosen representative. -/
def exactFErrorRootFiberEncode {parameters : Definition320Parameters} {H : Finset ℕ}
    (fiber : ExactDefinition320FErrorRootFiber parameters H) :
    ExactFRootFiberCode parameters H :=
  exactFErrorRepresentativeCode (Quotient.out fiber.1) (exactFError_rootLabelSet_out_eq fiber)

theorem exactFErrorRootFiberEncode_injective (parameters : Definition320Parameters)
    (H : Finset ℕ) :
    Function.Injective
      (exactFErrorRootFiberEncode (parameters := parameters) (H := H)) := by
  intro first second hcode
  apply Subtype.ext
  have hequivalent :=
    labeledMoleculeEquivalent_of_exactFErrorRepresentativeCode_eq
      (Quotient.out first.1) (Quotient.out second.1)
      (exactFError_rootLabelSet_out_eq first) (exactFError_rootLabelSet_out_eq second) hcode
  calc
    first.1 = Quotient.mk _ (Quotient.out first.1) := (Quotient.out_eq first.1).symm
    _ = Quotient.mk _ (Quotient.out second.1) := Quotient.sound hequivalent
    _ = second.1 := Quotient.out_eq second.1

/-- **Every fixed-root fiber of the bounded corrected `F^err` quotient is
finite.** -/
theorem exactDefinition320FErrorRootFiber_finite (parameters : Definition320Parameters)
    (H : Finset ℕ) : Finite (ExactDefinition320FErrorRootFiber parameters H) := by
  letI : Finite (ExactFRootFiberCode parameters H) :=
    exactFRootFiberCode_finite parameters H
  exact Finite.of_injective _ (exactFErrorRootFiberEncode_injective parameters H)

instance instFiniteExactDefinition320FErrorRootFiber
    (parameters : Definition320Parameters) (H : Finset ℕ) :
    Finite (ExactDefinition320FErrorRootFiber parameters H) :=
  exactDefinition320FErrorRootFiber_finite parameters H

/-- A finite enumeration of every bounded corrected `F^err` root fiber. -/
def exactDefinition320FErrorRootFiberEnumeration (parameters : Definition320Parameters)
    (H : Finset ℕ) : FiniteEnumeration (ExactDefinition320FErrorRootFiber parameters H) :=
  FiniteEnumeration.ofFinite _

end

end Boltzmann.Molecule
