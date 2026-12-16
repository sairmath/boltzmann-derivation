module

public import Boltzmann.Molecule.ExactDefinition320SizeBound

/-!
# Gate B1 for the truncation-error family: all raw particle lines

Locked source: arXiv:2408.07818v3, Definition 3.20(4), printed page 32:

> "(4) The set `F^{trc.err}_{Lambda_ell}`.  Define `F^{trc.err}_{Lambda_ell}`
> to be the set of equivalence class `[M]` of labeled molecules `M` such that
> it has `ell` layers and satisfies (1a)-(1d) for `ell' <= ell - 1`.  Moreover
> the layer `M_ell` is connected (apart from possible empty ends which are
> root particle lines) and has only C-atoms, and satisfies that
> `|M_ell|_p <= 3 Lambda_ell`, and `rho(M_ell) <= 2 Gamma`; moreover, either
> `|M_ell|_p > Lambda_ell` or `rho(M_ell) > Gamma`."  (3.7)

Every layer below the top carries the same corrected clauses (1a) and (1b) as
a regular-`F` representative, so its occurring lines are bounded by
`A_k Lambda_k^2` exactly as in gate B1 for regular `F`.  The top layer is not
bounded through clusters at all: equation (3.7) bounds its complete occurring
line count by `3 Lambda_ell` directly.  Together with the named all-line
lifespan boundary (Proposition 10.4(5), first sentence), which is the third
conjunct of the corrected predicate, this bounds the complete raw carrier
`lineCount`, not merely the atom-bearing lines.

This file proves the line half only.  It proves no atom, port, edge or link
bound, no finiteness of any truncation-error root fiber, no enumeration, and
no Proposition 3.25 statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open scoped BigOperators

namespace MoleculeData

/-! ## The per-layer line bound of the truncation-error family -/

/-- The occurring-line cap of one layer of a corrected truncation-error
representative: the regular clusters bound below the top layer, and the
literal `3 Lambda_ell` of equation (3.7) at the top. -/
def Definition320Parameters.truncationLayerLineBound
    (parameters : Definition320Parameters) (k : ℕ) : ℕ :=
  if k < parameters.ell then
    parameters.particleCap k * parameters.clusterCap k ^ 2
  else 3 * parameters.clusterCap parameters.ell

/-- The all-line bound of gate B1 for the truncation-error family. -/
def Definition320Parameters.exactFTruncationErrorLineBound
    (parameters : Definition320Parameters) : ℕ :=
  ∑ k ∈ Finset.Icc 1 parameters.ell, parameters.truncationLayerLineBound k

/-- A layer whose index is the upper bound is the top layer. -/
theorem AtomLayer.eq_top_of_val_eq_ellHi {bounds : LayerBounds}
    (layer : AtomLayer bounds) (h : layer.1 = bounds.ellHi) : layer = bounds.top :=
  Subtype.ext h

/-- Every layer of a corrected truncation-error representative has at most
`truncationLayerLineBound` occurring particle lines. -/
theorem ExactIsFTruncationErrorRepresentative.card_linesOccurringAt_le
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFTruncationErrorRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds) :
    (M.data.layers.linesOccurringAt layer).card ≤
      parameters.truncationLayerLineBound layer.1 := by
  classical
  unfold Definition320Parameters.truncationLayerLineBound
  by_cases hlt : layer.1 < parameters.ell
  · rw [ite_eq_left hlt]
    exact card_linesOccurringAt_le_particleCap_mul_clusterCap_sq parameters M.data
      M.wellFormed layer (hF.2.2.2.1 layer hlt) (hF.2.2.2.2.1 layer hlt)
  · rw [ite_eq_right hlt]
    have hle : layer.1 ≤ M.data.layers.bounds.ellHi :=
      (Finset.mem_Icc.mp layer.2).2
    have hell : M.data.layers.bounds.ellHi = parameters.ell := hF.2.1
    have hval : layer.1 = M.data.layers.bounds.ellHi := by omega
    have htop : layer = M.data.layers.bounds.top :=
      AtomLayer.eq_top_of_val_eq_ellHi layer hval
    rw [htop]
    exact hF.2.2.2.2.2.2.2.2.2.2.1

/-- **Gate B1 for `F^{trc.err}`.**  A corrected truncation-error
representative has at most `exactFTruncationErrorLineBound` raw particle
lines.  The complete raw carrier `lineCount` is bounded, not merely the
occurring lines of each layer. -/
theorem ExactIsFTruncationErrorRepresentative.lineCount_le_exactFTruncationErrorLineBound
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFTruncationErrorRepresentative parameters M) :
    M.data.incidence.lineCount ≤ parameters.exactFTruncationErrorLineBound := by
  classical
  calc
    M.data.incidence.lineCount
        ≤ ∑ layer : AtomLayer M.data.layers.bounds,
            (M.data.layers.linesOccurringAt layer).card :=
          M.data.layers.lineCount_le_sum_card_linesOccurringAt_of_allParticleLines
            hF.allParticleLinesHaveNonemptyLifespan
    _ ≤ ∑ layer : AtomLayer M.data.layers.bounds,
          parameters.truncationLayerLineBound layer.1 :=
          Finset.sum_le_sum fun layer _ => hF.card_linesOccurringAt_le layer
    _ = ∑ k ∈ Finset.Icc M.data.layers.bounds.ellLo M.data.layers.bounds.ellHi,
          parameters.truncationLayerLineBound k :=
          LayerBounds.sum_atomLayer_eq_sum_Icc M.data.layers.bounds
            parameters.truncationLayerLineBound
    _ = parameters.exactFTruncationErrorLineBound := by
          unfold Definition320Parameters.exactFTruncationErrorLineBound
          rw [hF.1, hF.2.1]

end MoleculeData

end Boltzmann.Molecule
