module

public import Boltzmann.Molecule.Definition73AtomLinearization
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.StdBasis

/-!
# A conditional determinant lemma on the actual finite atom carrier

This is a pure linear-algebra dependency for the coordinate construction
around Definition 7.3 and Proposition 7.5 of arXiv:2408.07818v3, printed
pages 64--67. It concerns an arbitrary linear endomorphism of a product
indexed by the literal atom carrier and a given actual atom schedule.

The hypothesis explicitly says that every block from a later input atom
to an earlier output atom is zero. Under that hypothesis the determinant
is the product of the determinants of the actual diagonal blocks. This
module does not claim that an actual residual derivative satisfies the
hypothesis; those block identities must be proved separately before use.

The same finite basis of the local real vector space is used at every atom.
Rows and columns are labeled by the order-dual schedule index so Mathlib's
upper-block-triangular convention matches the stated future-zero condition.
Each diagonal fiber is reindexed on both sides by one explicit equivalence,
which leaves its determinant unchanged. No individual phase coordinates,
positive local dimension or nonempty atom carrier are assumed.

Bottom phases are not variables of this endomorphism; in a subsequent
fixed-bottom application they remain parameters. No actual global Jacobian,
measure transport, mass normalization or global Delta identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

variable {M : RawIncidence}

private theorem atomBlockMatrixEntry
    {E I : Type*} [AddCommGroup E] [Module ℝ E] [Fintype I] [DecidableEq I]
    (basis : Module.Basis I ℝ E) (L : (M.Atom → E) →ₗ[ℝ] (M.Atom → E))
    (row column : M.Atom) (i j : I) :
    LinearMap.toMatrix (Pi.basis fun _ : M.Atom ↦ basis)
        (Pi.basis fun _ : M.Atom ↦ basis) L ⟨row, i⟩ ⟨column, j⟩ =
      LinearMap.toMatrix basis basis
        ((LinearMap.proj row).comp
          (L.comp (LinearMap.single ℝ (fun _ : M.Atom ↦ E) column))) i j := by
  simp only [LinearMap.toMatrix_apply', Pi.basis_apply, Pi.basis_repr,
    LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply]

private def atomBlockIndexEquiv {I : Type*}
    (schedule : M.Definition73AtomLinearization) (atom : M.Atom) :
    I ≃ {coordinate : Σ _ : M.Atom, I //
      OrderDual.toDual (schedule.indexOf coordinate.1) =
        OrderDual.toDual (schedule.indexOf atom)} where
  toFun index := ⟨⟨atom, index⟩, rfl⟩
  invFun coordinate := coordinate.1.2
  left_inv _ := rfl
  right_inv coordinate := by
    rcases coordinate with ⟨⟨other, index⟩, hindex⟩
    have hatom : other = atom := schedule.indexOf_injective hindex
    subst other
    rfl

namespace RawIncidence.Definition73AtomLinearization

/-- Pure conditional block determinant factorization on the actual atom
carrier. The future-zero block hypothesis is explicit; it is not a claim
about any particular global residual or its derivative. -/
theorem det_atomIndexedLinearMap_of_futureBlocks_zero
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (schedule : M.Definition73AtomLinearization)
    (L : (M.Atom → E) →ₗ[ℝ] (M.Atom → E))
    (hfuture : ∀ current later : M.Atom,
      schedule.indexOf current < schedule.indexOf later →
        (LinearMap.proj current).comp
          (L.comp (LinearMap.single ℝ (fun _ : M.Atom ↦ E) later)) = 0) :
    L.det = ∏ atom : M.Atom,
      ((LinearMap.proj atom).comp
        (L.comp (LinearMap.single ℝ (fun _ : M.Atom ↦ E) atom))).det := by
  classical
  let localBasis := Module.finBasis ℝ E
  let basis := Pi.basis fun _ : M.Atom ↦ localBasis
  let matrix := LinearMap.toMatrix basis basis L
  let blockLabel : (Σ _ : M.Atom, Fin (Module.finrank ℝ E)) →
      OrderDual (Fin M.atomCount) := fun coordinate ↦
    OrderDual.toDual (schedule.indexOf coordinate.1)
  have htriangular : matrix.BlockTriangular blockLabel := by
    rintro ⟨row, i⟩ ⟨column, j⟩ hbefore
    have horder : schedule.indexOf row < schedule.indexOf column := hbefore
    change LinearMap.toMatrix (Pi.basis fun _ : M.Atom ↦ localBasis)
      (Pi.basis fun _ : M.Atom ↦ localBasis) L ⟨row, i⟩ ⟨column, j⟩ = 0
    rw [atomBlockMatrixEntry localBasis L row column i j, hfuture row column horder]
    simp
  have hdiagonal (atom : M.Atom) :
      (matrix.toSquareBlock blockLabel (OrderDual.toDual (schedule.indexOf atom))).det =
        ((LinearMap.proj atom).comp
          (L.comp (LinearMap.single ℝ (fun _ : M.Atom ↦ E) atom))).det := by
    let reindex := atomBlockIndexEquiv (I := Fin (Module.finrank ℝ E)) schedule atom
    have hmatrix :
        (matrix.toSquareBlock blockLabel
            (OrderDual.toDual (schedule.indexOf atom))).submatrix reindex reindex =
          LinearMap.toMatrix localBasis localBasis
            ((LinearMap.proj atom).comp
              (L.comp (LinearMap.single ℝ (fun _ : M.Atom ↦ E) atom))) := by
      ext i j
      change LinearMap.toMatrix (Pi.basis fun _ : M.Atom ↦ localBasis)
        (Pi.basis fun _ : M.Atom ↦ localBasis) L ⟨atom, i⟩ ⟨atom, j⟩ = _
      exact atomBlockMatrixEntry localBasis L atom atom i j
    calc
      (matrix.toSquareBlock blockLabel (OrderDual.toDual (schedule.indexOf atom))).det =
          ((matrix.toSquareBlock blockLabel
            (OrderDual.toDual (schedule.indexOf atom))).submatrix reindex reindex).det :=
        (Matrix.det_submatrix_equiv_self reindex _).symm
      _ = _ := by rw [hmatrix, LinearMap.det_toMatrix]
  let scheduleEquiv : OrderDual (Fin M.atomCount) ≃ M.Atom :=
    { toFun := fun index ↦ schedule.atomAt (OrderDual.ofDual index)
      invFun := fun atom ↦ OrderDual.toDual (schedule.indexOf atom)
      left_inv := fun index ↦ schedule.indexOf_atomAt index
      right_inv := fun atom ↦ schedule.atomAt_indexOf atom }
  calc
    L.det = matrix.det := (LinearMap.det_toMatrix basis L).symm
    _ = ∏ index : OrderDual (Fin M.atomCount),
        (matrix.toSquareBlock blockLabel index).det := htriangular.det_fintype
    _ = ∏ atom : M.Atom,
        ((LinearMap.proj atom).comp
          (L.comp (LinearMap.single ℝ (fun _ : M.Atom ↦ E) atom))).det := by
      apply Fintype.prod_equiv scheduleEquiv
      intro index
      have h := hdiagonal (scheduleEquiv index)
      have hlabel : OrderDual.toDual (schedule.indexOf (scheduleEquiv index)) = index :=
        scheduleEquiv.symm_apply_apply index
      rw [hlabel] at h
      exact h

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
