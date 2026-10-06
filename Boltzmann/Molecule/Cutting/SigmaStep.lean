module

public import Boltzmann.Molecule.Cutting.SigmaCount
public import Boltzmann.Molecule.Cutting.Prop122

/-!
# The increment of the counting functional along the algorithm UP

Locked source: arXiv:2408.07818v3, proof of Proposition 12.2(3), printed page
128:

> "It is straightforward to check that cutting a `{2}`, `{33}`, `{3}` and `{4}`
> molecule increases the value of `σ` by 1, 1, 0 and −1."

Each legal step of Definition 12.1 is matched with its increment here.  The
bookkeeping steps of Definition 12.1(2) cut nothing and leave `σ` alone; a
single cut of an atom of degree `d` changes `σ` by `3 − d`; and a pair cut
changes it by `+1`, because the second atom of the pair has degree 2 once the
first has been cut.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-- **Proposition 12.2(3), the increment of `σ` along UP.**  Every legal step
changes `σ` by `3` minus the degree of the atom it cuts, with a pair cut
counting as `+1`. -/
theorem sigmaCount_upStep (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (h104 : M.NoTwoOvSegments) {st : UpState M} {A : Finset M.Atom}
    {st' : UpState M} (hstep : M.UpStep st A st') (hinv : M.UpInvariant st) :
    (A = ∅ ∧ M.sigmaCount st'.remaining = M.sigmaCount st.remaining) ∨
      (∃ n : M.Atom, A = {n} ∧ n ∈ st.remaining ∧
        M.sigmaCount st'.remaining =
          M.sigmaCount st.remaining + 3 - (M.degreeIn st.remaining n : ℤ)) ∨
      (∃ m k : M.Atom, A = {m, k} ∧ m ≠ k ∧
        M.sigmaCount st'.remaining = M.sigmaCount st.remaining + 1) := by
  classical
  cases hstep with
  | @degTwo n _ hn _ =>
      exact Or.inr (Or.inl ⟨n, rfl, hn,
        M.sigmaCount_erase hpath hacyclic hreg h104 hn⟩)
  | chooseDegThree _ _ _ => exact Or.inl ⟨rfl, rfl⟩
  | chooseAny _ _ _ _ => exact Or.inl ⟨rfl, rfl⟩
  | @cutSingle m hhigh _ =>
      exact Or.inr (Or.inl ⟨m, rfl, hinv.focus_subset hhigh.1,
        M.sigmaCount_erase hpath hacyclic hreg h104
          (hinv.focus_subset hhigh.1)⟩)
  | @cutPair m k hhigh hdegm hk hkm hdegk hov =>
      refine Or.inr (Or.inr ⟨m, k, rfl, Ne.symm hkm, ?_⟩)
      have hm : m ∈ st.remaining := hinv.focus_subset hhigh.1
      have hkerase : k ∈ st.remaining.erase m :=
        Finset.mem_erase.mpr ⟨hkm, hk⟩
      have hdrop := M.degreeIn_erase_of_ovAdjacentIn hpath hacyclic hreg h104
        hk hkm hov
      have hsdiff : st.remaining \ {m, k} = (st.remaining.erase m).erase k := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
          Finset.mem_singleton]
        tauto
      show M.sigmaCount (st.remaining \ {m, k}) = _
      rw [hsdiff]
      refine M.sigmaCount_erase_erase hpath hacyclic hreg h104 hm hkerase
        hdegm ?_
      omega

end RawIncidence

end Boltzmann.Molecule
