module

public import Boltzmann.Molecule.Cutting.ToyLayerSelectedQuantitative
public import Boltzmann.Molecule.Cutting.ToyLayerPaperStatement

/-!
# Quantitative toy layer selection at the original successive maxima

The printed last bullet of Proposition 11.24 (p. 121) asks for at least
`rho''` bonds between `M_U` and `M_D`, each connected within `M_D` to
another such bond. In the audited finite-incidence model, coefficient one
is refuted by the path candidate (`ToyPathSelectedCrossDeficit`): two root lines may
cross the selected boundary with no upper atom, so that they are counted
by `v*` through a shared lower atom but contribute no cross bond.

The paper's full construction explicitly handles lines without upper
atoms. Definition 12.12 (2)-(3) (p. 143) counts lines without an atom in
any upper thin slot `k <= gamma` as `u*_gamma`. Its set `S` consists of
lines first meeting slot `gamma`; its `v*` counts sources in `S`, while
partners may lie in the full original crossing set. In the proof of
Proposition 12.15 (3c) (p. 148), `S_2` is already disjoint from `S_1`,
and passing to `S_3` loses at most `|S_1|` in partners. The toy estimate
used here starts with the unchanged full source carrier and pays both
source and partner losses. These are related arguments on different
counted carriers, not the same literal formula.

Proposition 12.15 (3c) concerns the output of Option 1, uses `rho'''/4`,
and permits a degree-three alternative to a paired connection. Its
selected regions and counting parameters differ from those below; this
theorem does not formalize that complete proposition. Figure 40 and the
note after Definition 11.1 motivate retaining a constant proportion.

The theorem packages the paper-facing structural conclusions of
Proposition 11.24 and the strict quantitative bound
`|P| > (1 - 2 C'^ell / C) rho''` at the exact successive maxima of
(11.20). This is derived from the existing additive estimate
`rho'' <= |P| + 2 s_{ell_U}` and the selected-layer separation. Clause B
bounds the counted lines with no upper atom by `s_{ell_U}`; no global
upper-atom coverage premise is supplied. The half-bound retains its
explicit constant threshold. No coefficient-one conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

noncomputable section

/-- The toy structural and quantitative conclusions at the exact successive
maxima of (11.20), retaining the original counted-line carrier. This is
neither the printed coefficient-one bound nor the full Proposition 12.15.
The paired cross bonds `P` are original bonds
between the selected upper region and the selected lower layer, each with
a distinct partner in `P` whose lower endpoint lies in the same component
of the lower layer, and their number satisfies
`(C - 2 C'^ell) * rho'' < C * |P|`, hence `|P| > rho'' / 2` once
`4 C'^ell ≤ C`. -/
theorem toy_proposition1124_of_exactF
    (M : LabeledMolecule) {parameters : MoleculeData.Definition320Parameters}
    (hF : MoleculeData.ExactIsFRepresentative parameters M)
    (hH0 : initialLinkLabelSet M = ∅) (hfull : M.data.incidence.IsFull)
    (hforests : ∀ layer, (M.data.incidence.inducedBondMultigraph
      M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)).IsForest)
    {C C' K : ℝ} (hC : 1 ≤ C) (hC' : 1 ≤ C') (hK : 0 ≤ K)
    (hell : (parameters.ell : ℝ) ≤ C)
    (hroot : C ^ parameters.ell *
      (M.labels.rootLabelSet M.data.layers).card < M.definition71Rho)
    (hfactor : K * C' ^ parameters.ell ≤ C) :
    let hneUpper := M.toy_upper_candidates_nonempty_of_exactF hF hH0 hforests hC hell
    let previous := ToyLayerSelection.choose Finset.univ M.data.layers.toyCrossingCount
      C M.definition71Rho hneUpper
    let upper := ToyLayerSelection.upperSuccessor M.data.layers C M.definition71Rho hneUpper
      (M.toy_top_below_threshold (by rw [hF.2.1]; exact hroot))
    let hneLower := M.toy_lower_candidates_nonempty_of_exactF hF hH0 previous upper rfl hC'
    let lower := ToyLayerSelection.choose (ToyLayerSelection.belowUpper upper)
      (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper) C'
      (M.data.layers.toyCrossingCount previous) hneLower
    M.data.layers.toyExceptionalComponents M.wellFormed.bondOrientation
        (M.data.layers.toyMiddleAtoms lower upper) (M.data.layers.linesCrossingAt previous) = ∅ →
    -- the selected layers and their separation (11.18)–(11.20)
    upper.1 = previous.1 + 1 ∧ lower.1 < upper.1 ∧
    C * M.data.layers.toyCrossingCount upper < C' ^ parameters.ell *
      M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower ∧
    -- first bullet: forests, no fixed ends, few upper components, no lower parent of an upper atom
    (M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation
      (M.data.layers.toyUpperAtoms lower upper)).IsForest ∧
    (M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation
      (M.data.layers.atomsAt lower)).IsForest ∧
    (∀ p : M.data.incidence.Port,
      M.data.incidence.portAtom p ∈ M.data.layers.toyUpperAtoms lower upper →
      M.data.incidence.piecePortForm Finset.univ (M.data.layers.toyUpperAtoms lower upper) p ≠
        .nonemptyEnd .fixed) ∧
    (∀ p : M.data.incidence.Port,
      M.data.incidence.portAtom p ∈ M.data.layers.atomsAt lower →
      M.data.incidence.piecePortForm Finset.univ (M.data.layers.atomsAt lower) p ≠
        .nonemptyEnd .fixed) ∧
    K * M.data.incidence.bondComponentNumber (M.data.layers.toyUpperAtoms lower upper) <
      M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower ∧
    (∀ parent ∈ M.data.layers.atomsAt lower,
      ∀ child ∈ M.data.layers.toyUpperAtoms lower upper, ¬ M.data.incidence.Parent parent child) ∧
    -- second bullet: the paired cross bonds, in quantitative form
    ∃ bonds : Finset M.data.incidence.BondEdge,
      bonds ⊆ M.data.incidence.toyCrossBonds M.wellFormed.bondOrientation
        (M.data.layers.toyUpperAtoms lower upper) (M.data.layers.atomsAt lower) ∧
      (C - 2 * C' ^ parameters.ell) *
          (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower : ℝ) <
        C * (bonds.card : ℝ) ∧
      (4 * C' ^ parameters.ell ≤ C →
        M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower <
          2 * bonds.card) ∧
      ∀ entry ∈ bonds, ∃ exit ∈ bonds, exit ≠ entry ∧
        ∃ hentryD : M.wellFormed.bondOrientation.childAtom entry ∈ M.data.layers.atomsAt lower,
          ∃ hexitD : M.wellFormed.bondOrientation.childAtom exit ∈ M.data.layers.atomsAt lower,
            M.data.incidence.SameBondComponentWithin (M.data.layers.atomsAt lower)
              ⟨M.wellFormed.bondOrientation.childAtom entry, hentryD⟩
              ⟨M.wellFormed.bondOrientation.childAtom exit, hexitD⟩ := by
  dsimp only
  intro hzero
  obtain ⟨hsucc, horder, hseparation, _, hcompGap, _, hDforest, hUfree, hDfree, hparent, _, _,
      hUforest⟩ :=
    M.toy_proposition1124_structure_of_exactF hF hH0 hfull hforests hC hC' hK hell hroot hfactor
  obtain ⟨hquantitative, hhalf⟩ :=
    M.toy_selected_paired_quantitative_of_exactF hF hH0 hforests hC hC' hell hroot hzero
  obtain ⟨bonds, hsubset, hcard, hpartners⟩ :=
    (M.data.layers.toy_pairedCrossBonds_card_iff_exists_subset M.wellFormed.bondOrientation _ _
      _).mp le_rfl
  refine ⟨hsucc, horder, hseparation, hUforest hzero, hDforest, hUfree, hDfree, hcompGap, hparent,
    bonds, hsubset, ?_, ?_, hpartners⟩
  · exact hquantitative.trans_le
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (zero_le_one.trans hC))
  · intro hfour
    exact (hhalf hfour).trans_le (by omega)

end
end Boltzmann.Molecule.LabeledMolecule
