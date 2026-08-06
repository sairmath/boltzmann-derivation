# Boltzmann

Lean 4 formalization project for Yu Deng, Zaher Hani, and Xiao Ma,
*Long time derivation of the Boltzmann equation from hard sphere dynamics*
(arXiv:2408.07818v3).

Status: M0 is in progress. The current Lean declarations are representation
spikes and a reviewed quantifier-skeleton candidate. No current declaration is
advertised as a completed formalization of paper Theorem 1.

The project is mathematically independent of Anderson4D. That repository is
used only as an engineering-workflow reference.

## Build

```sh
lake update
lake build
bash scripts/verify.sh
```

The theorem library must contain no incomplete proofs, project axioms, or
unsafe proof shortcuts. External results used by the paper are represented as
explicit ordinary hypotheses until separately formalized.

## Documentation

- [Blueprint](BLUEPRINT.md)
- [Design and trust boundary](docs/DESIGN.md)
- [Locked paper version](docs/PAPER_VERSION.md)
- [Statement review ledger](docs/STATEMENT_FREEZE.md)
- [Assumptions and external inputs](docs/ASSUMPTIONS.md)
- [Normalization ledger](docs/NORMALIZATION.md)
- [Paper map](docs/PAPER_MAP.md)
- [Paper-to-Lean crosswalk](docs/PAPER_TO_LEAN.md)
- [Progress log](docs/PROGRESS.md)
- [Roadmap](docs/ROADMAP.md)

