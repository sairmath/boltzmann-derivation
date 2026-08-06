# Design and trust boundary

## Source authority

The locked v3 paper is the sole mathematical authority for paper-facing
definitions and results. Lean convenience does not justify repairing,
weakening, strengthening, or silently reformulating a paper statement.

## Repository boundary

This directory is an independent Git and Lake project. Anderson4D is a
workflow reference only and is not an import or a source of mathematical
definitions.

## Proof trust

Tracked theorem-library files must contain complete kernel-checked proofs.
Project axioms and unsafe proof shortcuts are forbidden. Results cited but not
proved by the paper enter conditional theorems as explicit ordinary premises.

## Representation policy

Implementation-oriented representations are permitted only with a named,
proved bridge to the paper object. M0 spike modules test representations and
must not be cited as exact paper definitions.

## Import architecture

The abstract cutting library may depend on finite combinatorics, molecule
syntax, operation syntax, and classification syntax. It must not import the
hard-sphere flow, statistical ensemble, physical integral realization, or
analytic estimate modules.

