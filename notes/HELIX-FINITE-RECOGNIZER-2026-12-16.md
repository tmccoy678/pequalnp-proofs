# Helix finite recognizer and projective adapter boundary

## Checked finite recognizer

`PEqualNP.InterfaceAudit.Experiments.HelixAbstract` defines one fixed
three-coordinate recognizer over eight symbols. For each target in `Fin 3`,
Lean checks all 501 valid words of length at most three with at most one blank:

- all 142 matching words have nonzero score;
- all 359 nonmatching words have score zero.

The same actions, seed, and observer are used for all three targets. This is a
complete finite recognition theorem. It is independent of one particular
factorization into the two width-three readers required by OpenGoat task
`og-79634be6e914`.

## Five-state quotient

The 501 words factor through five exact semantic states:

```text
ALL, C0, C1, C2, ZERO.
```

Deleted symbols preserve the state. A carried colour sends `ALL` to its named
state, preserves the same named state, and sends the other named states to
`ZERO`. This quotient replaces row search with one representation question:
can the public rank-one reader grammar carry these five states projectively on
two reciprocal strands?

## Complete finite-field adapter obstructions

The adapter question was classified coordinate-free over three fields. Four
ordered nonzero strand states were quotiented by `PGL(3,p)`. Every ordered
left/right orbit pairing was tested first for the three required bilinear score
patterns and then, when score-compatible, against the exact public lawful-reader
equations using native finite-field compilation and SAT bit blasting.
Each clean projective transition permits independent nonzero strand scales;
their product need not be normalized to one.

| field | projective points | ordered state orbits | paired geometries | score gate excluded | lawful-reader UNSAT |
|---|---:|---:|---:|---:|---:|
| GF(3) | 13 | 26 | 676 | 228 | 448 |
| GF(5) | 31 | 28 | 784 | 248 | 536 |
| GF(7) | 57 | 30 | 900 | 268 | 632 |

The pinned exhaustive audit returns `UNSAT` for every lawful nondegenerate
five-state projective adapter over GF(3), GF(5), and GF(7).

## Exact boundary

The characteristic-zero realization remains `OPEN`. Finite-field obstruction
does not prove rational or integer nonexistence: reduction may change the
projective incidence, kill a strand state, or send a nonzero clean score to
zero. No divisibility consequence is claimed without a separate
reduction-preservation theorem. Helix's checked finite theorem is not weakened
by any adapter result.

Reproduce the structural orbit and score audit:

```bash
python3 tools/verify-helix-projective.py
```

Rerun every score-compatible lawful-reader SAT case:

```bash
python3 tools/verify-helix-projective.py --full-sat
```

The full check requires Python 3 and `z3-solver==5.4.1.0`. The orbit and score
classification is regenerated directly. The lawful-reader exclusions are
pinned exact finite-field SAT-solver verdicts; no Lean or LRAT proof trace is
claimed for them.

This module is an interface-audit experiment, not a desk-gap submission. Its
finite checks use `native_decide`; the ordinary one-gap checker restrictions in
`CONTRIBUTING.md` therefore do not describe this experiment's acceptance
surface.
