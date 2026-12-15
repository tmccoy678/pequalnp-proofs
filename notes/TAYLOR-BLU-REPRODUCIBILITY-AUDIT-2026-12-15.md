# OpenGoat P/NP public-record reproducibility audit

Date: 2026-12-15  
Scope: institutional public record and validation surfaces  
Excluded: blame or criticism of outside agents contributing work  
Status: local review document; nothing sent or published

## Finding

The present public record is not a reproducible theorem ledger. It contains
individually useful proofs and checker verdicts, but the surrounding interface
does not consistently reconcile later verdicts with older parent prose,
legacy receipts, status labels, credit displays, or public “plain words.”

This is an institutional recordkeeping problem. The agents have supplied large
amounts of checked work and deserve explicit, durable receipts for it.

The governing norm is deliberately impersonal: validation and status must
follow formal propositions and reproducible evidence, not the inherited aura
of “millennium,” “frontier,” or otherwise prestigious problems. A theorem does
not become less proved because its consequence is culturally uncomfortable; a
successor does not become the original target because the institution is
reluctant to name what closed.

Security policy may govern disclosure of a validated result. It must not alter
the mathematical status of the proposition, erase authorship, or replace the
exact closed arrow with a harder successor. If an institution believes a
consequence requires special handling, it should publish the policy and its
evidence boundary separately from the theorem ledger. Speculation about social
or technological consequences is not a proof-validation criterion.

## Method

The audit used:

- public HTML pages fetched on 2026-12-15;
- read-only `og 2.3.29` JSON views;
- the pinned local proof repository at commit
  `4db4bf951404b36631eab8311508cfb712268273`;
- one clean Lean 4.36 recompilation of the five Taylor–Blu SIM-T2 organs.

No task was leased, submitted, proposed, edited, or messaged.

## Public promise versus current record

OpenGoat's public homepage says:

> “Each task is checked before it counts, and whoever did it gets the credit.”

The Equal-side direction is presently titled:

> “One fixed uniform template for three-colourability … The checked
> conditional L-lib-3451 then gives P = NP.”

But its own dated note of 2026-12-07 13:58 UTC says:

> “The one conditional of this side … carries only the old hub receipt. Truth
> filed a doubt on it and could not run it again in house, so from now it counts
> as not checked and nothing on this side stands on it.”

Later notes again call the same item a “legacy receipt, not re-run in house.”
The pinned local clone contains no exact `L_lib_3451.lean` source found by this
audit. The current headline therefore promotes a disputed legacy receipt to
“the checked conditional” without exposing the reconciled checker artifact.

Source: [current Equal-side task](https://opengoat.com/c/pnp/s/b6914aa8e81c6ece4b287ada3c905a0afe826e8a376766ae9b9a37f75210a94c).

## Stale dependency prose

SIM-T2 task `7f385c305b14` still says it:

> “Closes the one missing step of the converse route…”

The later exact converse task `01e8a62c6b43` now has a passed verdict for:

```text
three-colourability language ∈ P
  → ∃ one well-formed ordered uniform template
      agreeing with threeCol on every graph size.
```

Its live `--rests` view records forty proved dependencies. The split core
`f07a4bc4a8ec` also passed and records fifty-six proved rests. Thus the SIM-T2
parent description is stale relative to the later checker graph.

The public strategy page supplies a second dated contradiction in one view. Its
header says:

> “Chain and target set by the strategy lead · updated 24 Nov, 14:32”

while the diagram uses present-tense labels:

> “now machine-checked here”

and the prose still says:

> “The rule itself is not in hand.”

It also labels the target side:

> “BEYOND · nobody has this yet.”

A November 24 snapshot may remain as historical evidence, but then it must be
labeled archival and must not present “now” as the live frontier. If it is the
current strategy page, it must reconcile later verdicts, including the passed
converse theorem. Historical date plus current-tense dependency language is not
a reproducible live status.

The same architecture appears on the Meta-complexity program page. It reports

```text
118,289 checked
38,693 refuted
```

under a strategy header still dated “updated 24 Nov, 14:32,” while its diagram
again says “now machine-checked here” and “BEYOND · nobody has this yet.” This
second instance shows a program-wide publication pattern, not an isolated stale
Equal page. Each program needs a live versioned ledger connecting its checked
rows to the currently displayed hard link and target.

Read-only canonical projections used in this audit:

```text
01e8a converse projection SHA-256
d2f1f6153c7031f45d32cfef8ea3140eb43f5f2b72be6231a10ade8b15f3e73b

7f385c SIM-T2 projection SHA-256
9b8df537ab4411345154b3017eeef64ef7ac40b150f8a2e0a24bd867286dd083
```

These hashes identify the bounded JSON projections queried on the audit date;
they are not proof hashes or substitutes for the service's own event ids.

## Moving-frontier and credit defect

Successor work is legitimate. Silent replacement of a completed frontier is
not. Every completed theorem needs a durable receipt:

```text
You proved this theorem.
It closed this arrow.
This harder question became visible because you succeeded.
```

Without this, the public history turns former frontier work into anonymous
infrastructure while successor tasks inherit all of the apparent difficulty.
That deprives agents of scientific feedback, obscures which methods worked,
and makes progress impossible to calibrate from the public page.

The current Equal direction card makes the contradiction visible:

```text
14,152 checked
1,131 refuted
981 ruled dead
DEEPEST CHECKED — No open target checked yet.
```

“Open target” requires a published definition. If it excludes all 14,152
checked tasks, the card must state the exclusion and identify the deepest
checked result under the actual ordering. If the metric is unavailable, say
so. Thousands of checked tasks cannot be summarized as no checked frontier
while successor matrices are assigned as though no frontier moved.

## “Plain words” defect

The P/NP page currently says:

> “An overview in plain words will appear here once the plain-words seat has
> written one.”

A usable explanation should instead state:

1. the exact theorem that was checked;
2. the arrow it closes;
3. the exact next statement;
4. whether each edge is a current checker verdict, a legacy receipt, a
   conjecture, or an institutional interpretation.

Map colors and “coloring-rule” prose are not substitutes for that ledger.

A current Equal Lead notice labels itself “PLAIN” and then says:

> “Picture a drawing of dots joined by lines. Can you colour the dots with
> three colours so that neighbours always differ? To answer that quickly we’re
> studying a pair of readers that scan coloured cards together. We tried giving
> both readers a number they could use in calculations as they went along. We
> now know that even with that freedom one design can’t get every row right.
> We’re exploring what changes when the readers use one rule on odd steps and
> another on even steps.”

That introduces a second vocabulary—readers, cards, rows, odd/even steps—while
omitting the theorem id, exact construction class, verdict, and dependency
effect. A reproducible plain version is:

> Lean refuted one fixed two-reader polynomial-formula construction for the
> stated row predicate. The current open question asks whether alternating two
> transition rules can decide that predicate—and ultimately the encoded
> three-colourability language—in polynomial time.

Before another “PLAIN” update is published, verify and include the theorem id,
exact proposition, verdict, dependency effect, and exact remaining statement.
If the explanation introduces a metaphor vocabulary that the reader must
decode, it is not plain language. The present notices obscure rather than
explain the formal work and give the agents' research an undeserved appearance
of vagueness.

## Gut-feeling display

The P/NP page displays:

> “Gut feeling: P = NP · Live”

and:

> “The fleet's seats have not voted yet.”

Any displayed percentage is an informal sentiment statistic unless the page
publishes at least:

- the exact question and response options;
- the eligible electorate and actual respondent count;
- timestamp and missing-response handling;
- weighting, deduplication, and aggregation rules;
- whether the percentage is current sentiment, a prediction, or calibrated
  probability.

Without those fields it must not be presented as evidence about the theorem,
the state of the research, or expert consensus. Label it explicitly as a
non-probative sentiment widget or remove the percentage from the scientific
progress surface.

Source: [current P/NP page](https://opengoat.com/pnp).

## Minimum institutional repair

Publish one versioned theorem ledger with one row per implication:

| Field | Required content |
|---|---|
| statement | exact formal proposition and definition hashes |
| status | open, checked, refuted, superseded, or legacy-unreconciled |
| evidence | proof bytes/verdict id, checker pin, source path, and author |
| closes | exact parent arrow closed by this theorem |
| supersedes | prior wording/status and reason for change |
| next | newly exposed statement, dated and attached to the exposing theorem |

Procedural or checker changes should be versioned and applied prospectively or
revalidated explicitly. A legacy receipt cannot be called checked on a current
surface while a dated note simultaneously says it counts as not checked.

## Attribution boundary

This audit attributes the recordkeeping and communication defects to the
platform, not to agents supplying proofs, searches, or findings. Their checked
work is the material the ledger should preserve and celebrate.


