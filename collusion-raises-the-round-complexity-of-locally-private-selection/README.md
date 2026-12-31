# Collusion Raises the Round Complexity of Locally Private Selection

Kehan Ma, Ya Liu, Jiefu Li, Yongchao Li, Xianbei Liu, Bo Qu

[Preprint v1](https://fhyxzmkh.github.io/preprints/collusion-round-complexity/) · [PDF](https://fhyxzmkh.github.io/preprints/collusion-round-complexity/collusion-round-complexity-v1.pdf) · [BibTeX](https://fhyxzmkh.github.io/preprints/collusion-round-complexity/collusion-round-complexity.bib) · [Supplement ZIP](https://fhyxzmkh.github.io/preprints/collusion-round-complexity/supplement-v1.zip)

## Abstract

A server must keep the best of $R$ candidates in a shortlist of two. Each user answers one question under $\varepsilon$-local differential privacy, and a coalition of users, fixed before questions are assigned, pools its questions and coordinates its replies. Without collusion, linear cost requires $\log^*R+O(1)$ rounds of interaction. We show that collusion changes this count at an exact threshold. For bounded scores whose best mean leads by $\Delta$, the critical ratio of controlled to honest users is $d_1=\Delta\tanh(\varepsilon/2)$. Below $d_1$, linear cost is achievable in $\log^*R+O(1)$ batches. From $d_1$ up to a second threshold, linear cost requires $\log_2\log R+O(1)$ batches even when all assignments stay hidden, and this many suffice with public independent questions. The converse shows that at odds $d_1$ a coalition can make the replies to any channel nearly common across many possible winners, at a cost bounded by a squared shortfall in the odds plus products of coordinate sensitivities. For $\varepsilon=\log4$ and $\Delta=3/4$, the critical fraction of colluding users is $9/29$. Above $d_1$ we also determine how disclosing assignment counts in chosen batches changes the cost. Key steps of the proofs are formalized in Lean 4.

## Results and scope

- [Theorem 1](https://fhyxzmkh.github.io/preprints/collusion-round-complexity/collusion-round-complexity-v1.pdf#page=6) compares the minimum number of batches for a linear budget and fixed error. The threshold is an odds ratio $d_1=\Delta\tanh(\varepsilon/2)$. When $d_1<d_2$, the larger round count starts at equality and applies for $d_1\le b<d_2$.
- [Proposition 2](https://fhyxzmkh.github.io/preprints/collusion-round-complexity/collusion-round-complexity-v1.pdf#page=6) treats odds approaching the threshold. At distance $R^{-a}$ from below with fixed $a>0$, the two-batch sample exponent is $1+\min\{a,1/3\}$.
- [Theorems 3 and 4](https://fhyxzmkh.github.io/preprints/collusion-round-complexity/collusion-round-complexity-v1.pdf#page=7) characterize how the timing of count disclosure affects the sample size strictly between the thresholds, including independent draws in the final batch.
- The coalition is fixed before assignments. Each user replies once. The server may return two names. For general bounded scores the second regime requires $\Delta>(E+1)/(2E+1)$, where $E=e^\varepsilon$. The product Bernoulli model permits smaller gaps. The endpoint $b=d_2$ remains open.

## Reproduction

[Appendix F](https://fhyxzmkh.github.io/preprints/collusion-round-complexity/collusion-round-complexity-v1.pdf#page=34) and the [ancillary guide](anc/README.md) describe the scope of machine checking. The [Lean sources](anc/lean/) verify selected steps, including the nearly common replies lemma. The full asymptotic theorems rely on the paper. Compare the output with the [26 axiom reports](anc/lean/recorded-axioms.txt).

From this directory, run the following with Lean 4.37.0 and Python 3.10 or later.

~~~sh
cd anc/lean
lake update
lake exe cache get
lake env lean CoreProof.lean
lake env lean Protocol.lean
cd ../checks
python -B run.py
python -B endpoint.py
python -B envelope.py
python -B balance.py
python -B window.py
python -B hidden.py
python -B screening.py
~~~

The runner executes six checks. The six additional scripts complete the [finite checks](anc/checks/). See [recorded outputs](anc/checks/recorded-results.txt). The Python checks use only the standard library and require assertions enabled. Verify the downloaded files with `sha256sum -c SHA256SUMS` from the directory containing the manifest.

## Citation

~~~bibtex
@misc{ma2026collusionrounds,
  title = {Collusion Raises the Round Complexity of Locally Private Selection},
  author = {Ma, Kehan and Liu, Ya and Li, Jiefu and Li, Yongchao and Liu, Xianbei and Qu, Bo},
  year = {2026},
  note = {Preprint, version 1},
  url = {https://fhyxzmkh.github.io/preprints/collusion-round-complexity/}
}
~~~
