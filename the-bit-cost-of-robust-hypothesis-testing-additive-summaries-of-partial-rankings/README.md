# The Bit Cost of Robust Hypothesis Testing: Additive Summaries of Partial Rankings

Kehan Ma, Ya Liu, Jiefu Li, Yongchao Li, Xianbei Liu, Bo Qu

[Preprint v1](https://fhyxzmkh.github.io/preprints/robust-rankings/) · [PDF](https://fhyxzmkh.github.io/preprints/robust-rankings/robust-rankings-v1.pdf) · [BibTeX](robust-rankings.bib) · [Lean archive](https://fhyxzmkh.github.io/preprints/robust-rankings/robust-rankings-lean.zip) · [LaTeX source](https://fhyxzmkh.github.io/preprints/robust-rankings/robust-rankings-source.zip)

## Abstract

Rank counts can determine the likelihood of every hypothesis and still discard information needed to withstand adversarial replacements. We study a receiver that observes additive summaries of $n$ reports and a fixed rational table of counts. For a fixed finite alphabet and full-support hypotheses at a common total variation distance, we determine the additional bits required to preserve the replacement radius of the full histogram. The leading term is $r\log_2 n$, where $r$ is the least joint rank of pairwise separating scores modulo the table. The lower bound allows the abelian group and the encoder to change with $n$. Integer sums attain it within $O(\log\log n)$ bits. For reports ranking $d$ of $K$ labels, the first reduction from the comparison baseline occurs when the number $s=K-d$ of omitted labels reaches order $K^{3/4}$. For $d\ge\lambda K$ and $s\ge 2K^{3/4}$, the reduction in $r$ is of order $s^4/K^2$. We also characterize the optimal error exponent under a bit constraint and show that saving $h$ directions in the construction range costs order $h/s^2$ in effective variance near the full radius.

## Results and scope

- [Theorem 1, page 4](https://fhyxzmkh.github.io/preprints/robust-rankings/robust-rankings-v1.pdf#page=4). The additional bit cost is measured by the largest number of aggregate values compatible with a fixed free table. A full-radius sequence requires at least $r\log_2 n-O(1)$ bits. Integer sums attain $r\log_2 n+r\log_2\log_2 n+O(1)$. A bounded remainder is possible exactly when the rational and real minima agree.
- [Theorems 5 and 6, pages 7–8](https://fhyxzmkh.github.io/preprints/robust-rankings/robust-rankings-v1.pdf#page=7). A common score space determines the best error exponent for each positive replacement budget. Near the full radius the leading term depends on the pairwise score variances.
- [Theorem 7, pages 9–10](https://fhyxzmkh.github.io/preprints/robust-rankings/robust-rankings-v1.pdf#page=9). Let $s=K-d$ count omitted labels and $D=\binom{K-1}{2}$ denote the comparison baseline. For fixed positive $a<(2/\pi)^{1/4}$ and sufficiently large $K$, $s\le aK^{3/4}$ forces $r=m_*=D$. For fixed $a>(2\pi)^{1/4}$, $s\ge aK^{3/4}$ permits a rational saving of at least one dimension. These statements apply to both global and support-specific rank counts.
- [Theorem 9, page 12](https://fhyxzmkh.github.io/preprints/robust-rankings/robust-rankings-v1.pdf#page=12). For $d\ge\lambda K$ with fixed $\lambda>0$, $s\ge 2K^{3/4}$ and $1\le h\le\lfloor s^4/(2048K^2)\rfloor$, the effective variance penalty is of order $h/s^2$ for sufficiently large $K$.

The bit coefficient is defined for a fixed report model as $n$ grows. The comparisons across $K$ follow this limit. The observation cost concerns the aggregate available to the decoder before it makes a decision. [Corollary 4](https://fhyxzmkh.github.io/preprints/robust-rankings/robust-rankings-v1.pdf#page=6) gives a separate upload bound under single-round perfect privacy.

## Formal verification

[Appendix D](https://fhyxzmkh.github.io/preprints/robust-rankings/robust-rankings-v1.pdf#page=22) and the [declaration index](anc/lean/claims.tsv) connect the paper to Lean. The [recorded checks](anc/lean/preprint-verification.log) include kernel replay of 63 modules and axiom reports for 80 declarations. The three proof notes give complementary arguments for [weighted orders](anc/lean/weighted-orders.pdf), [projected orders](anc/lean/projected-width.pdf) and [finite rank bounds](anc/lean/finite-rank.pdf).

| Result | Lean entry point |
| --- | --- |
| Leading bit bounds | [Lower bound](anc/lean/Theorem.lean#L80) and [integer construction](anc/lean/BitUpper.lean#L283) |
| Finite rank inequalities | [finite_rank_lists](anc/lean/FiniteRank.lean#L36) |
| First saving on actual lists | [first_saving_lists](anc/lean/TopLists.lean#L68) |
| Exact rational correction in several directions | [multi_lists](anc/lean/MultiLists.lean#L36) |
| Finite net and probability budget | [random_net](anc/lean/NetProbability.lean#L33) and [explicit_net_lists](anc/lean/NetConstants.lean#L46) |

For several directions, the formal result takes a sphere net, a bound on the maximum target and a tail estimate for each omitted set and net direction. It proves simultaneous selection and exact rational correction. [Section 7](https://fhyxzmkh.github.io/preprints/robust-rankings/robust-rankings-v1.pdf#page=13) supplies the Gaussian estimates. The paper also gives the bounded-remainder criterion and the error-exponent proofs.

## Reproduction

The [Lean project](anc/lean/) contains the unmodified contents of the published proof archive. With Elan installed, run these commands from the directory containing this guide.

~~~sh
sha256sum -c SHA256SUMS
cd anc/lean
lake update
lake exe cache get
lake build
~~~

The toolchain pins Lean 4.37.0 and the [Lake configuration](anc/lean/lakefile.toml) pins Mathlib. To run the axiom checks and kernel replay, use the following command in PowerShell from the Lean project directory after fetching the dependencies.

~~~powershell
./Verify.ps1 -Replay
~~~

The [build guide](anc/lean/README.md) explains the module dependencies and the use of an existing Mathlib cache.

## 中文导读

名次计数足以计算干净样本的似然，却会丢失同一张票中不同标签的先后关系。论文研究在允许整张票被替换时，聚合端需要额外保留多少比特，才能达到完整直方图的抗替换能力。即使一项整数和可以打包全部票数，其可达到的状态数仍决定了表示成本。

[定理 7](https://fhyxzmkh.github.io/preprints/robust-rankings/robust-rankings-v1.pdf#page=9) 给出首次省维的两侧门槛。两种免费计数表都在遗漏标签数达到 $K^{3/4}$ 量级时开始出现省维空间。[附录 C](https://fhyxzmkh.github.io/preprints/robust-rankings/robust-rankings-v1.pdf#page=21) 给出省维量上界的简短证明。[附录 D](https://fhyxzmkh.github.io/preprints/robust-rankings/robust-rankings-v1.pdf#page=22) 对照正文结论与 Lean 声明。复现时可先核对 [SHA256SUMS](SHA256SUMS)，再按上面的命令编译和重放。

## Citation

~~~bibtex
@misc{ma2027robustrankings,
  title = {The Bit Cost of Robust Hypothesis Testing: Additive Summaries of Partial Rankings},
  author = {Ma, Kehan and Liu, Ya and Li, Jiefu and Li, Yongchao and Liu, Xianbei and Qu, Bo},
  year = {2027},
  month = jan,
  note = {Preprint, version 1},
  url = {https://fhyxzmkh.github.io/preprints/robust-rankings/}
}
~~~
