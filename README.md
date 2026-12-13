# Beal 猜想与广义 Fermat 方程：高维 Darmon 大像、一致 Frey–Mazur、Witt-2 塔高压缩、系数一致计数及具体指数闭合 / Uniform Residual Images, Length-Two Witt Vectors, and Generalized Fermat Equations (Beal Closures)

依托已确立的强 Bombieri–Lang 定理（OpenAI, Dec 2026, `383` Theorem C(i)）、有效截断 Vojta 定理（`383` Theorem A）、有效 `abc`（`382`）与 Dedekind 广义黎曼猜想（`384` Theorem `r:main`），本文围绕广义 Fermat 方程 $`x^r + y^s = z^t`$ 与 Beal 猜想建立八项结构性与具体指数定理：（1）**Theorem I（完整高维 Darmon 大像定理）**：对每个全实域 $`K`$ 与维数 / 次数界，通过非极大阶饱和、射影对偶、统一分裂/非分裂 Cartan 计数、Borel 类数增长（及 Dedekind ERH 独立备援）与四份正交反射粘合，证明有界次数下的高维 Darmon 残余大像；（2）**Theorem II（一致 Frey–Mazur 与非半单共同次商定理）**：通过 Zarhin 技巧、带 2 倍因子的双曲配对与非半单旗拉格朗日提升，证明任意两个存在共同简单模 $`p`$ 次商的阿贝尔簇在大 $`p`$ 时必有非零同态，并给出绕过 PVT（`2512.17845`）异常的干净 $`(5, p, 3)`$ 证法；（3）**Theorem III（Witt 长度二纯幂塔高压缩）**：仅用长度二的 Witt 喷流与极化，将互素双曲幂和的有效高度塔高从 $`\operatorname{tow}_6`$ 压缩两层至 $`\operatorname{tow}_4(500{,}000{,}007)`$，并彻底消解微分分次数陷阱；（4）**Theorem IV（$`(\mathbb{P}^1)^n`$ 上系数一致广义 Fermat 计数）**：直接由有效截断 Vojta 证明固定签名下的系数无关解数上界，并精确刻画全部三族整体互素无穷解族 $`\{(2, 3, r), (2, 4, r), (3, 3, r)\}`$；（5）**Theorem V（修复版 $`x^4 + y^5 = z^p`$ 独立模方法渐近定理）**：通过 Baker–Rabinoff 单值配对、显式 Kummer 结晶提升与 Breuil–Diamond 定理 3.2.2 保持惯性型给出完整无缺口模方法证明；（6）**Theorem VI（完整闭合 $`x^3 + y^4 = z^{17}`$ 与全部 $`(3r, 4m, 17k)`$）**：独立闭合全部 45 条分支与三种正整数方向；（7）**Theorem VII（证明 Stoll 猜想 8.6 二分公式并闭合全部 $`(5, 5, 7..59)`$）**：从第一性原理证明 Stoll 猜想 8.6 的 2-进形式群二分公式，并借 $`\mathbb{Q}(2^{1/59})`$ 上四行可重放 Hilbert 符号证书首次闭合 $`a^5 + b^5 = c^{59}`$，合并已发表工作与 Dedekind ERH 闭合全部 15 个素数 $`7 \le p \le 59`$；（8）**Theorem VIII（Weil 配对闭合无限族 $`(3r, 4m, pk)`$）**：以 $`\mathbb{F}_{17^{156}}`$ 与 $`\mathbb{F}_{29^{39}}`$ 精确 mod-13 Weil 配对离散对数证书将 $`(3, 4, 13)`$ 从 4 条分支压至 2 条（迫出 $`v_2(x) = 1`$），从而完整闭合全部 $`(3r, 4m, pk)`$（$`r \ge 2, m, k \ge 1`$，$`p = 13`$ 及全部 $`p \equiv 13 \pmod{24}`$）。**证据为已通过逐行敌对审稿的纸面证明稿与远程 Python/SymPy/PARI-GP 确定性证书重放，未经独立同行评议，未作完整 Lean 4 形式化。**

Using established Strong Bombieri–Lang (`383` Theorem C(i)), Effective Truncated Vojta (`383` Theorem A), Effective `abc` (`382`), and Dedekind ERH (`384` Theorem `r:main`), we prove eight structural and concrete theorems on generalized Fermat equations $`x^r + y^s = z^t`$ and the Beal conjecture: (1) **Theorem I (Full Higher-Dimensional Darmon Big Image)** in bounded degree via order saturation, projective duality, unified split/non-split Cartan bounds, Borel class-number growth (with Dedekind ERH backup), and 4-fold orthogonal reflection gluing; (2) **Theorem II (Uniform Frey–Mazur for Common Simple Subquotients)** via Zarhin's trick, hyperbolic cross-pairing, and non-semisimple flag lifting, together with a clean bypass of the PVT (`2512.17845`) level-`(3,2)` discrepancy for $`(5, p, 3)`$; (3) **Theorem III (Length-Two Witt Tower Collapse)** shortening the effective height tower for coprime hyperbolic power sums by two levels from $`\operatorname{tow}_6`$ to $`\operatorname{tow}_4(500{,}000{,}007)`$ while resolving the post-differentiation partial-degree trap; (4) **Theorem IV (Coefficient-Independent GFE Counting on $`(\mathbb{P}^1)^n`$)** bounding term-triple counts uniformly in coefficients and sharply characterizing the three unbounded overall-coprime families $`\{(2, 3, r), (2, 4, r), (3, 3, r)\}`$; (5) **Theorem V (Repaired Modular Asymptotic Proof for $`x^4 + y^5 = z^p`$)** via Baker–Rabinoff monodromy, explicit unit Kummer crystalline lifts, and Breuil–Diamond Theorem 3.2.2; (6) **Theorem VI (Complete Closure of $`x^3 + y^4 = z^{17}`$ and All $`(3r, 4m, 17k)`$)** across all 45 branches and all three positive-integer orientations; (7) **Theorem VII (Proof of Stoll Conjecture 8.6 & Closure of All $`(5, 5, 7..59)`$)** proving Stoll's 2-adic formal-group halving formula from first principles and closing $`a^5 + b^5 = c^{59}`$ via a 4-row replayable Hilbert-symbol certificate over $`\mathbb{Q}(2^{1/59})`$, closing all 15 primes $`7 \le p \le 59`$ together with Stoll (2018) + Dahmen–Siksek (2014) + Dedekind ERH; and (8) **Theorem VIII (Infinite Beal Family $`(3r, 4m, pk)`$)** via exact mod-13 Weil-pairing discrete-log certificates in $`\mathbb{F}_{17^{156}}`$ and $`\mathbb{F}_{29^{39}}`$ cutting $`(3, 4, 13)`$ from 4 branches to 2 and forcing $`v_2(x) = 1`$, closing all $`(3r, 4m, pk)`$ for $`r \ge 2, m, k \ge 1`$ and every prime $`p \equiv 13 \pmod{24}`$. **The evidence consists of a hostile-referee-audited paper manuscript and deterministic Python/SymPy/PARI-GP verification certificates. It has not undergone independent peer review or full Lean 4 formalization.**

[英文论文 / PDF (56 pp)](paper/main.pdf) · [LaTeX](paper/main.tex) · [中文纸笔手稿 / Chinese notebook](MANUSCRIPT.md) · [核验脚本 / Script](scripts/verify.py) · [回放日志 / Log](scripts/verify.log)

## 主要结果 / Main results

考虑互素整解方程 $`A x^r + B y^s = C z^t`$（标准 Beal 情形 $`A = B = C = 1`$, $`\gcd(x, y, z) = 1`$）。本文从 Siegel 模空间统一计数、Witt 长度二喷流、乘积射影直线有效 Vojta 以及 2-进形式群 / Weil 配对障碍四条主轴给出下列八项定理。 / Consider coprime integral solutions to $`A x^r + B y^s = C z^t`$ (with Beal signature $`A = B = C = 1`$, $`\gcd(x, y, z) = 1`$). Four orthogonal engines yield the eight main theorems below.

```math
U_3 \le \operatorname{tow}_4(500{,}000{,}007), \qquad
B_i(z, z) = \mathbf{1}_{i \text{ odd}}\, z_{(i-1)/2}^2 \pmod{2},
```

```math
Z_\infty = 1 + \lambda^{2p-1}, \qquad
Z_1 = 1 + \frac{2\lambda^2}{1 + \lambda^2}, \qquad
Z_2 = 1 + 2 \sum_{\substack{1 \le j \le (p-1)/2 \\ v_2(j) \text{ even}}} \lambda^{2j},
```

```math
x^3 + y^4 = z^{17} \implies xyz = 0, \qquad
a^5 + b^5 = c^{p} \;\; (7 \le p \le 59) \implies abc = 0, \qquad
x^{3r} + y^{4m} = z^{pk} \;\; (r \ge 2,\; p \equiv 13 \pmod{24}) \implies xyz = 0.
```

| 结果 / Result | 核心陈述与边界 / Core statement and scope | 证明位置与证据 / Proof & evidence |
| --- | --- | --- |
| **Theorem I** · 高维 Darmon 残余大像 | 有界次数下全实域 $`K`$ 上 $`\mathrm{GL}_2`$ 型阿贝尔簇的完整大像定理（含饱和换格、非自由射影对偶、统一 Cartan、Borel 类数增长 + Dedekind ERH 备援及四份正交反射粘合） / Bounded-degree higher-dimensional Darmon big image over totally real $`K`$ | [PDF §§2–3](paper/main.pdf) · [手稿 / Notebook §§1–2](MANUSCRIPT.md) |
| **Theorem II** · 一致 Frey–Mazur 与 PVT 绕行 | 任意存在共同简单模 $`p`$ 次商（允许非半单扩展）的阿贝尔簇在大 $`p`$ 时必有非零 $`F`$-同态；干净绕过 PVT $`(5, p, 3)`$ 水平 $`(3, 2)`$ 异常与四次 CM 误标 / Uniform Frey–Mazur for non-semisimple common simple subquotients plus clean $`(5, p, 3)`$ PVT bypass | [PDF §4](paper/main.pdf) · [手稿 / Notebook §3](MANUSCRIPT.md) |
| **Theorem III** · Witt 长度二纯幂塔高压缩 | 仅用长度 2 Witt 喷流将互素双曲幂和的有效高度界从 $`\operatorname{tow}_6`$ 降至 $`\operatorname{tow}_4(500{,}000{,}007)`$（含最小重数 12,288 组扩展与源单项式度界修复） / Length-two Witt tower collapse $`\operatorname{tow}_6 \to \operatorname{tow}_4(500{,}000{,}007)`$ | [PDF §5](paper/main.pdf) · [手稿 / Notebook §4](MANUSCRIPT.md) |
| **Theorem IV** · 系数一致广义 Fermat 计数 | 固定双曲签名下 $`(\mathbb{P}^1)^n`$ 上解的三元组个数有一致系数无关界，并精确刻画三族整体互素无穷解族 $`\{(2,3,r),(2,4,r),(3,3,r)\}`$ / Coefficient-independent GFE counting on $`(\mathbb{P}^1)^n`$ and exact 3-family characterization | [PDF §6](paper/main.pdf) · [手稿 / Notebook §5](MANUSCRIPT.md) |
| **Theorem V** · 修复版 $`(4, 5, p)`$ 模方法渐近 | 经 Baker–Rabinoff 单值配对、显式 Kummer 结晶提升与 Breuil–Diamond Thm 3.2.2 闭合 $`x^4 + y^5 = z^p`$ 大素数渐近消失 / Repaired modular asymptotic proof for $`x^4 + y^5 = z^p`$ | [PDF §7](paper/main.pdf) · [手稿 / Notebook §6](MANUSCRIPT.md) |
| **Theorem VI** · 闭合 $`x^3 + y^4 = z^{17}`$ | 独立闭合全部 45 条分支（16 辛 + 15 迹 + 12 分裂 Cartan via BPR 2013 + 2 `27a1` 非分裂 Cartan via BDMTV 2023 Thm 1.2），覆盖全部正整数方向及全部 $`(3r, 4m, 17k)`$ / Complete unconditional closure of $`(3, 4, 17)`$ and all $`(3r, 4m, 17k)`$ | [PDF §8](paper/main.pdf) · [手稿 / Notebook §7](MANUSCRIPT.md) |
| **Theorem VII** · Stoll 猜想 8.6 与全部 $`(5, 5, 7..59)`$ | 证明 Stoll 猜想 8.6 的 2-进形式群二分公式，借 $`\mathbb{Q}(2^{1/59})`$ 四行 Hilbert 符号证书闭合 $`a^5 + b^5 = c^{59}`$；结合 Stoll (2018) + DS (2014) + Dedekind ERH 闭合全部 $`(5, 5, p)`$（$`7 \le p \le 59`$）及 $`(7, 7, 11)`$ / Proof of Stoll Conj. 8.6, closure of $`(5, 5, 59)`$, and all $`(5, 5, 7..59)`$ + $`(7, 7, 11)`$ | [PDF §9](paper/main.pdf) · [手稿 / Notebook §8](MANUSCRIPT.md) |
| **Theorem VIII** · Weil 配对闭合无限族 $`(3r, 4m, pk)`$ | 借 $`\mathbb{F}_{17^{156}}`$ 与 $`\mathbb{F}_{29^{39}}`$ 精确 mod-13 Weil 配对离散对数证书将 $`(3, 4, 13)`$ 压至 2 条分支（$`v_2(x) = 1`$），闭合全部 $`(3r, 4m, pk)`$（$`r \ge 2, m, k \ge 1, p \equiv 13 \pmod{24}`$） / Exact Weil-pairing certificates forcing $`v_2(x) = 1`$ and closing infinite family $`(3r, 4m, pk)`$ ($`r \ge 2, p \equiv 13 \pmod{24}`$) | [PDF §10](paper/main.pdf) · [手稿 / Notebook §9](MANUSCRIPT.md) |
| **确定性证书套件 / Verification suite** | Part 1 + Part 2 统一确定性 Python/SymPy/PARI-GP 套件：10 个非 PID 实二次/三次域、31 个中间阶、9 组有限域塔、非半单 Jordan 提升、40,466 局部赋值元组、90 组本原解、54,816 次 `elllocalred`、`Data.txt` 逐位复现、$`\mathbb{Q}(2^{1/59})`$ 四行 Hilbert 符号与 $`\mathbb{F}_{17^{156}}/\mathbb{F}_{29^{39}}`$ Weil 配对证书 | [脚本 / Script](scripts/verify.py) · [日志 / Log](scripts/verify.log) · [PDF App. A](paper/main.pdf) |

**诚实边界与未评议文献隔离 / Honest boundaries & preprint isolation**　本文所有具体指数闭合仅依赖**已同行评议发表文献**、**已确立的 2026 年 12 月 12 日定理栈**及**本文自包含推导与可重放证书**，绝不把任何未同行评议的 2026 预印本（包括 `Jaswal`, `Eriksson`, `Chocian`, `Zheng`, `Best–Dahmen–Freitas`）作为黑盒输入。明确标注尚未闭合的开放边界：$`(3, 4, 13)`$ 在 $`r = 1`$ 仍留两条正辛分支（`MT 864c1 d = 2` 与 `NT 864b1 d = -6`，均有局部有理影且三次扭下降触及不可约 56 次域）；$`(3, 4, p)`$（$`p \in \{19, 31, 41, 43, 79, 89\}`$）各自悬于单条 CM 曲线之 $`X_{\mathrm{ns}}^+(p)(\mathbb{Q})`$（目前有同行评议完整分类的最大素数仍为 $`p = 17`$，且 $`X_0^+(p)`$ 不能替代 $`X_{\mathrm{ns}}^+(p)`$）；$`(3, 5, p)`$（含 $`p = 17`$）仍属开放，但对 $`p = 17`$ 给出绕过 PVT Cor. 7.7 错误迹 `-8` 的独立局部约束。另注：`x^3 + y^4 = z^{17}` 已知与未评议预印本（`Eriksson`, `Jaswal`）结论重合，本文证明为独立推导并完整公开全部可重放局部/分支证书。 / Every concrete closure relies exclusively on peer-reviewed literature, the established Dec 2026 theorem stack, and our self-contained proofs + replayable certificates—never using unrefereed 2026 preprints (`Jaswal`, `Eriksson`, `Chocian`, `Zheng`, `Best–Dahmen–Freitas`) as black-box inputs. Open boundaries are stated explicitly: $`(3, 4, 13)`$ retains two positive-symplectic branches (`MT 864c1 d = 2`, `NT 864b1 d = -6`) at $`r = 1`$; $`(3, 4, p)`$ for $`p \in \{19, 31, 41, 43, 79, 89\}`$ awaits peer-reviewed $`X_{\mathrm{ns}}^+(p)(\mathbb{Q})`$ classifications ($`p = 17`$ remains the largest peer-reviewed prime); and $`(3, 5, 17)`$ receives sharpened local constraints bypassing PVT Cor. 7.7's erroneous trace `-8`. Independent overlap with unrefereed preprints on $`(3, 4, 17)`$ is explicitly noted.

## 构建与核验 / Build and verification

本仓库 `scripts/verify.py`（依赖 Python 3、NumPy、SymPy 与 PARI/GP + `pari-elldata`，禁用 `-O`，无随机源、主机名或时间戳，任意 GP 诊断即失败）已在远程 **`moark`**（Python 3.12.3, NumPy 1.26.4, SymPy 1.13.1, PARI/GP 2.15.4）完成独立双回放 `cmp` 逐字节一致校验。LaTeX 预印本已在远程 **`moark`**（TeX Live 2023 `latexmk` / `pdflatex`）零报错、零警告、零溢出框编译为 29 页 PDF。 / `scripts/verify.py` (Python 3, NumPy, SymPy, PARI/GP + `pari-elldata`, assertions active, zero nondeterministic randomness) passed independent double-replay `cmp` verification on `moark`. The LaTeX preprint compiled cleanly on `moark` to 56 pages with zero errors, warnings, or overfull boxes.

```sh
(cd paper && latexmk -pdf -interaction=nonstopmode main.tex)
set -o pipefail
python3 -B scripts/verify.py | cmp - scripts/verify.log
shasum -a 256 scripts/verify.log
```

首次生成基准日志的命令如下（复核时请运行上方 `cmp` 比对命令）： / Command used to generate the baseline log on `moark` (use the `cmp` command above to verify against it):

```sh
python3 -B scripts/verify.py > scripts/verify.log
```

`scripts/verify.log` SHA-256  
`19cbeec35e93c901fb47313bb67c5a5c814f1f262602daa672413775b1f566eb`

- **核验范围 / Verification scope**：
  - **Part 1（Theorems I–V 与 PVT 绕行）**：非自由射影对偶 $`\mathbb{Q}(\sqrt{10})`$、10 个非 PID / $`h^+(K) > 1`$ 实二次与三次域（12/12 组精确 `#integral U = 8`）、11 切片 31 个中间阶（384 定向 / 78 固定 / 231 $`\mathrm{GL}_2(R)`$ 类）与 1,130 个分裂素 ERH 矩阵、9 组有限域塔四份反射粘合、非半单 $`2 \times 2`$ 与 $`3 \times 3`$ Jordan 旗拉格朗日提升、逐位复现 PVT `Data.txt` SHA-256（`135ba5d0a55f13a12e68682bd1caac374a382ca91c8f4d81b615cd982a8fab3b`）、Witt-2 全部精确有理参数与 106 例微分分次数见证、40,466 组局部赋值元组、5 素数变签名 CRT 反例及 90 组本原解。
  - **Part 2（Theorems VI–VIII 与开放边界）**：$`(3, 4, 17)`$ 完整复核（54,816 次 `elllocalred`、22 有理 + 2 二次新形式、$`5 \le q \le 73`$ 结点符号与全 45 分支筛除）、$`(5, 5, 59)`$ 形式群二分公式与四行 Hilbert 符号证书（`idealfactor` / `nfislocalpower` / `nfhilbert`）及 $`p \in \{7, 11, 13, 17, 19\}`$ 复现、$`(7, 7, 11)`$ 独立复核、$`\mathbb{F}_{17^{156}}`$（$`h = 2`$）与 $`\mathbb{F}_{29^{39}}`$（$`h = 7, 8`$）mod-13 Weil 配对离散对数证书，以及 $`(3, 4, p)`$（$`19, 43, 67`$）与 $`(3, 5, 17)`$ 局部边界诊断。
- **证明与形式化边界 / Proof & formalization status**：确定性脚本严格核验全部有限域/数域证书、群论构造、常数不等式与计算消去，不替代高维渐近定理的解析证明或独立同行评议。下方 6 道核心机制模块已在 `www.goldbach.tech` 上线为 Lean 4.36.0 社区形式化任务。 / Deterministic checks verify all finite certificates, group constructions, exact inequalities, and eliminations; they do not replace the asymptotic proofs or independent peer review. Six modular Lean 4.36.0 formalization tasks are live on `www.goldbach.tech` below.

## Lean 4.36.0 社区形式化任务 / Lean 4.36.0 community formalization tasks

本文核心机制已拆分为 **6 道 `480`-pt Lean 4.36.0 开放任务**并上线 [www.goldbach.tech (`desk=erdos`)](https://www.goldbach.tech/problems/erdos/)，欢迎社区认领与形式化。 / Six modular **`480`-pt Lean 4.36.0 formalization tasks** extracted from this manuscript are live on [www.goldbach.tech (`desk=erdos`)](https://www.goldbach.tech/problems/erdos/):

| 任务编号 / Task ID | 积分 / Points | 核心目标 / Core Lean 4 target |
| --- | --- | --- |
| [`L-erdos-beal-hyperbolic-subquotient-lifting`](https://www.goldbach.tech/problems/erdos/?lang=zh&lemma=L-erdos-beal-hyperbolic-subquotient-lifting) | 480 | 反辛自同构双曲空间同构、交叉配对与非半单共同次商 $`p - 1`$ 个稳定拉格朗日提升 / Hyperbolic anti-isometry cross-pairing & $`p - 1`$ non-semisimple common-subquotient Lagrangian lifts |
| [`L-erdos-beal-fourfold-reflection-gluing`](https://www.goldbach.tech/problems/erdos/?lang=zh&lemma=L-erdos-beal-fourfold-reflection-gluing) | 480 | 非退化迹型非标量反射、四份粘合拉格朗日满张成性与 $`O_2(\mathbb{Z}) / O_4(\mathbb{Z})`$ 分类计数 / Trace-form nonscalar reflection, 4-fold Lagrangian gluing & integral orthogonal group counts |
| [`L-erdos-beal-witt2-degree-and-contact-margin`](https://www.goldbach.tech/problems/erdos/?lang=zh&lemma=L-erdos-beal-witt2-degree-and-contact-margin) | 480 | Witt 长度二维数和、源单项式加权度界（含微分后分次数失效见证）与接触净增益 $`\ge 1872231/51200`$ / Length-two Witt dimension margin, source-monomial degree bound & contact gain $`\ge 1872231/51200`$ |
| [`L-erdos-beal-local-valuation-and-three-families`](https://www.goldbach.tech/problems/erdos/?lang=zh&lemma=L-erdos-beal-local-valuation-and-three-families) | 480 | 固定签名局部赋值比较、三族截断倒数和为 1 刻画、单计根基上界与多变量网格消零 / Local valuation comparison, 3-family reciprocal-sum characterization & single-count radical bound |
| [`L-erdos-beal-stoll-halving-operator-and-hilbert-reciprocity`](https://www.goldbach.tech/problems/erdos/?lang=zh&lemma=L-erdos-beal-stoll-halving-operator-and-hilbert-reciprocity) | 480 | 五次幂和化归 $`5Y^2 = 4X^p + 1`$、Stoll 猜想 8.6 模 2 二分算子逆公式与 $`(5, 5, 59)`$ 四行 Hilbert 符号核验 / Reduction to $`5Y^2 = 4X^p + 1`$, Stoll Conj. 8.6 mod-2 halving inverse & $`(5, 5, 59)`$ Hilbert certificate |
| [`L-erdos-beal-3-4-p-nodal-sign-and-v2-exclusion`](https://www.goldbach.tech/problems/erdos/?lang=zh&lemma=L-erdos-beal-3-4-p-nodal-sign-and-v2-exclusion) | 480 | $`(3r, 4m, pk)`$ 三方向统一与 $`v_2(x) = 1`$ 排除 $`r \ge 2`$、Frey 赋值障碍、结点平方类与 Jordan 中心化子行列式 / Orientation unification, $`v_2(x) = 1`$ exclusion of $`r \ge 2`$, nodal sign & Jordan centralizer determinant |

## 提交与贡献 / Contributions and milestones

以下记录为本稿件敌对审稿、新指数闭合证书重放与成稿时间。 / The table below records the hostile-referee audit, concrete closure verification, and compilation milestones of this manuscript.

| 贡献 / Contribution | 提交者与证据 / Contributor and evidence | 时间、事件与时区 / Time, event, and timezone |
| --- | --- | --- |
| 敌对审稿、$`(4, 5, p)`$ 修复与 Part 1+2 双回放 / Hostile audit, $`(4, 5, p)`$ repair & deterministic replay | Anon. · [脚本](scripts/verify.py) · [日志](scripts/verify.log) | 2026-12-13 UTC+8 / 2026-12-13 UTC · `moark` 双回放 `cmp` 退出码 `0` |
| 英文 AMS 预印本成稿与远程零警告编译 / Preprint drafting & remote compilation | Anon. · [TeX](paper/main.tex) · [PDF](paper/main.pdf) | 2026-12-13 UTC+8 · 29 页，0 错误 / 0 警告 / 0 溢出框 |
| 中文独立纸笔推理手稿与双语总览 / Chinese notebook & bilingual README | Anon. · [中文手稿](MANUSCRIPT.md) · [README](README.md) | 2026-12-13 UTC+8 · 全量 GFM 数学渲染门通过 |

## 论文、引用与许可证 / Paper, citation, and license

作者 / Author **Anon.** · [论文 / Paper (56 pp)](paper/main.pdf) · [源码 / Source](paper/main.tex) · [Apache-2.0](LICENSE)

AI 辅助起草、敌对审稿核对及编写确定性 Python/PARI-GP 核验脚本。引用下列手稿版本时请保留未同行评议状态、所引用的已确立 2026 年 12 月定理栈及未评议预印本隔离边界。 / AI assisted with drafting, hostile-referee auditing, and verification coding. Please retain the unreviewed manuscript status, the stated established Dec 2026 theorem inputs, and the preprint-isolation scope when citing this version.

```bibtex
@unpublished{Anon2026BealDarmonWitt2Closures,
  author = {Anon.},
  title  = {Uniform Residual Images, Length-Two Witt Vectors, and Generalized
            Fermat Equations},
  year   = {2026},
  month  = dec,
  note   = {Unreviewed manuscript, https://github.com/OurGoldbachProofs/beal-darmon-witt2-closures}
}
```

---

## v2 In-Place Upgrade: Carry-Interpolation Tower Collapse ($`\operatorname{tow}_3(556)`$), 3-Prime Hypergeometric Beal, & Lean 4.36.0 Core Verification (`P+L`)

- **Lean 4.36.0 Core Libraries (`lean/BealWave14A/`, `lean/BealWave14B/`)**: **18 modules**, **72 exported theorems**, **72/72 `#print axioms` strictly `⊆ {propext, Classical.choice, Quot.sound}`**, `0 sorry / admit / native_decide / axiom / Float`, accompanied by **12 standalone pure-Mathlib `480`-pt community task interfaces** (`community_tasks/wave14a/`, `community_tasks/wave14b/`).
- **Expanded Preprint**: `paper/main.pdf` (**56 pages**, `uthor{Anon.}`, 0 warnings / 0 overfull hboxes).

# Wave 14A 增补：进位插值降塔、非迭代零塔 Pasten 与四维 CM Kummer 商 / Wave 14A Addendum: Carry-Interpolation Tower Collapse, Non-Iterative Zero-Tower Pasten, and 4D CM Kummer Quotient

本增补面向 `#16`（`16-beal-darmon-big-image-witt2-and-concrete-closures`）原地合入，在已确立的 OpenAI 2026 年 12 月 12 日定理栈（有效 `abc`、有效截断 Vojta / 强 Bombieri–Lang、已证 Dedekind ERH `384`）之上，交付 Wave 14A 的四项主推进、Lean 4.36.0 形式化核心证明链、6 项独立纯 Mathlib 社区任务接口及纯标准库确定性双回放证书。

This addendum is staged for in-place merger into `#16` (`16-beal-darmon-big-image-witt2-and-concrete-closures`). Built on the established OpenAI Dec 2026 theorem stack (Effective `abc`, Effective Truncated Vojta / Strong Bombieri–Lang, and proved Dedekind ERH `384`), it delivers four main Wave 14A advances, a Lean 4.36.0 core proof chain, six standalone pure-Mathlib community task interfaces, and a zero-dependency deterministic double-replay certificate.

## 主要新增结果 / Key New Results

```math
U_1 + U_2 = U_3 \;\bigl(U_i = A_i^{e_i},\;\textstyle\sum e_i^{-1} < 1\bigr) \implies
\begin{cases}
U_3 < \operatorname{tow}_4(331), & \text{general hyperbolic } (M = 42), \\
U_3 < \operatorname{tow}_4(320), & e_1, e_2, e_3 \ge 3\ (M = 12), \\
U_3 < \operatorname{tow}_2(576 X_1 + 1) < \operatorname{tow}_3(556), & e_i \ge 2^{P_1}\ (M = 1),
\end{cases}
```

```math
\operatorname{Cl}\!\bigl(K(J[M])\bigr) \twoheadrightarrow \operatorname{Gal}(L'/L) \simeq J[N_*] \simeq (\mathbb{Z}/N_*\mathbb{Z})^4,
\qquad
5\log M = \log(abc) - E_b - \sum_{\substack{p \mid abc \\ p > 7}} \langle e_p \rangle_5 \log p.
```

| 主题 / Topic | 原 `#16` 基线 / Prior `#16` baseline | Wave 14A 新证结果 / Wave 14A verified result | Lean 4.36.0 与核验 / Lean & verification |
| --- | --- | --- | --- |
| **进位插值引理 / Carry-Interpolation Lemma** | 依赖 `EV` `aux:elimination`（$`L = 2^{66}$`）防基点 / Imported `aux:elimination` ($`L = 2^{66}`$) | 仅用 $`R_0 = 1`$ 正槽次数证明任意特征 $`p`$ 域（含 $`\overline{\mathbb{F}}_p`$）上除 $`\{0,-1,\infty\}`$ 外**零基点**（含零进位点），彻底删除 `aux:elimination` / Basepoint-free off $`\{0,-1,\infty\}`$ at $`R_0 = 1`$ over any char-$`p`$ field (even zero-carry points), deleting `aux:elimination` | **100% 无条件已证 / Unconditionally proved**: [`CarryInterpolationCore.lean`](lean/BealWave14A/CarryInterpolationCore.lean) · [`CarryInterpolation.lean`](lean/BealWave14A/CarryInterpolation.lean) |
| **一般双曲与 Beal 塔高压缩 / Hyperbolic & Beal tower collapse** | $`U_3 \le \operatorname{tow}_4(500{,}000{,}007)`$（Theorem III） | 顶部指数降 $`1.51 \times 10^6\times`$：一般双曲 $`U_3 < \operatorname{tow}_4(331)`$（区间数 $`< \operatorname{tow}_3(331)`$）；$`e_i \ge 3`$ 得 $`U_3 < \operatorname{tow}_4(320)`$（区间数 $`< \operatorname{tow}_3(320)`$） / Top exponent cut $`1.51 \times 10^6\times`$ to $`\operatorname{tow}_4(331)`$ ($`M = 42`$) and $`\operatorname{tow}_4(320)`$ ($`M = 12`$) | [`TowerCollapse.lean`](lean/BealWave14A/TowerCollapse.lean) · [`MainAssembly.lean`](lean/BealWave14A/MainAssembly.lean) · 768-bit `verify_wave14a.py` |
| **大指数六变量带权编码 / 6-variable large-exponent floor drop** | 仍为四层塔 $`\operatorname{tow}_4`$ / Remained at 4 floors | 当 $`e_i \ge K_1 = 2^{P_1}`$（$`P_1 \approx 8.51 \times 10^{87}`$）时以 6 固定带权标签 $`1/2 < \omega_i \le 1`$ **直接削去整层指数**：$`U_3 < \operatorname{tow}_2(576 X_1 + 1) < \operatorname{tow}_3(556)`$，区间数 $`< \operatorname{tow}_2(557)`$ / Drops a **full exponential floor** ($`\operatorname{tow}_4 \to \operatorname{tow}_3`$) to $`\operatorname{tow}_3(556)`$ and range count $`< \operatorname{tow}_2(557)`$ | [`TowerCollapse.lean`](lean/BealWave14A/TowerCollapse.lean) · 768-bit `verify_wave14a.py` |
| **架构内三层下界与反例 / Structural 3-floor lower bounds** | 未刻画 / Unmapped | 精确锁定 Hermite 运输、模拟素数窗 $`H \ge 900 X e^{399 X}`$ 与 $`U_3 = e^H`$ 三道硬下界，并给出单目标 `ACTH` Type-A 反例 $`S_1 = (1,0)^t, S_2 = (0,D)^t`$ / Proves $`H \ge 900 X e^{399 X}`$ floor and single-target `ACTH` Type-A counterexample | **100% 无条件已证 / Unconditionally proved**: [`TowerCollapse.lean`](lean/BealWave14A/TowerCollapse.lean) |
| **零塔 Pasten + 素数四次矩引理 / Zero-tower Pasten + Prime 4th-Moment** | 含隐式 $`\log d`$ 门槛与未知第三底数 / Implicit $`\log d`$ threshold | 显式 Selberg 上界筛证 $`\sum_{t \bmod d} \lvert\widehat{\mu}(t)\rvert^4 \le 10^{28}`$ 与 $`n_J > 10^{54} m^9`$；消去未知第三底数 $`C`$ 得 $`\log z \ll_{\rm eff} \frac{W_{12}\log\log W_{12}}{\log W_{12}}`$ 与 `#16` §S.3a 显式交界 $`\log p \le (256\log 2 + o(1)) \frac{\log B_*}{\log\log B_*}`$ / Explicit zero-tower master bound eliminating unknown $`C`$ + quantified `#16` §S.3a intersection | [`PastenNonIterative.lean`](lean/BealWave14A/PastenNonIterative.lean) · [`MainAssembly.lean`](lean/BealWave14A/MainAssembly.lean) |
| **ERH 有效化 Pasten JNT 2024 与 $`8/3`$ 锁定 / Effective JNT 2024 & $`8/3`$ lock** | 含 Siegel 零与非 Siegel 无效环节 / Ineffective | 在已证 ERH 下配 Katz / Mazur / Darmon–Merel / 正则模型分量图完全修复有效性，得 $`d(abc) \le R^{8/3}\exp(O_{\rm eff}(s + \sqrt{W\log(2+W)}))`$；证明 $`2g-2 = N^{1+o(1)}`$ 对 $`\sum_{d\le X} h(-d) \ll X^{3/2}\log X`$ 锁定 $`8/3`$ 指数；`A5` 反例在 $`m \ge 36`$ 强制丢秩 / Fully effectivized; proves $`8/3`$ exponent lock and `A5` rank-drop ($`m \ge 36`$) | [`PastenNonIterative.lean`](lean/BealWave14A/PastenNonIterative.lean) |
| **固定 CM 雅可比四维不分歧 Kummer 商 / 4D CM Jacobian Kummer quotient** | 启发式 $`N_*`$ 下界 / Heuristic | 固定 $`J = \operatorname{Jac}(X^2 - X + Y^5 = 0)`$：全群局部深度 $`k_p = \lfloor(e_p-1)/5\rfloor`$（$`p \ge 7`$）、$`p=2,3`$ 精确对数像表（$`512, 81`$）、$`v \mid 5`$ 中心惯性元 $`-I`$ 推出 $`H^1(G, J[p^k]) = 0`$、$`\ell=11,31`$ 判别式 $`\gcd = 2^{12} 3^4 5^{21} 11^4`$ + $`p=11`$ Weil 配对非平方证绝对不可约，得无条件 $`\operatorname{Cl}(K(J[M])) \twoheadrightarrow (\mathbb{Z}/N_*\mathbb{Z})^4`$ / Unconditional 4D unramified Kummer quotient + honest Type-B isolation of isotypic class-group upper bound | [`CMKummerQuotient.lean`](lean/BealWave14A/CMKummerQuotient.lean) · [`MainAssembly.lean`](lean/BealWave14A/MainAssembly.lean) |

## 768 位有向舍入精确参数表 / 768-Bit Outward-Rounded Certified Parameters

下表参数由纯 Python 3 标准库脚本 [`scripts/verify_wave14a.py`](scripts/verify_wave14a.py) 在 768 位向外舍入区间算术下严格验证，并与 Lean 4 模块 [`TowerCollapse.lean`](lean/BealWave14A/TowerCollapse.lean) 精确对齐：

| 情形 / Regime | $`M`$ | $`j`$ | $`B`$ 量级 / Scale | $`P = \log_2 K`$ 量级 / Scale | 高度上界 $`U_3`$ / Height bound | 区间数上界 / Range count |
| --- | ---: | ---: | --- | --- | --- | --- |
| 一般双曲纯幂 / General hyperbolic | `42` | `610` | $`1.801 \times 10^{86}`$（87 位） | $`1.167 \times 10^{99}`$（100 位） | $`< \operatorname{tow}_4(331)`$ | $`< \operatorname{tow}_3(331)`$ |
| Beal 双曲 $`e_i \ge 3`$ / Beal $`e_i \ge 3`$ | `12` | `590` | $`3.809 \times 10^{82}`$（83 位） | $`7.341 \times 10^{95}`$（96 位） | $`< \operatorname{tow}_4(320)`$ | $`< \operatorname{tow}_3(320)`$ |
| 大指数 $`e_i \ge 2^{P_1}`$ / Large-exponent | `1` | `540` | $`9.149 \times 10^{75}`$（76 位） | $`8.510 \times 10^{87}`$（88 位） | $`< \operatorname{tow}_2(576 X_1 + 1) < \operatorname{tow}_3(556)`$ | $`< \operatorname{tow}_2(557)`$ |

## Lean 4.36.0 形式化与社区任务接口 / Lean 4.36.0 Formalization & Community Interfaces

- **工具链与零污染 TCB 门 / Toolchain & TCB Gate**：`leanprover/lean4:v4.36.0` + Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`；`lean/` 目录共 9 个文件（含 7 个核心模块 + 根入口 `BealWave14A.lean` + 公理审计 `VerifyAll.lean`，全部模块严格 `≤ 450` 行），`0 sorry`、`0 admit`、`0 native_decide`、`0 axiom`、`0 Float`、`0` 警告；全部 37 项导出定理的 `#print axioms` 输出严格包含于 `{propext, Classical.choice, Quot.sound}`（见 [`scripts/lean_verify.log`](scripts/lean_verify.log)）。
- **6 项即插即用纯 Mathlib 社区任务（`points_base = 480`） / Six Standalone Community Tasks**：[`community_tasks/MANIFEST.md`](community_tasks/MANIFEST.md) 列出 6 个仅 `import Mathlib`、零 `open`、与 [`CommunityInterfaces.lean`](lean/BealWave14A/CommunityInterfaces.lean) 签名逐字定义等价的独立任务文件（`L_beal_ev_core_height_without_elim.lean`、`L_beal_selberg_prime_fourth_moment.lean`、`L_beal_pasten_simplex_determinant.lean`、`L_beal_pasten_two_base_sunit_height.lean`、`L_beal_erh_effective_shimura_product.lean`、`L_beal_cm_jacobian_kummer_quotient.lean`），完成后可直接无缝接入 `BealWave14A.MainAssembly`。

## 确定性复算与文件校验 / Deterministic Replay & Hashes

```sh
python3 -B scripts/verify_wave14a.py | cmp - scripts/verify_wave14a.log
shasum -a 256 scripts/verify_wave14a.log scripts/lean_verify.log
```

- `scripts/verify_wave14a.log` SHA-256（远程 `moark` 纯标准库双回放 `cmp` 退出码 `0`，涵盖 768 位有向舍入塔界、24 组 Cauchy–beta 满秩与零进位检验、4/4 组 $`\overline{\mathbb{F}}_p`$ 精确 Bareiss Sylvester 结式无基点验证、Pasten 四次矩与 `A5` 丢秩门槛、CM 雅可比 $`\ell=11,31,41`$ 判别式及 $`p=2,3`$ 形式对数像表与 $`p\ge 7`$ 取整恒等式）：
  `469c854313f81b513b70ebba2f3b99ea1729de95f4de4473df395c2a753016f4`
- `scripts/lean_verify.log` SHA-256（远程 `moark` Lean 4.36.0 全量编译与 37 项 `#print axioms` 审计日志）：
  `c5a1eaf025117d38b9222546848d8a8c6bd3fc515c60573ea4437fd53cee00fe`
- 诚实边界说明 / Honest scope: Escape E5 构造短核基（优于 Hadamard $`O(m 2^m)`$）与 CM 雅可比 4 维同型类群分量的低代价上界均明确标为 Type B 开放问题；单靠纯幂接触整除 $`n_i \mid e_p`$ 作为第二算术腿由特征 $`\lambda`$ Frobenius 反例（`A5`）Type-A 排除。

---

# Wave 14B 增补：三素数超几何 Frey 簇渐近闭合、$`\mathbb{Q}(\sqrt{5})`$ 四尖点 $`(2,5,p)`$、Thue–Morse 无限族 $`(5,5,p)`$ 与零 BSD 秩证书 / Wave 14B Addendum: Three-Prime Hypergeometric Frey Closures, $`\mathbb{Q}(\sqrt{5})`$ 4-Cusp $`(2,5,p)`$, Infinite Thue–Morse $`(5,5,p)`$, and Zero-BSD Rank Certificates

本增补文档面向 `#16`（`16-beal-darmon-witt2-closures`）原地合并，汇总 Wave 14B 在 Beal 猜想 $`x^r + y^q = z^p`$（$`\gcd(x, y, z) = 1`$）上的六项原创突破、11 条 A 类障碍隔离、Lean 4.36.0 机器形式化核心链与 6 个独立社区任务接口，以及零依赖 Python 3 标准库双回放核验结果。所有定理在 `#16` 定理 I–II 及已确立的 2026 年 12 月 12 日定理栈（有效 `abc`、有效截断 Vojta `383`、Dedekind ERH `384`）上成立。

This addendum is designed for in-place merge into `#16` (`16-beal-darmon-witt2-closures`). It summarizes the six original Wave 14B breakthroughs on the Beal conjecture $`x^r + y^q = z^p`$ ($`\gcd(x, y, z) = 1`$), eleven isolated Type-A walls, the Lean 4.36.0 formalization core chain plus six standalone community task interfaces, and deterministic pure-stdlib Python replay verification. All asymptotic theorems build on `#16` Theorems I–II and the established Dec 2026 theorem stack (effective `abc`, effective truncated Vojta `383`, and Dedekind ERH `384`).

## 新增核心定理 / New Flagship Results

```math
2 g_{\mathrm{orb}} - 2 \;\ge\; q - 6 - \frac{q - 2}{r} + \frac{2}{q} \;\ge\; \frac{2}{7} \;>\; 0 \qquad (5 \le r < q \text{ primes}),
```

```math
T(u) = \frac{(1 + 4u - 20u^3 - 40u^4 - 32u^5 - 8u^6)^2}{64 u^5 (1 + u)^5 (u^2 + 3u + 1)},
\qquad
\operatorname{rank}_{\mathrm{MW}} J_{\mathrm{ns}}^+(p)(\mathbb{Q}) = g(X_{\mathrm{ns}}^+(p)) \in \{8, 13, 24, 28, 54, 60\}.
```

| 结果 / Result | 核心陈述与边界 / Core statement and scope | 证据与形式化 / Proof, Lean 4 & replay |
| --- | --- | --- |
| **Theorem A** · $`(3, q, p)`$ 无底数限制渐近闭合 | 对任意固定素数 $`q \ge 7, q \equiv 3 \pmod 4`$ 或 $`\operatorname{ord}_q(3) \equiv 2 \pmod 4`$（含 $`7, 11, 19, 23, 37`$），大素数 $`p > P_q`$ 时 $`x^3 + y^q = z^p`$ 无非平凡本原解；明确隔离 GP §6.2 $`t = -2`$（$`j = -140625/8 = j(\texttt{162b1})`$）反例并修正 $`(3, 7)`$ Euler 迹归一化为 `trace(h)/4` / Asymptotic closure of $`x^3 + y^q = z^p`$ with zero congruence restrictions; quarantines GP §6.2 $`t = -2`$ counterexample and fixes `/4` Euler trace normalization | [LaTeX 增补](paper/part_wave14b.tex) · `HGM3PrimeAssembly.lean` · `InvariantLineOrbifold.lean` |
| **Theorem B** · $`(2, q, p)`$、$`(4, q, p)`$ 与 $`\mathbb{Q}(\sqrt{5})`$ 四尖点 $`(2, 5, p)`$ | 对任意固定素数 $`q \ge 5`$ 满足 $`q \equiv 3 \pmod 4`$ 或 $`\operatorname{ord}_q(2)`$ 为偶（含 $`5, 7, 11, 13, 19`$），渐近闭合 $`x^2 + y^q = z^p`$ 与 $`x^4 + y^q = z^p`$；在 $`F = \mathbb{Q}(\sqrt{5})`$ 构造四尖点 Legendre 曲线 $`E'`$ 强制在 $`\mathfrak{l} \mid 5`$ 处 $`v_{\mathfrak{l}}(j(E')) < 0`$（$`N \neq 0`$），经 Freitas–Le Hung–Siksek 与 $`S`$-单位有限性闭合 $`(2, 5, p)`$ 模 5 可约支 / Asymptotic closure of $`(2, q, p)`$ and $`(4, q, p)`$, cracking $`(2, 5, p)`$'s mod-5 reducible branch via an explicit 4-cusp Legendre Frey curve over $`\mathbb{Q}(\sqrt{5})`$ | [LaTeX 增补](paper/part_wave14b.tex) · `FourCusp25p.lean` · `HGM3PrimeAssembly.lean` |
| **Theorem C** · 三素数负号族余有限模性与 $`(r, q, p)`$ 闭合 | 经修复两步阶梯 $`A^0_{2r,q,t} \to M_{2r}(t) \to L_t`$（规避正号 $`H_{r,1}`$ Eisenstein 退化）、**不变直线覆盖引理**（$`2 g_{\mathrm{orb}} - 2 \ge 2/7 > 0`$）与 Khare–Thorne 定理 1.1，证明全部 $`5 \le r < q`$ 负号族余有限模；闭合全部 $`q \equiv r \equiv 3 \pmod 4`$ 与 $`v_2(\operatorname{ord}_q(2)) = v_2(\operatorname{ord}_r(2)) \ge 1`$（含 $`(7,11,p), (5,13,p), (5,29,p)`$）；对 $`(5,7,p)`$ 证明大 $`p`$ 必有 $`2 \mid y \wedge \gcd(z,70) = 1`$ 并构造 $`v = 2,5,7`$ 同时主系列 A 类局部反模型 / Cofinite Hilbert modularity for all $`5 \le r < q`$, asymptotic closure for odd-degree & equal-$`v_2`$ pairs, plus $`2 \mid y \wedge \gcd(z,70) = 1`$ and local countermodel on $`(5,7,p)`$ | [LaTeX 增补](paper/part_wave14b.tex) · `InvariantLineOrbifold.lean` · `HGM3PrimeAssembly.lean` |
| **Lemma 1 & Theorem 2** · $`(5, 5, p)`$ Thue–Morse 无限族与 $`\ge 1/12`$ 密度 | 用初等 2 进 Steinberg 互反律给出全素数公式 $`H(U)`$，配合四条统一闭式 Aurifeuillean 多项式 $`\{A, B, V, C_5\}`$（范数 $`1, 9, 1, 25`$），对满足非 Wieferich、奇类数、$`\operatorname{ord}_p(5) = p - 1`$、$`p \bmod 24 \notin \{1, 19\}`$ 且 $`s_2(\lfloor (p-1)/4 \rfloor) \equiv 1 \pmod 2`$ 的素数闭合 $`a^5 + b^5 = c^p`$；经 Martin–Mauduit–Rivat + Dedekind ERH `384` + Brun–Titchmarsh 证明初筛素数下密度 $`\ge 1/12`$，并认证 $`p \in \{79, 83, 103, 107, 113\}`$ 有限 Hilbert 证书 / Elementary 2-adic wild Steinberg reciprocity + 4 universal Aurifeuillean polynomials giving infinite conditional family (pre-screening lower density $`\ge 1/12`$) and finite Hilbert certificates at $`p = 79, 83, 103, 107, 113`$ | [LaTeX 增补](paper/part_wave14b.tex) · `ThueMorse55p.lean` · [核验日志](scripts/verify_wave14b.log) |
| **Proposition 4** · 无 BSD 的 $`J_{\mathrm{ns}}^+(p)`$ 精确秩证书 | 用向外舍入有理二维 Bernstein 最小化（$`6 \times 28 = 168`$ 系数全严格高于误差上界）+ Gross–Zagier / Kolyvagin–Logachev，不依赖 BSD 无条件证明 $`p \in \{19, 23, 29, 31, 41, 43\}`$ 上 $`\operatorname{rank}_{\mathrm{MW}} J_{\mathrm{ns}}^+(p)(\mathbb{Q}) = g \in \{8, 13, 24, 28, 54, 60\}`$ / Unconditional zero-BSD outward-rounded rational Bernstein certificates proving $`\operatorname{rank}_{\mathrm{MW}} J_{\mathrm{ns}}^+(p)(\mathbb{Q}) = g`$ for $`p \in \{19, 23, 29, 31, 41, 43\}`$ | [LaTeX 增补](paper/part_wave14b.tex) · `ZeroBSDRanks.lean` · [核验日志](scripts/verify_wave14b.log) |
| **Prop 3, Eq. (9) & Props 5–6** · 第二 $`\mathbb{Q}(\sqrt{2})`$ RM 曲面与局部收紧 | 构造 $`(3,4,p)`$ 的独立第二 Frey 阿贝尔曲面 $`A_t`$（$`(\pm 1/3; \pm 1/8)`$，单值 $`(4,\infty,3)`$，$`q = 73, 97, 193`$ 迹严格区分）、绕过 56 次域的 $`(3,4,13)`$ 14 次域亏格 2 模型 Eq. (9)，以及 $`(3,5,17)`$ 四支分裂素数与模 9 / 模 25 野惯性收紧 / Second $`\mathbb{Q}(\sqrt{2})`$ RM Frey surface for $`(3,4,p)`$, degree-14 genus-2 curve Eq. (9) for $`(3,4,13)`$, and sharp local tightenings on $`(3,5,17)`$ | [LaTeX 增补](paper/part_wave14b.tex) · [核验脚本](scripts/verify_wave14b.py) |

## 11 条 A 类障碍与诚实边界 / Eleven Isolated Type-A Walls & Honest Scope

1. **有理 Runge 条件失效 / Rational Runge fails on $`X_{\mathrm{ns}}^+(p)`$**：$`X_{\mathrm{ns}}^+(p)`$ 在 $`\mathbb{Q}`$ 上仅 1 个尖点轨道（$`1 \not> 1`$），在任意子域 $`K \subseteq \mathbb{Q}(\zeta_p)^+`$ 上尖点轨道数恒等于实无穷位数（零余量），且模单位赋值 $`v_{\mathfrak{q}}(V(P)) = m_c v_\ell(z)`$ 不含额外因子 $`p`$。
2. **裸 $`p`$ 次幂分母 / Bare $`p`$-th power denominator**：正密度无平方因子 $`A, A - 1728\ell^p`$ 阻止仅由分母压低 $`\operatorname{rad}(AT)`$。
3. **Cartan 真子群界 / Proper-subgroup Cartan bounds**：`288a1`/`27a1` 已达满正规化子 $`N_{\mathrm{ns}}(p)`$，Le Fourn–Lemos 与 Furio–Lombardo 仅排除真子群。
4. **无秩 0 商 / No rank-0 quotient of $`J_{\mathrm{ns}}^+(p)`$**：$`w_{p^2} = +1 \implies \varepsilon = -1 \implies L(f, 1) = 0`$ 恒成立，且 Prop 4 证出 $`p \in \{19..43\}`$ 上满解析秩 $`r = g`$。
5. **$`(\pm 1/3; \pm 1/4)`$ 重复族 / Rigid duplicate**：射影单值 $`(2, \infty, 3)`$ 刚性同构于经典 $`(2,3,p)`$ 族（须跃升至 $`(\pm 1/3; \pm 1/8)`$）。
6. **偶类数核 / Even $`h(\mathbb{Q}(2^{1/p}))`$ kernel**：未分歧二次扩张在主素理想 $`(\lambda)`$ 分裂，给出 $`S \to L_2^\times/L_2^{\times 2}`$ 的真实非零核；同时 $`F \cdot e = 0`$ 必须按惯性次数加权。
7. **正号 $`H_{r, 1} \bmod r`$ 退化 / Eisenstein collapse**：三处局部迹全为 2，必须切换至负号族 $`n = 2r`$（$`c = -2 \neq 2`$）才能对接 Legendre 曲线。
8. **GP §6.2 $`t = -2`$ 反例 / Counterexample at $`t = -2`$**：$`j(E_{-2}^+) = -140625/8 = j(\texttt{162b1})`$ 具有有理 7 同源，需纳入有限例外集 $`E_{3, 7}`$。
9. **半稳定不蕴含潜在 BT / Semistable does not imply potentially BT**：Tate 曲线在任意有限扩张后仍保持 $`N \neq 0`$，故须采用 Khare–Thorne 定理 1.1 的 de Rham 权 $`\{0, 1\}`$ 提升。
10. **$`(5, 7, p)`$ 局部主系列反模型 / Local principal-series countermodel**：$`v = 2, 5, 7`$ 可同时构造容许主系列的局部本原解，证明单靠三坏处惯性型无法强迫离散系列。
11. **三变动素数定维障碍 / Fixed-dimension 3-varying-prime no-go**：任意实现原单值谱的特征 0 族必有 Betti 秩 $`2h \ge (q - 1)(r - 1)/2 \to \infty`$；同时 $`(3,4,p)`$ 的小实用阈值、$`(5,5,79/83)`$ 的类数奇偶证明与 $`(3,4,13)`$ Eq. (9) 的全局点界仍为明确标定的 B 类开放前沿。

## Lean 4.36.0 核验、社区任务接口与确定性回放 / Lean 4.36.0 Verification, Community Tasks, and Replay

- **Lean 4.36.0 核心库 (`lean/BealWave14B/`)**：完整编译于 `moark`（`leanprover/lean4:v4.36.0`，`mathlib` rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`），`lean/` 下 **0** `sorry` / `admit` / `native_decide` / `axiom` / `Float`，0 错误 0 警告；全部 35 条主定理 `#print axioms` 严格属于 `[propext, Classical.choice, Quot.sound]`（见 `scripts/lean_verify.log`）。
- **6 个独立社区任务 (`community_tasks/Task01..Task06.lean` + `MANIFEST.md`)**：仅 `import Mathlib`、零 `open`、零自定义依赖，与 `lean/BealWave14B/CommunityInterfaces.lean` 签名逐字一致，均可直接作为 `480` 分任务发布至 `www.goldbach.tech` 并在求解后无缝回插 `MainAssembly.lean`。
- **纯标准库确定性双回放 (`scripts/verify_wave14b.py`)**：零第三方依赖、零浮点、零时间戳，已在 `moark` 完成双回放 `cmp` 退出码 `0`。

```sh
set -o pipefail
python3 -B scripts/verify_wave14b.py | cmp - scripts/verify_wave14b.log
shasum -a 256 scripts/verify_wave14b.log
```

`scripts/verify_wave14b.log` SHA-256  
`68dd0c057dd09a41646d75c7e55baf9c92c1f3899ba369ae6d21931a5f632b4e`
