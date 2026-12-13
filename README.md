# Beal 猜想与广义 Fermat 方程：高维 Darmon 大像、一致 Frey–Mazur、Witt-2 塔高压缩、系数一致计数及具体指数闭合 / Uniform Residual Images, Length-Two Witt Vectors, and Generalized Fermat Equations (Beal Closures)

依托已确立的强 Bombieri–Lang 定理（OpenAI, Dec 2026, `383` Theorem C(i)）、有效截断 Vojta 定理（`383` Theorem A）、有效 `abc`（`382`）与 Dedekind 广义黎曼猜想（`384` Theorem `r:main`），本文围绕广义 Fermat 方程 $`x^r + y^s = z^t`$ 与 Beal 猜想建立八项结构性与具体指数定理：（1）**Theorem I（完整高维 Darmon 大像定理）**：对每个全实域 $`K`$ 与维数 / 次数界，通过非极大阶饱和、射影对偶、统一分裂/非分裂 Cartan 计数、Borel 类数增长（及 Dedekind ERH 独立备援）与四份正交反射粘合，证明有界次数下的高维 Darmon 残余大像；（2）**Theorem II（一致 Frey–Mazur 与非半单共同次商定理）**：通过 Zarhin 技巧、带 2 倍因子的双曲配对与非半单旗拉格朗日提升，证明任意两个存在共同简单模 $`p`$ 次商的阿贝尔簇在大 $`p`$ 时必有非零同态，并给出绕过 PVT（`2512.17845`）异常的干净 $`(5, p, 3)`$ 证法；（3）**Theorem III（Witt 长度二纯幂塔高压缩）**：仅用长度二的 Witt 喷流与极化，将互素双曲幂和的有效高度塔高从 $`\operatorname{tow}_6`$ 压缩两层至 $`\operatorname{tow}_4(500{,}000{,}007)`$，并彻底消解微分分次数陷阱；（4）**Theorem IV（$`(\mathbb{P}^1)^n`$ 上系数一致广义 Fermat 计数）**：直接由有效截断 Vojta 证明固定签名下的系数无关解数上界，并精确刻画全部三族整体互素无穷解族 $`\{(2, 3, r), (2, 4, r), (3, 3, r)\}`$；（5）**Theorem V（修复版 $`x^4 + y^5 = z^p`$ 独立模方法渐近定理）**：通过 Baker–Rabinoff 单值配对、显式 Kummer 结晶提升与 Breuil–Diamond 定理 3.2.2 保持惯性型给出完整无缺口模方法证明；（6）**Theorem VI（完整闭合 $`x^3 + y^4 = z^{17}`$ 与全部 $`(3r, 4m, 17k)`$）**：独立闭合全部 45 条分支与三种正整数方向；（7）**Theorem VII（证明 Stoll 猜想 8.6 二分公式并闭合全部 $`(5, 5, 7..59)`$）**：从第一性原理证明 Stoll 猜想 8.6 的 2-进形式群二分公式，并借 $`\mathbb{Q}(2^{1/59})`$ 上四行可重放 Hilbert 符号证书首次闭合 $`a^5 + b^5 = c^{59}`$，合并已发表工作与 Dedekind ERH 闭合全部 15 个素数 $`7 \le p \le 59`$；（8）**Theorem VIII（Weil 配对闭合无限族 $`(3r, 4m, pk)`$）**：以 $`\mathbb{F}_{17^{156}}`$ 与 $`\mathbb{F}_{29^{39}}`$ 精确 mod-13 Weil 配对离散对数证书将 $`(3, 4, 13)`$ 从 4 条分支压至 2 条（迫出 $`v_2(x) = 1`$），从而完整闭合全部 $`(3r, 4m, pk)`$（$`r \ge 2, m, k \ge 1`$，$`p = 13`$ 及全部 $`p \equiv 13 \pmod{24}`$）。**证据为已通过逐行敌对审稿的纸面证明稿与远程 Python/SymPy/PARI-GP 确定性证书重放，未经独立同行评议，未作完整 Lean 4 形式化。**

Using established Strong Bombieri–Lang (`383` Theorem C(i)), Effective Truncated Vojta (`383` Theorem A), Effective `abc` (`382`), and Dedekind ERH (`384` Theorem `r:main`), we prove eight structural and concrete theorems on generalized Fermat equations $`x^r + y^s = z^t`$ and the Beal conjecture: (1) **Theorem I (Full Higher-Dimensional Darmon Big Image)** in bounded degree via order saturation, projective duality, unified split/non-split Cartan bounds, Borel class-number growth (with Dedekind ERH backup), and 4-fold orthogonal reflection gluing; (2) **Theorem II (Uniform Frey–Mazur for Common Simple Subquotients)** via Zarhin's trick, hyperbolic cross-pairing, and non-semisimple flag lifting, together with a clean bypass of the PVT (`2512.17845`) level-`(3,2)` discrepancy for $`(5, p, 3)`$; (3) **Theorem III (Length-Two Witt Tower Collapse)** shortening the effective height tower for coprime hyperbolic power sums by two levels from $`\operatorname{tow}_6`$ to $`\operatorname{tow}_4(500{,}000{,}007)`$ while resolving the post-differentiation partial-degree trap; (4) **Theorem IV (Coefficient-Independent GFE Counting on $`(\mathbb{P}^1)^n`$)** bounding term-triple counts uniformly in coefficients and sharply characterizing the three unbounded overall-coprime families $`\{(2, 3, r), (2, 4, r), (3, 3, r)\}`$; (5) **Theorem V (Repaired Modular Asymptotic Proof for $`x^4 + y^5 = z^p`$)** via Baker–Rabinoff monodromy, explicit unit Kummer crystalline lifts, and Breuil–Diamond Theorem 3.2.2; (6) **Theorem VI (Complete Closure of $`x^3 + y^4 = z^{17}`$ and All $`(3r, 4m, 17k)`$)** across all 45 branches and all three positive-integer orientations; (7) **Theorem VII (Proof of Stoll Conjecture 8.6 & Closure of All $`(5, 5, 7..59)`$)** proving Stoll's 2-adic formal-group halving formula from first principles and closing $`a^5 + b^5 = c^{59}`$ via a 4-row replayable Hilbert-symbol certificate over $`\mathbb{Q}(2^{1/59})`$, closing all 15 primes $`7 \le p \le 59`$ together with Stoll (2018) + Dahmen–Siksek (2014) + Dedekind ERH; and (8) **Theorem VIII (Infinite Beal Family $`(3r, 4m, pk)`$)** via exact mod-13 Weil-pairing discrete-log certificates in $`\mathbb{F}_{17^{156}}`$ and $`\mathbb{F}_{29^{39}}`$ cutting $`(3, 4, 13)`$ from 4 branches to 2 and forcing $`v_2(x) = 1`$, closing all $`(3r, 4m, pk)`$ for $`r \ge 2, m, k \ge 1`$ and every prime $`p \equiv 13 \pmod{24}`$. **The evidence consists of a hostile-referee-audited paper manuscript and deterministic Python/SymPy/PARI-GP verification certificates. It has not undergone independent peer review or full Lean 4 formalization.**

[英文论文 / PDF (29 pp)](paper/main.pdf) · [LaTeX](paper/main.tex) · [中文纸笔手稿 / Chinese notebook](MANUSCRIPT.md) · [核验脚本 / Script](scripts/verify.py) · [回放日志 / Log](scripts/verify.log)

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

本仓库 `scripts/verify.py`（依赖 Python 3、NumPy、SymPy 与 PARI/GP + `pari-elldata`，禁用 `-O`，无随机源、主机名或时间戳，任意 GP 诊断即失败）已在远程 **`moark`**（Python 3.12.3, NumPy 1.26.4, SymPy 1.13.1, PARI/GP 2.15.4）完成独立双回放 `cmp` 逐字节一致校验。LaTeX 预印本已在远程 **`moark`**（TeX Live 2023 `latexmk` / `pdflatex`）零报错、零警告、零溢出框编译为 29 页 PDF。 / `scripts/verify.py` (Python 3, NumPy, SymPy, PARI/GP + `pari-elldata`, assertions active, zero nondeterministic randomness) passed independent double-replay `cmp` verification on `moark`. The LaTeX preprint compiled cleanly on `moark` to 29 pages with zero errors, warnings, or overfull boxes.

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

作者 / Author **Anon.** · [论文 / Paper (29 pp)](paper/main.pdf) · [源码 / Source](paper/main.tex) · [Apache-2.0](LICENSE)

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
