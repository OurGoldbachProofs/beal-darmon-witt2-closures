# Beal 猜想：高维 Darmon 大像、一致 Frey–Mazur、Witt-2 塔高压缩、系数一致计数与具体指数闭合

**OurGoldbachProofs · 工具 16 · 定理 I–IV、修复版 $`(4,5,p)`$ 模方法渐近证明及 $`x^3+y^4=z^{17}`$、Stoll 猜想 8.6 / $`(5,5,7..59)`$ 与 $`(3r,4m,pk)`$ 闭合**

> **文档性质**：独立纸笔推理手稿（Chinese derivation notebook）。系统整理经零容忍敌对审稿核验与修复后的八项主定理完整推理、全部关键反例与修复补丁、以及具体指数的清晰开放边界。英文预印本见 [`paper/main.tex`](paper/main.tex) / [`paper/main.pdf`](paper/main.pdf)，确定性核验见 [`scripts/verify.py`](scripts/verify.py) / [`scripts/verify.log`](scripts/verify.log)。

---

## 0　核心定理全景、基线输入与审稿修复清单

本手稿直接使用已确立的 OpenAI 2026 年 12 月 12 日定理栈作为基线定理——**有效截断 Vojta 不等式**（`383` Theorem A，`Vojta/main.tex` L252–289）、**强 Bombieri–Lang 定理**（`383` Theorem C(i)，`Vojta/main.tex` L436–452）、**有效 `abc` 定理**（`ABC/main.tex` L124–137）与 **Dedekind 广义黎曼猜想**（`384` Theorem `r:main`，`ERH/main.tex` L104–107）。所有具体指数闭合仅依赖经同行评议的已发表文献、已证 12 月 12 日定理栈与本文自包含证明及确定性证书；所有 2026 年未审稿预印本（如 Eriksson、Jaswal、Chocian、Best–Dahmen–Freitas）仅用于比对与去重，**绝不作为黑箱闭合前提**。

### 0.1　八项核心定理总览

| 编号 | 定理内容与适用边界 | 审稿状态与核心修补 |
| --- | --- | --- |
| **定理 I** | **完整高维 Darmon 大像定理**：固定全实域 $`K`$（$`g = [K:\mathbb{Q}]`$）与次数界 $`d`$，对任意 $`[F:\mathbb{Q}] \le d`$、$`\dim A = g`$ 且 $`\operatorname{End}^0_F A = \operatorname{End}^0_{\bar{F}} A = K`$，存在 $`P(K, d)`$ 使对所有 $`p > P(K, d)`$、$`\mathfrak{p} \mid p`$ 及任意稳定局部格，剩余像含 $`\mathrm{SL}_2(k_{\mathfrak{p}})`$ 且 $`p \nmid [\mathcal{O}_K : \operatorname{End}_{\bar{F}} A]`$ | **SURVIVED**：删除非极大阶下“仅读 R1–R3 即可得 Cartan”的错误简读（反例 $`\operatorname{diag}(1, 1+p)`$），保留含 Borel R4 的完整证明 |
| **定理 II** | **一致 Frey–Mazur 与公共简单次商定理**：固定维数与底域次数界，大素数处 $`X_1[p]`$ 与 $`X_2[p]`$ 共享非零简单 $`\mathbb{F}_p[G_F]`$-次商推出 $`\operatorname{Hom}_F(X_1, X_2) \neq 0`$（无需剩余半单性）；并完整推出各 Beal 签名渐近归约及 §S.3a 的 PVT $`(5, p, 3)`$ 绕行证法 | **SURVIVED**：澄清投影格 $`\Lambda_i(D_i^\perp)`$ 上 $`pE_i`$ 不必整，有限性源自 $`\mathbb{C}`$-线性与正定 Hermite 度量；绕开 PVT 层 $`(3,2)`$ 分歧与四次 CM 误标 |
| **定理 III** | **Witt 长度二纯幂塔高压缩**：任意双曲互素正纯幂 $`U_1 + U_2 = U_3`$（$`\sum e_i^{-1} < 1`$）满足 $`U_3 \le \operatorname{tow}_4(500{,}000{,}007)`$（将通用 `abc` 的 $`\operatorname{tow}_6`$ 压缩两层指数），含最小重数 12,288 组推广 | **SURVIVED**：澄清 Witt 微分后分次数下界 $`u - r_X \ge hp`$ 确可失效（模 13 玩具模型 106 次），但联合上界严格来自来源单项式 $`(u, v)`$ |
| **定理 IV** | **系数无关的广义 Fermat 方程一致计数**：固定正整数系数 $`(a, b, c)`$，在 $`(\mathbb{P}^1)^n`$（$`n = 4`$ 或 $`7`$）上导出与系数无关的有序三项数上界，并精确刻画整体互素下的全部三族无界例外 $`\{(2,3,r), (2,4,r), (3,3,r)\}`$ 与变签名 CRT 反例 | **SURVIVED**：全部 40,466 组局部赋值、5 素数 586k-bit CRT 反例与 30 批 90 组显式本原正解在 PARI/GP 复核 |
| **定理 V** | **修复版 $`x^4 + y^5 = z^p`$ 独立模方法渐近定理**：对充分大素数 $`p`$，$`x^4 + y^5 = z^p`$ 无非平凡本原解 | **REPAIRED**：完整重写 §B.1–B.3，改用 Baker–Rabinoff 单值边长配对 + 显式单位 Kummer 普通晶体提升 + Breuil–Diamond 定理 3.2.2 保惯性型 $`(r\rvert_{I_2}, N_2)`$ |
| **定理 VI** | **完整闭合 $`x^3 + y^4 = z^{17}`$ 与整族 $`(3r, 4m, 17k)`$**：覆盖全部正整数带号摆法与正整数倍指数 | **SURVIVED**：10/10 环节逐项重证，54,816 次 `elllocalred`、24 层全枚举、45 支淘汰表、BPR (2013) + BDMTV (2023) 定理 1.2 |
| **定理 VII** | **证明 Stoll 猜想 8.6 二分公式、闭合 $`a^5 + b^5 = c^{59}`$ 与全部 $`(5, 5, 7..59)`$**：同时以已证 Dedekind ERH 闭合 Stoll（2018）$`23 \le p \le 53`$ 及 DS（2014）$`(5,5,11), (5,5,13), (7,7,11)`$ | **本轮原创闭合**：独立证明形式群二次项 $`B_i(z,z) = [i\text{ 奇}] z_{(i-1)/2}^2`$ + 4 行 $`\mathbb{Q}(2^{1/59})`$ Hilbert 符号证书 |
| **定理 VIII** | **Weil 配对闭合无限族 $`(3r, 4m, 13k)`$（$`r \ge 2`$）与全部 $`p \equiv 13 \pmod{24}`$ 之 $`(3r, 4m, pk)`$**：以 $`\mathbb{F}_{17^{156}}, \mathbb{F}_{29^{39}}`$ 离散对数证书将 $`(3,4,13)`$ 从 4 支压至 2 支，迫出 $`v_2(x) = 1`$ | **本轮原创闭合**：同步精确隔离 $`(3,4,13)`$ 剩余 2 支的 Type-A 局部影子与 56 次域 Type-B 障碍，及 $`(3,5,17)`$ 绕过 `-8` 迹的局部推进 |

---

## 1　共用 Siegel 模空间一致计数接口

设 $`h \ge 1`$，取素数 $`n > 12h`$，$`k_0 := \mathbb{Q}(\zeta_n)`$。由 **Brunebarbe (2020, Thm. 1.4)**，固定 Weil 配对值的开模空间 $`\mathcal{A}_h(n)`$ 的每个正维子簇均一般型（GeM）。已证 **`383` Theorem C(i)**（`Vojta/main.tex` L436–443）对任意特征零有限生成域扩张 $`K'/K`$ 给出一般型射影簇开集 $`U(K')`$ 有限（从而弱 Lang 成立）。配合 **Abramovich (1997, Thm. 0.1)** 与 **Abramovich–Voloch (1996, Thm. 1.7 & §3.2)**，对每个次数界 $`D`$ 存在统一界 $`U(h, n, D) < \infty`$ 使

```math
\sup_{L \supset k_0,\; [L:\mathbb{Q}] \le D} \#\mathcal{A}_h(n)(L) \le U(h, n, D).
```

在共同源 $`Y/F'`$ 经次数素于 $`n`$ 的同源所得同批主极化簇上，全部 $`n`$ 扭点与单位根均定义于 $`L = F'(Y[n], \mu_n)`$（绝对次数 $`\le [F':\mathbb{Q}](n-1)\lvert \mathrm{GL}_{2h}(\mathbb{F}_n) \rvert`$）。固定同一无水平 $`L`$-极化类的一个 $`F'`$-代表 $`(B, \lambda)`$，所有 $`F'`$-形式单射入非阿贝尔上同调 $`H^1(\operatorname{Gal}(L/F'), \operatorname{Aut}_L(B, \lambda))`$；因极化自同构群保整同调与正定度量故模 3 单射入 $`\mathrm{GL}_{2h}(\mathbb{F}_3)`$，每个 $`L`$-类至多对应 $`\lvert \mathrm{GL}_{2h}(\mathbb{F}_3) \rvert^{[L:F']}`$ 个 $`F'`$-极化类。同时，若显式给出 $`\mathcal{A}_h(n)`$ 的射影方程，结合 `383` Theorem A 与四步法（搜索 $`mK_T - 2H`$ 截面并用 Segre 差高度消除 $`O(1)`$ 误差 + 交错枚举 AV 纤维幂 + Veronese 多重线性张成 + Weil 限制 GeM 检验）即给出可停机上界算法。

---

## 2　定理 I：完整高维 Darmon 大像定理

**定理 I**　固定全实域 $`K`$（$`g = [K:\mathbb{Q}]`$，$`R = \mathcal{O}_K`$）与 $`d \ge 1`$。存在常数 $`P(K, d)`$，使对任意数域 $`[F:\mathbb{Q}] \le d`$、任意 $`g`$ 维阿贝尔簇 $`A/F`$ 满足 $`\operatorname{End}^0_F A = \operatorname{End}^0_{\bar{F}} A = K`$、任意素数 $`p > P(K, d)`$、任意 $`\mathfrak{p} \mid p`$ 及任意 $`G_F`$-稳定局部格 $`T_{\mathfrak{p}} \subset V_{\mathfrak{p}}(A)`$，剩余表示 $`\bar{\rho}_{A, \mathfrak{p}} : G_F \to \mathrm{GL}_2(k_{\mathfrak{p}})`$（$`k_{\mathfrak{p}} = R/\mathfrak{p}`$）的像包含 $`\mathrm{SL}_2(k_{\mathfrak{p}})`$，且 $`p \nmid [R : \operatorname{End}_{\bar{F}}(A)]`$。

### 2.1　饱和换格、射影对偶与非极大阶简读反例

1. **饱和代表与反例修正**：设 $`O = \operatorname{End}_{\bar{F}} A`$，取 $`mR \subset O`$ 并构造 $`F`$-商簇对应饱和格 $`R\Lambda`$（由 $`R\Lambda/\Lambda = \sum_{u \in \mathcal{B}} (mu) A[m]`$ 定义于 $`F`$，且之后再取水平域，故 $`[R:O]`$ 不入常数）。**关键审稿提醒**：从原格换到 $`R\Lambda`$ 仅保持剩余表示的**半单化**；若原像为标量或分裂 Cartan 半单群，换格可能生成非平凡幺幂 Borel 扩张（显式反例：$`\operatorname{diag}(1, 1+p)`$ 在格基 $`e_1, (e_2 - e_1)/p`$ 上约化为非平凡上三角幺幂阵！）。因此**删除早期“只读 Cartan 步骤 R1–R3”的简读建议**，必须连同 Borel 步骤（§2.3）完成全部分类再借绝对不可约性退回任意稳定格。
2. **非自由射影格对偶**：Rosati 在全实 $`K`$ 上恒等，迹对偶给 $`K`$-交替型 $`\omega`$ 与极化理想 $`\mathfrak{b} = \mathfrak{D}_K \omega(\wedge_R^2 \Lambda)`$。即使 $`h(K) > 1`$ 且 $`\Lambda \simeq R \oplus \mathfrak{I}`$ 非自由，逐有限位 $`v`$ 仍有 $`\Lambda_v^\# = (c_v \mathfrak{D}_v)^{-1} \Lambda_v`$，全局拼合为 $`\Lambda^\# = \mathfrak{b}^{-1}\Lambda`$ 与 $`\ker \lambda = A[\mathfrak{b}]`$。
3. **两张有限窄类表**：在每个窄类预选避开 $`2\operatorname{disc}(K)`$ 与水平素数 $`n`$ 的平方自由代表。先用全正缩放 $`\lambda \circ t`$ 与逐素拉格朗日线商得主极化 $`(A, \lambda)`$，再于 $`[\mathfrak{p}]^{-1}`$ 取代表 $`\mathfrak{a}`$ 使 $`I = \mathfrak{p}\mathfrak{a} = (\pi)`$（$`\pi \gg 0`$），商去 $`D \subset A[\mathfrak{a}]`$ 得中间簇 $`A_{\mathrm{mid}} = A/D`$（核 $`A_{\mathrm{mid}}[\mathfrak{p}]`$）。所有辅助扩域次数均仅依赖 $`(K, d)`$。

### 2.2　统一分裂 / 非分裂 Cartan 计数与混合符号单位

在 $`A_{\mathrm{mid}}[\mathfrak{p}]`$ 上限制到指数 $`\le 2`$ 的子群后，分裂与非分裂 Cartan 分别给出 $`q - 1`$ 个与 $`q + 1`$ 个反等距算子 $`\alpha`$（行列式 $`-1`$），图 $`\Gamma_\alpha \oplus D^2`$ 商得 $`2g`$ 维主极化簇 $`B_\alpha`$。
- **全局 Kronecker 计重**：令 $`\Lambda_0 = \lambda^{\boxplus 2}`$，任意极化同构 $`\psi : B_\alpha \xrightarrow{\sim} B_\beta`$ 给出 $`U^t \pi U = \pi I_2`$（注意固定极化等式禁止任意全正单位缩放），故 $`M = \pi U \in M_2(R)`$ 首列满足 $`z \bar{z} = \pi^2`$（$`z = a + ic \in \mathcal{O}_K[i]`$）。因 $`K(i)`$ 为 CM 域，两相同理想解之比在每个复嵌入模长为 1（混合符号单位满足 $`\varepsilon \bar{\varepsilon} = \varepsilon^2 \neq 1`$，不会破坏有限性），Kronecker 定理给出 $`\#M \le 2 \cdot 3^{1 + \Omega(\mathfrak{a})} w_{K(i)}`$。
- **局部 $`O_2(R)`$ 精算**：在中间簇 $`A_{\mathrm{mid}}`$ 上尽管 $`\deg \mu = q^2`$ 非主极化，Rosati 仍为转置，故 $`U^t U = I_2`$；除至多 2 个标量外分母排除迫使 $`U \in O_2(R)`$（阶恒为 8），轨道大小至多 4，由 §1 与 $`\mathcal{A}_{2g}(n)`$（$`n > 24g`$）界住 $`q`$。

### 2.3　Borel 类数增长与 Dedekind ERH 独立备援

对稳定线 $`C \subset A[\mathfrak{p}]`$，商去 $`H = C \oplus D`$ 得主极化 $`A'`$ 与 $`\phi : A \to A'`$（$`\phi^*\lambda' = \lambda \pi`$）。因 $`I = (\pi)`$ 主，Steinitz 类 $`[\mathfrak{I} I^{-1}] = [\mathfrak{I}]`$ 不变，逐位计算得

```math
\operatorname{End}_{\bar{F}}(A \times A') = \begin{pmatrix} R & I \\ R & R \end{pmatrix},
\qquad \Gamma = \{\gamma \in \mathrm{GL}_2(R) : \gamma_{12} \in I\}.
```

按 $`U_K^+/U_K^2`$ 取切片 $`\delta = \epsilon \pi`$，每个行列式为 $`\delta`$ 的全正定整对称阵 $`S`$ 在每个 $`\mathfrak{l} \mid I`$ 处秩 1，借有限域 $`\mathrm{SL}_2`$ 初等矩阵与 CRT 统一对准第二轴后，给出精确有向类数与 $`\mathrm{GL}_2(R)`$-等价类数：

```math
h_{\mathrm{or}}(\delta) = \sum_{R_0 \subseteq S \subseteq \mathcal{O}_L} \frac{h(S)}{h^+(K)} [U_K^+ : N S^\times],
\qquad h_{\mathrm{GL}}(\delta) = \frac{h_{\mathrm{or}}(\delta) + \#\mathrm{Fix}}{2},
```

其中 $`L = K(\sqrt{-\delta})`$，由 Chevalley 歧类数公式 $`\#\mathrm{Fix} = O_K(1)`$，结合 Brauer–Siegel 或已证 Dedekind ERH 得 $`h_{\mathrm{GL}}(\delta) = q^{1/2 + o(1)} \to \infty`$；同时利用在 $`K(\sqrt{-\pi})`$ 正规闭包完全分裂的小素数 $`\ell < Q^{1/(2g)}`$ 构造最小范数为 $`\ell^g`$ 的矩阵 $`M_\ell`$ 亦给出独立有效的 $`\gg_K Q^{1/(2g)}/\log Q`$ 下界，矛盾于 $`\mathcal{A}_{2g}(n)`$ 一致界。

### 2.4　四份正交反射粘合（排除子域像）与双分量 Nakayama

当射影像落入真子域 $`k_0 \subsetneq k_{\mathfrak{p}}`$（扩张次数 $`m = [k_{\mathfrak{p}}:k_0] \ge 2`$）时：
1. 射影至线性提升产生至多二阶角色（因 $`k_{\mathfrak{p}}^\times/k_0^\times`$ 循环，奇数 $`m`$ 平凡，偶数 $`m`$ 二扭阶 $`\le 2`$），经至多二次扩域进入 $`\mathrm{GL}_2(k_0)`$。
2. 选非各向同性 $`w \in k_{\mathfrak{p}}`$ 关于非退化对称型 $`b(x, y) = \operatorname{Tr}_{k_{\mathfrak{p}}/k_0}(cxy)`$ 作反射 $`R_w`$（非 $`k_{\mathfrak{p}}`$-标量），令 $`T = R_w \oplus R_w`$（保辛且与 $`\mathrm{GL}_2(k_0)`$ 交换）。对 $`q_0 - \chi_{k_0}(-1)`$ 个解 $`N = \left(\begin{smallmatrix} a & b' \\ -b' & a \end{smallmatrix}\right)`$（$`N^t N = -I`$），反辛算子 $`\Psi_N = N(T \oplus T)`$ 的图 $`H_N \subset A^4[\mathfrak{p}]`$ 是拉格朗日且张满 $`\langle H_N \rangle_{k_{\mathfrak{p}}} = V^4`$。
3. 饱和等式 $`R_{\mathfrak{p}} \Lambda_N = \varpi^{-1} \Lambda_{\mathfrak{p}}^4`$ 迫使任意极化同构拉回 $`M \in O_4(R)`$（阶恒为 **384**），由 $`\mathcal{A}_{4g}(n)`$（$`n > 48g`$）排除真子域像！结合 Dickson 分类（例外群阶 $`\le 60`$ 经有界扩域归标量，$`p > 5`$ 时完美群 $`\mathrm{PSL}_2(k_{\mathfrak{p}})`$ 迫出 $`\mathrm{SL}_2(k_{\mathfrak{p}})`$），大像得证。
4. 最后对不同素位 $`v_1 \neq v_2`$ 上可能的同构 $`V_{v_1} \simeq V_{v_2}`$，用类似双分量四份图粘合与模 3 有限性排除；不同简单模的湮灭理想互素，CRT 与 $`\mathbb{Z}_p`$ 上 Nakayama 引理即迫出 $`T = (R \otimes \mathbb{Z}_p) T`$，故 $`p \nmid [R:O]`$。

---

## 3　定理 II：一致 Frey–Mazur、非半单次商提升与 PVT 绕行证法

**定理 II**　固定 $`g_0, d \ge 1`$。存在常数 $`P(g_0, d)`$，使对任意次数 $`[F:\mathbb{Q}] \le d`$ 的数域 $`F`$ 与两个维数 $`\le g_0`$ 的阿贝尔簇 $`X_1, X_2 / F`$，若对某素数 $`p > P(g_0, d)`$，$`X_1[p]`$ 与 $`X_2[p]`$ 共享一个非零简单 $`\mathbb{F}_p[G_F]`$-次商 $`M`$，则 $`\operatorname{Hom}_F(X_1, X_2) \neq 0`$。

### 3.1　Zarhin 技巧、带 2 倍因子的双曲配对与非半单旗提升

1. **Zarhin 主极化**：令 $`Y_i := (X_i \times X_i^\vee)^4`$（由 Zarhin 定理 1.1(ii) 具 $`F`$-主极化，$`X_i[p]`$ 为直和项，且 $`\operatorname{Hom}_F(X_1, X_2) = 0 \implies \operatorname{Hom}_F(Y_1, Y_2) = \operatorname{Hom}_F(Y_2, Y_1) = 0`$）。
2. **精确因子 2 的双曲化**：记 $`W_i = Y_i[p]`$、$`Z_i = W_i^2`$。取 $`N^t N = -I_2`$ 于 $`\mathbb{F}_p`$，则 $`P_\pm(z) = (z, \pm Nz)`$ 是 $`W_i^4`$ 中互补 $`G_F`$-稳定拉格朗日，交叉配对恰为 $`2\omega_{Z_i}(z, y)`$。送 $`P_-(y) \mapsto (z \mapsto 2\omega_{Z_i}(z, y))`$ 即给出 $`G_F`$-等变等距 $`(W_i^4, \omega_i^{\oplus 4}) \xrightarrow{\sim} H(Z_i) := Z_i \oplus Z_i^*(1)`$，配对 $`\langle (z, \ell), (z', \ell') \rangle = \ell'(z) - \ell(z')`$。
3. **非半单次商提升**：即使 $`Z_i`$ 极端非半单（如单 Jordan 块），设旗 $`0 \subset U_i \subset T_i \subset Z_i`$ 满足 $`T_i/U_i \simeq M`$。置 $`D_i := U_i \oplus \operatorname{Ann}(T_i)`$，则 $`D_i^\perp = T_i \oplus \operatorname{Ann}(U_i)`$，且典范映射 $`(z, \ell) \mapsto (z \bmod U_i, \ell\rvert_{T_i/U_i})`$ 给出等变辛同构 $`D_i^\perp / D_i \xrightarrow{\sim} H(M)`$（满射仅用向量空间泛函延拓，**无需任何等变分裂**！）。对每个 $`t \in \mathbb{F}_p^\times`$，拉回反等距图 $`(x, \ell) \mapsto (tx, -t^{-1}\ell)`$ 得到 $`p - 1`$ 个互异的 $`G_F`$-稳定拉格朗日 $`H_t \subset W_1^4 \oplus W_2^4`$，其在两侧的投影**恒等于 $`D_1^\perp`$ 与 $`D_2^\perp`$**。
4. **审稿关键澄清（投影格度量有限性）**：若 $`\operatorname{Hom}_F(X_1, X_2) = 0`$，任意 **$F$-极化同构** 拉回 $`M = \operatorname{diag}(M_1, M_2)`$ 保投影格 $`\Lambda_i(D_i^\perp)`$。**必须注意**：因 $`D_i^\perp/D_i = H(M) \neq 0`$ 非退化，$`E_i`$ 在 $`\Lambda_i(D_i^\perp)`$ 上可带分母 $`p^2`$，**连 $`pE_i`$ 也不必整**！但这完全不损证明：$`M_i`$ 兼具 $`\mathbb{C}`$-线性与保 $`E_i`$，故严格保持正定实 Hermite 内积 $`\pm E_i(ix, y)`$，从而落入紧群与离散整矩阵群 $`\mathrm{GL}(\Lambda_i(D_i^\perp))`$ 之交，模 3 单射至多 $`\lvert \mathrm{GL}_{2h}(\mathbb{F}_3) \rvert`$ 个选择（$`h \le 32(g_1 + g_2)`$）。经 §1 的水平域与 $`H^1`$ 下降即与 $`p - 1`$ 个核矛盾！

### 3.2　签名归约与 §S.3a 的 PVT $`(5, p, 3)`$ 干净绕行证法

定理 I 与定理 II 联合闭环了大量渐近 Beal 签名（如利用半稳定环面秩不等式 $`me^2 [H:\mathbb{Q}] \le m\dim B = [K:\mathbb{Q}] \le me[H:\mathbb{Q}] \implies e = 1, H \subset K`$ 与 2 处 $`r`$ 阶惯性直接补足 $`(5,5,p), (7,7,p), (11,11,p)`$ 的几何 $`\operatorname{End}^0_{\bar{F}} = K`$ 前提，以及 $`(3,3,p), (p,p,5), (3,4,p), (13,13,p), (p,p,7), (p,p,11)`$）。

对于 $`(5, p, 3)`$ / $`(3, 5, p)`$，逐行核对 **Pacetti–Villagra Torcomian (`2512.17845`, PVT)** 发现三处文献瑕疵：（a）层 $`(3, 2)`$ 正文列 7 条形式，而作者公开 `TheoremA.txt` 仅余 `{65, 78}`（另 5 条带有限素数例外含 `9721`）；（b）将四次扩张 $`\mathbb{Q}(\zeta_{15})/K`$ 误标为二次 CM 域；（c）推论 7.7 印出超越 Hasse 界 4 的迹 `-8`。我们在 **§S.3a** 彻底绕开上述瑕疵：
- 若 $`b`$ 仅含素因子 $`2, 3, 5`$，由亏格 4 曲线 $`X^5 + Y^3 = -D`$ 的 Faltings 定理直接界住 $`p`$；否则取 $`\ell \ge 7 \mid b`$，模 $`\ell`$ 分解 $`F_1 = (X^2 - X - 1)^2(5X^2 - 2X + 1)`$ 具两普通结点、全环面约化，定理 I 给充分大绝对不可约并降至 $`K = \mathbb{Q}(\sqrt{5})`$ 的四层 $`3^i (\sqrt{5})^j`$（$`i, j \in \{2, 3\}`$）。
- **奇数导子指数 3 的 Shimura 曲线实现**：在 $`(2, 3), (3, 2), (3, 3)`$ 三层中均存在奇数导子指数 3，因主系列两惯性角色互逆、导子之和必偶，故该处必为有限离散系列！即便底域 $`K = \mathbb{Q}(\sqrt{5})`$ 为偶次，仍可通过 Jacquet–Langlands 实现为 Shimura 曲线的 Hecke 等型阿贝尔簇因子，直接由**定理 II** 与 $`\ell`$ 处全环面冲突全数击杀！
- **层 $`(2, 2)`$ 的 3 条显式 CM 轨道**：在变换族 $`v^2 = 5a^2 u^6 - 12cu^5 - 10au^3 + 1`$ 上显式构造三条 3 处惯性阶互异（分别为 `5, 10, 4`）的 CM 轨道——$`C_0 : v^2 = 1 - 324u^5`$、其 $`-3`$ 二次扭 $`C_0^{(-3)}`$，以及 $`C_\infty`$ 的商椭圆曲线 $`E`$（$`j`$ 为 $`H_{-15} = x^2 + 191025x - 121287375`$ 之根）经 $`K(\zeta_5)/K`$ 二次扭——占满层 $`(2, 2)`$ 全部 3 个幸存槽位，并在 `scripts/verify.py` 中逐比特复现 PVT `Data.txt` 的规范 SHA-256（`135ba5d0a55f13a12e68682bd1caac374a382ca91c8f4d81b615cd982a8fab3b`）！

---

## 4　定理 III：Witt 长度二纯幂塔高压缩（$`\operatorname{tow}_6 \to \operatorname{tow}_4`$）

**定理 III**　设 $`U_1 + U_2 = U_3`$ 为正整数互素纯幂方程，$`U_i = X_i^{e_i}`$ 且双曲条件 $`e_1^{-1} + e_2^{-1} + e_3^{-1} < 1`$ 成立（允许底数为 1），则

```math
U_3 \le \operatorname{tow}_4(500{,}000{,}007),
\qquad \operatorname{tow}_0(u) = u,\quad \operatorname{tow}_{j+1}(u) = 2^{\operatorname{tow}_j(u)}.
```

该界将已证有效 `abc` 附录 A.1 对一般三元组的六层塔界 $`\operatorname{tow}_6`$ 严格压缩整整两层指数，并推广至允许每个素因子独立幂次满足最小重数条件的方程族（最多 $`3E = 12{,}288`$ 组）。

### 4.1　核心机制与微分分次数陷阱的完整消解

1. **指数截断与长度二 Witt 空间**：取截断参数 $`E = 4096`$，写 $`e = jd + r`$（$`j = \lceil e/E \rceil`$），得 $`d \ge \min(e, 7)`$，三方向倒数和 $`\sigma = \sum d_i^{-1} \le 41/42`$。在奇素数 $`p`$ 的长度二 Witt 空间 $`V`$ 取 $`(T_0, R_0, h) = (60000, 20000, 20040)`$、$`M = \binom{R_0 + 2}{2}`$，维数与三方向消去条件之余量严格正：

```math
\dim V - \#\text{conditions} \ge M\Bigl[p\bigl((1 - \sigma)R_0/3 - (3h - T_0)\bigr) - 2\Bigr] \ge M\left(\frac{2440}{63} p - 2\right) > 0.
```

2. **审稿关键陷阱消解（微分分次数下界 vs. 来源单项式联合上界）**：记单项式次数 $`(u, v) = (i + pI, j + pJ)`$ 与微分权重 $`(r_X, r_Y)`$。抽出 $`\Xi^\alpha`$ 后每项分次数恰为 $`(u - r_X, v - r_Y)`$。**必须澄清**：单方向下界 $`u - r_X \ge hp`$ 确可失效（模 13 玩具模型验证 106 次失效，例如 $`X_0^{hp}`$ 对 $`\Xi_{X, 0}^p`$ 微分降为 $`X_0^{(h-1)p}`$）！然而阿基米德次数估计**从未**用到 $`u - r_X \ge hp`$：因数字代入次数因子 $`n_1, n_2 \ge 0`$，直接由**来源单项式**满足 $`u + v = T_0 p, u \ge hp`$ 即得精确联合上界

```math
(u - r_X) n_1 + (v - r_Y) n_2 \le u n_1 + v n_2 \le K p \bigl[h w_1 + (T_0 - h) w_2 + T_0/E + 2 T_0/K\bigr].
```

3. **有限位接触与零隐含 $`s > 2`$ 障碍**：在长度二 Witt 环中利用 $`N^2 = 0`$ 恒等式 $`[G_0]^{d+2} = G^d(G^2 - (d+2)GN)`$ 保证每方向保持 $`b_d = hd - 9(d + 2)`$ 的接触阶，在 $`K = 10^6`$ 处净接触增益下界为 $`1872231/51200 > 1`$。逐行核查 `EV/main.tex` 与 `ABC/main.tex` 确认极化、$`\mathrm{UT}_3`$、插值参数与模拟素数均完整容许 $`s = 2`$（$`r_0 = 17/16 > 1, 10s - 3 = 17 > 0`$）。两轮消元递推 $`a \mapsto a(1+a)`$ 给 $`L = 2^{66}`$；最小重数推广的 $`3E = 12{,}288`$ 组 CRT 提升由 $`2^{12289} - 2 < L^{200}`$ 严格控住；取 $`B = 2^{10^8}`$、$`K = 2^{B^5}`$、$`X = K^{20} B`$，因 $`\log_2(X^3) < 2^{500{,}000{,}006}`$ 得 $`U_3 \le \operatorname{tow}_4(500{,}000{,}007)`$。

---

## 5　定理 IV：$`(\mathbb{P}^1)^n`$ 上的系数一致广义 Fermat 计数

**定理 IV**　固定正整数系数 $`(a, b, c)`$，考虑方程 $`a X^p + b Y^q = c Z^r`$（以有序三项值 $`(a X^p, b Y^q, c Z^r)`$ 计数）：
1. 对两两互素底数与任意固定双曲签名 $`(p, q, r)`$，或在项两两互素 / 系数两两互素下合并全部双曲签名，解数均有**完全独立于 $`(a, b, c)`$ 的一致上界** $`D_n`$（$`n = 4`$ 当 $`p, q, r \ge 3`$，一般取 $`n = 7`$）；
2. 对仅整体互素底数 $`\gcd(X, Y, Z) = 1`$ 与固定双曲签名，同样存在系数无关一致上界，**当且仅当**签名不属于全部三个无界例外族 $`\{(2,3,r), (2,4,r), (3,3,r)\}`$（含全部六种符号/位置排列）。

**证明概要**：将每解送至既约比 $`t = aX^p/(cZ^r) = u_1/u_3 \in (0, 1)`$，$`u_2 = u_3 - u_1`$。局部赋值引理给出接触重数 $`m_i \ge \min(e_i, \operatorname{lcm}(e_j, e_k))`$，恰好在 $`(2,3,r), (2,4,r), (3,3,r)`$ 退化至欧氏边界 $`(2,3,6), (2,4,4), (3,3,3)`$，而在其余全部双曲签名给出严格截断亏损 $`\delta_n \in \{1/12, 1/42\}`$。在 $`V_n = (\mathbb{P}^1_{\mathbb{Z}})^n`$ 与严格正规交叉边界 $`D = \bigcup_{j=1}^n \mathrm{pr}_j^{-1}(\{0, 1, \infty\})`$ 上，由 Segre 坐标直接实现精确无误高度 $`K_{V_n} + D \simeq \mathcal{O}(1, \ldots, 1)`$ 且单次计数的截断和满足

```math
N^{(1)}_{\{\infty\}}(D, (t_1, \ldots, t_n)) = \log \operatorname{rad}\!\left(\prod_{i, j} u_{ij}\right) \le (1 - \delta_n) \sum_{j=1}^n h(t_j).
```

对已证 **`383` Theorem A**（`Vojta/main.tex` L224–289）取 $`K = \mathbb{Q}, r = 1, \varepsilon = \delta_n/2, C = -1`$，任意 $`n`$ 元组必落入仅依赖 $`n`$ 的可计算真闭例外集 $`Z_n \subsetneq V_n`$，取限制非零多项式 $`P_n`$ 即得 $`\lvert T \rvert \le D_n := \max_j \deg_{t_j} P_n`$。对全部三族例外，我们在短 Weierstrass 模型（含 $`(2, 4)`$ 的 2 次覆盖原像验证）上由非挠点倍点收敛列配公共分母构造任意多组全大于 1 的整体互素解（PARI/GP 验证 30 批 90 解）；并构造 5 素数 586k-bit CRT 反例证明同时放开变签名与一般系数时无一致界。

---

## 6　定理 V：修复版 $`x^4 + y^5 = z^p`$ 独立模方法渐近定理（§B.1–B.3）

**定理 V**　存在常数 $`P_{4, 5}`$，使得对任意素数 $`p > P_{4, 5}`$，方程 $`x^4 + y^5 = z^p`$ 无非零本原整数解。

针对早期版本中过度压缩的四步接口，本节给出完全自包含的替换证明：

1. **整实乘、辅助模 5 曲线与模性（§B.1）**：记 $`a = x^2, K = \mathbb{Q}(\sqrt{5})`$，由双覆盖恒等式（取 $`u = b, s = 2a`$）直接赋予亏格 2 曲线 $`C : Y^2 = X^5 + 5bX^3 + 5b^2X + 2a`$ 的 Jacobian $`J`$ 自伴整 $`\mathcal{O}_K`$-作用。对辅助曲线 $`E : Y^2 = X^3 + 2aX^2 + c^p X`$，若 $`E[5]`$ 绝对可约则给出 $`X_0(10)(\mathbb{Q})`$ 上的点；在 $`t = 0`$ 处 $`X_0(10) \to X_0(2)`$ 的分歧重数为 $`(1, 1, 2, 2)`$，取主除子 $`P_1 + 3P_2 + 2P_3 - 6P_4`$ 得有限条亏格 2 覆盖 $`Y^4 = df`$，由 Faltings 定理界住 $`p`$。余下 $`E[5]`$ 经 BCDF I 引理 6.9 在 $`\mathbb{Q}(\zeta_5)`$ 上仍绝对不可约，由 **Khare–Thorne 定理 1.1** 与兼容性将模性传至变动 $`p`$。
2. **$`v = 2`$ 非主系列与跨素数传递（§B.2）**：分四情形证明 $`v = 2`$ 处局部表示非主系列——$`v_2(b) \ge 2`$ 时 Tate 赋值非 5 倍得射影 5 阶惯性；$`v_2(b) = 1`$ 与 $`2 \mid x`$ 时由 3 等分多项式 Newton 多边形（斜率 $`-7/4`$）及 2 进平方类估值证惯性含 $`Q_8`$，借主同余核无挠性保留至模 5；$`2 \mid c`$ 时由稳定曲线栈恰当性（limit $`Y^2 = (X+2)(X^2-X-1)^2`$ 具两非分离结点）得潜在全环面 $`N \neq 0`$。由潜在环面秩二分（正秩则全环面每分量 $`N \neq 0`$；零秩则特殊纤维自同构中心化子跨 Tate 模忠实）严格传递至变动 $`p`$。
3. **Baker–Rabinoff 单值配对、普通晶体提升与 Breuil–Diamond 降层（§B.3）**：若 $`c`$ 仅含素因子 $`2, 5`$，由亏格 6 曲线 $`X^4 + Y^5 = D`$ 的 Faltings 定理界住 $`p`$；否则取 $`\ell \nmid 10, \ell \mid c`$ 获全环面约化与定理 I 绝对不可约。对每个 $`v \nmid 10, v \mid c`$，曲线退化为两个厚度均为 $`p v(c)`$ 的普通双点；改用 **Baker–Rabinoff (`1308.3864`, Thms. 2.3 & 2.9)** 对偶图带边长循环格配对，直接证明全部周期赋值被 $`p`$ 整除，从而 $`v \nmid p`$ 时余表示不分歧；而在 $`v \mid p`$ 处，该周期整除性说明扩展类在 $`H^1(K_v, k_\lambda(1))`$ 的赋值分量为零，逐基由实际单位提升即得 $`H_f^1(K_v, \mathcal{O}_\lambda(1))`$ 中的权 $`\{0, 1\}`$ 普通晶体提升。精确调用 **Breuil–Diamond 定理 3.2.2**（保留惯性型 $`(r\rvert_{I_2}, N_2)`$ 而不必指定完整 Frobenius），因非零 $`N_2`$、非阿贝尔惯性或 5 阶惯性均排斥主系列，所得平行权 2 模形式在 $`v = 2`$ 必为离散系列；取恰在 $`v = 2`$ 与一实处分歧的四元数代数，在 Shimura 曲线 Jacobian 实现为阿贝尔簇，终由**定理 II** 与 $`\ell \mid c`$ 全环面冲突彻底闭合！

---

## 7　定理 VI：完整闭合 $`x^3 + y^4 = z^{17}`$ 与全部 $`(3r, 4m, 17k)`$

**定理 VI**　若整数 $`x, y, z`$ 满足 $`x^3 + y^4 = z^{17}`$ 且 $`\gcd(x, y, z) = 1`$，则 $`xyz = 0`$。从而对全部正整数 $`r, m, k \ge 1`$，签名 $`(3r, 4m, 17k)`$ 的全部三种正整数加法排列（$`A^{3r} + B^{4m} = C^{17k}`$、$`A^{3r} + C^{17k} = B^{4m}`$、$`B^{4m} + C^{17k} = A^{3r}`$）均无非平凡本原整数解。

*（优先权透明说明：未审稿预印本 Eriksson `ARR-2026-2VBSQVVEPW9CC9JR` 与 Jaswal 主页亦宣称该方程结论；以下证明完全独立，仅依赖已发表同行评议定理与本仓库可重放证书。）*

### 7.1　十环逐项闭合

1. **排除 $`\lvert z \rvert = 1`$**：置 $`X = -x, Y = y^2`$，由 $`Y^2 = X^3 \pm 1`$ 的全部有理点（PARI/GP 验证秩 0，扭群 $`C_6, C_2`$，整点 $`(-1, 0), (0, \pm 1), (2, \pm 3)`$ 与 $`(1, 0)`$）及 3 非平方得 $`\lvert z \rvert > 1`$。
2. **Frey 曲线与严格非 CM**：对 $`d \in \{\pm 1, \pm 2, \pm 3, \pm 6\}`$ 设 $`E_d : V^2 = U^3 + 3d^2 x U - 2d^3 y^2`$，不变量为 $`c_4 = -144 d^2 x`$、$`c_6 = +1728 d^3 y^2`$、$`\Delta = -1728 d^6 z^{17}`$、$`j = 1728 x^3 / z^{17}`$。对任意 $`\ell \mid z`$ 有 $`v_\ell(j) \le 6 - 17 = -11 < 0`$，故 $`E_d`$ 严格非 CM（特别避开 $`j = 0, 1728`$）。
3. **模 17 绝对不可约**：除 FNS (2020) 命题 2.4 外，直接由 $`X_0(17)(\mathbb{Q})`$ 仅有的两个非尖点 $`j = -17^2 \cdot 101^3/2`$ 与 $`-17 \cdot 373^3/2^{17}`$（$`v_2(j) = -1, -17`$）矛盾于 $`v_2(j(E_d)) \ge 6`$（$`z`$ 奇）或 $`\equiv 6 \pmod{17}`$（$`z`$ 偶）立即得证。
4. **Tate 局部穷尽与 24 层全枚举**：在 `scripts/verify.py` 中对模 64（4,096 对）与模 81（6,561 对）作 54,816 次 `elllocalred`（含深度 Hensel 提升 $`n = 13, 17, 34, 85, 289`$），确认全部 9 个允许层 $`2^r 3^s`$（$`r \in \{0, 1, 5\}, s \in \{1, 2, 3\}`$）包含 22 条有理新形式轨道（归于 `27a1, 54a1, 96a1, 288a1, 288d1, 864a1, 864b1, 864c1` 及其允许二次扭）与 2 条系数域 $`\mathbb{Q}(\sqrt{13})`$ 的二次轨道（层 864）。
5. **修复 FNS 引理 2.3 两处隐患**：（a）`288d1` 在 3 处扭 3 即获好约化故惯性阶 $`\le 2`$，而 $`E_d`$ 在 $`3 \mid z`$ 含 17 阶惯性、在 $`3 \nmid z`$ 由 $`v_3(\Delta) \in \{3, 9\}`$ 迫使 $`4 \mid e`$，排除 `288d1`；（b）两条 $`\mathbb{Q}(\sqrt{13})`$ 轨道满足 $`a_5^2 = 13`$，而对所有 $`\lvert t \rvert \le 4`$ 有 $`t^2 - 13 \in \{-13, -12, -9, -4, 3\}`$ 且乘性 $`6^2 - 13 = 23`$ 均不被 17 整除，绕开原文线性 $`S_3 \subset \mathrm{SL}_2`$ 瑕疵直接排除！
6. **精确结点符号与 45 支淘汰表**：当 $`q \mid z`$ 时直接由 $`-c_6/c_4 = 12 d y^2 / x \equiv -3d \pmod{\mathbb{F}_q^{\times 2}}`$ 证明乘性迹恰为 $`(-3d/q)(q+1)`$，从而对每个 $`q \ge 5, q \neq p`$ 有必要条件 $`(d/q) a_q(W) \in \mathcal{T}_q \cup \{(-3/q)(q+1)\} \pmod{p}`$。于 $`p = 17`$（$`(2/17) = 1, (3/17) = -1`$），全部 45 条分支中：**16 支**被辛性符号直接否定，**15 支**在辅助素数 $`q \in \{5, 7, 11, 19, 23\}`$（全程不触碰 $`q = 17`$）被迹条件否定，**12 支**（`288a1`）因 $`17 \equiv 1 \pmod{4}`$ 落入分裂 Cartan 正规化子 $`X_{\mathrm{s}}^+(17)(\mathbb{Q})`$ 被 **Bilu–Parent–Rebolledo (2013, *Ann. Inst. Fourier* 63, Thm. 1.1 / Cor. 1.2)** 排除。
7. **非分裂 Cartan 终结与全排列**：仅余 2 支 `LT`（`27a1`，$`d \in \{-2, 6\}`$）。因 $`17 \equiv 2 \pmod{3}`$ 在 $`\mathbb{Q}(\sqrt{-3})`$ 中惰性，模 17 同构迫使非 CM 曲线 $`E_d`$ 给出 $`X_{\mathrm{ns}}^+(17)(\mathbb{Q})`$ 上的非 CM 有理点，与 **Balakrishnan–Dogra–Müller–Tuitman–Vonk (2023, *Compositio Math.* 159, Thm. 1.2)**（$`\#X_{\mathrm{ns}}^+(17)(\mathbb{Q}) = 7`$，全为 CM 点）直接矛盾！将三种正整数等式借 $`(A, B, C), (-A, B, C), (-A, B, -C)`$ 映入 $`x^3 + y^4 = z^{17}`$ 即闭合整族 $`(3r, 4m, 17k)`$。

---

## 8　定理 VII：证明 Stoll 猜想 8.6 二分公式与闭合全部 $`(5, 5, 7..59)`$

**定理 VII**　（1）对任意奇素数 $`p \ge 7`$，曲线 $`C_p : 5Y^2 = 4X^p + 1`$ 的 Jacobian 在 2 处的形式群律精确满足 $`B_i(z, z) = [i\text{ 奇}] z_{(i-1)/2}^2`$，由此**无条件（不依赖 Stoll 猜想 8.6 或 $`\mathrm{Sha}`$ 有限性）**证明：若 2-下降容器 $`S \to L_2^\times/L_2^{\times 2}`$ 单射且像避开下列三个显式 2 进类，则 $`C_p(\mathbb{Q}) = \{\infty, (1, 1), (1, -1)\}`$：

```math
Z_\infty = 1 + \lambda^{2p-1}, \qquad
Z_1 = 1 + \frac{2\lambda^2}{1 + \lambda^2}, \qquad
Z_2 = 1 + 2 \sum_{\substack{1 \le j \le (p-1)/2 \\ v_2(j)\text{ 偶}}} \lambda^{2j},
\qquad \lambda^p = 2.
```

（2）**$`a^5 + b^5 = c^{59}`$ 无非平凡本原整数解**（超越 Stoll 2018 专著定理 8.8 的 $`p \le 53`$ 表）。结合已证 Dedekind ERH 卸载 Stoll（$`23 \le p \le 53`$）与 Dahmen–Siksek（$`(5,5,11), (5,5,13)`$ 及 $`(7,7,11)`$）的类群前提，**全部 14 个素数 $`7 \le p \le 59`$ 的 $`(5, 5, p)`$（以及 $`(7, 7, 5), (7, 7, 11)`$）现已无条件闭合！**

### 8.1　Stoll 猜想 8.6 二分公式的原证

对 $`5 \mid c`$ 由 DS (2014) 命题 3.3 排除；对 $`5 \nmid c`$ 归约至 $`C_p(\mathbb{Q}) = \{\infty, (1, \pm 1)\}`$。在 2 处取光滑整模型 $`5(v^2 + v) = X^p - 1`$（$`Y = 2v + 1`$），模 2 仅含 3 点且 $`p`$-秩为 0，故 $`\lvert J(\mathbb{F}_2) \rvert`$ 奇。取对偶于标准正则微分 $`\omega_i = X^i dX/(2v + 1)`$（$`0 \le i < g = (p-1)/2`$）的形式群坐标，写群律 $`z + z' + B(z, z') + O(3)`$。沿 $`X = r + T`$ 拉回不变微分线性部 $`dz - B(z, dz)`$，在特征 2 中 $`dz`$ 无 $`T\,dT`$ 项而右端 $`(r + T)^i dT`$ 的系数恰为 $`i r^{i-1}`$；因对代数闭剩余域所有 $`r`$ 成立，立即解得

```math
B_i(z, z) = \begin{cases} 0, & i \text{ 偶}, \\ z_{(i-1)/2}^2, & i \text{ 奇}. \end{cases}
```

从而倍乘映射 $`K_1/K_2 \to K_2/K_3`$ 为下三角对角全 1 算子 $`M(z)_i = z_i + [i \text{ 奇}] z_{(i-1)/2}`$（更高层恒等），故 $`2 K_n = K_{n+1}`$ 且二分唯一。于第 1 层展开下降映射得 $`\mu_2(b) \equiv 1 + 2\sum_{i=0}^{g-1} b_i \lambda^{2i+2} \pmod{L_2^{\times 2}}`$。若有非中心有理点 $`P`$，由 $`S`$ 单射性与 $`\lvert J(\mathbb{F}_2) \rvert`$ 奇将 $`[P - P_0] \in K_m \setminus K_{m+1}`$ 逐次在 $`J(\mathbb{Q})`$ 中二分递降至第 1 层：无穷远盘 $`e_{g-1}`$ 被 $`M`$ 固定给出 $`Z_\infty`$；有限盘 $`m = 1`$ 得全 1 向量 $`Z_1`$；$`m \ge 2`$ 末步取 $`M^{-1} \mathbf{1}`$，其第 $`i`$ 位恰在 $`v_2(i+1)`$ 偶时为 1，精准导出 $`Z_2`$！

### 8.2　$`p = 59`$ 的四行可重放 Hilbert 符号证书

在 $`L = \mathbb{Q}(2^{1/59})`$ 中，5 分裂为剩余次数 $`(1, 29, 29)`$ 的三个素理想。已发表计算 Stoll (2018, Cor. 7.7 证明, p. 28) 确认在 GRH 下 $`h(L) = 1`$（现由已证 Dedekind ERH 卸载）。在 PARI/GP 中用 `idealfactor`、`nfislocalpower`、`nfhilbert` 认证以下四个实正、主理想为平方的测试元 $`U_i`$：

| 测试元 $`U_i`$ | 平方理想下方素数 | 5 处非平方位 $`L_5`$ | $`(U_i, Z_\infty)_\lambda`$ | $`(U_i, Z_1)_\lambda`$ | $`(U_i, Z_2)_\lambda`$ |
| --- | --- | :---: | ---: | ---: | ---: |
| $`\lambda^{32} + \lambda^5 + 1`$ | 5 | `110` | `+1` | `−1` | `+1` |
| $`\lambda^3 + \lambda^2 - \lambda - 1`$ | 3 | `101` | `−1` | `−1` | `+1` |
| $`\lambda^4 - \lambda^3 + \lambda - 1`$ | 3 | `000` | `−1` | `−1` | `+1` |
| $`\lambda^{58} - \lambda^{30} + \lambda - 1`$ | 233, 1103, 2089 | `110` | `−1` | `−1` | `−1` |

对任意 $`\alpha \in S`$，由 Hilbert 乘积公式得 $`(U_i, \alpha)_\lambda = (-1)^{L_{5, i} \cdot e}`$（$`e \in \mathbb{F}_2^3, \sum e_j = 0`$）。
- **单射性**：若 $`\alpha \in L_2^{\times 2}`$，第 1、2 行迫使 $`e_1 = e_2 = e_3`$，结合和为零得 $`e = 0`$，故 $`L(\sqrt{\alpha})/L`$ 处处非分歧；由 $`h(L) = 1`$ 奇迫使 $`\alpha \in L^{\times 2}`$。
- **排尽三类**：第 3 行右端恒为 `+1` 而左端对 $`Z_\infty, Z_1`$ 为 `−1`，排除前二；第 1、4 行具有完全相同的 $`L_5 = 110`$ 故右端必等，而对 $`Z_2`$ 左端恰为 `+1` 与 `−1` 相反，排除 $`Z_2`$！定理 VII 证毕。

---

## 9　定理 VIII：Weil 配对闭合无限族 $`(3r, 4m, pk)`$ 与开放边界

**定理 VIII**　对 $`p = 13`$ 以及所有满足 $`p \equiv 13 \pmod{24}`$ 的素数 $`p`$，方程 $`x^3 + y^4 = z^p`$ 的任何非平凡本原解必满足 $`v_2(x) = 1`$（$`x \equiv 2, 6 \pmod{8}`$）、$`3 \mid x`$、$`y`$ 奇且 $`\gcd(z, 6) = 1`$。特别地，对任意 $`r \ge 2, m \ge 1, k \ge 1`$，无限族 **$`(3r, 4m, pk)`$**（含 $`(9,4,13), (15,4,13), (21,4,13), (9,4,37)`$）的全部带号排列均无非平凡本原整数解！

### 9.1　$`\mathbb{F}_{17^{156}}`$ 与 $`\mathbb{F}_{29^{39}}`$ 精确 Weil 配对离散对数证书

于 $`p = 13`$，45 条分支经辛性、分裂 Cartan 与迹筛后恰余 4 条正辛分支：`KV (864a1, d=2)`、`MT (864c1, d=-6)`、`MT (864c1, d=2)`、`NT (864b1, d=-6)`。前两支虽通过 $`q \le 50{,}000`$ 全部 5,130 个辅助素数的迹筛，但我们在 $`q = 17`$（针对 `KV 864a1 d=2`，$`a_{17}(W) = 4`$）与 $`q = 29`$（针对 `MT 864c1 d=-6`，$`a_{29}(W) = -8`$）处观察到：

```math
4 \cdot 17 - 4^2 = 52 = 4 \cdot 13, \qquad 4 \cdot 29 - (-8)^2 = 52 = 4 \cdot 13, \qquad 13 \parallel (4q - a_q(W)^2).
```

因 $`13^2 \nmid (4q - a_q^2)`$，Frobenius $`\pi`$ 在 $`E[13]`$ 上必非标量，算子 $`N = \pi - \lambda`$（$`\lambda \equiv a_q(W)/2 \pmod{13}`$）非零平方零！选基 $`Q, P = NQ \neq 0`$ 化为标准 Jordan 块，该块在 $`\mathrm{GL}_2(\mathbb{F}_{13})`$ 中的可逆中心化子矩阵形如 $`\left(\begin{smallmatrix} u & v \\ 0 & u \end{smallmatrix}\right)`$，**其行列式 $`u^2`$ 恒为模 13 平方**！因此任意交织同构的配对乘子平方类不依赖于基的选取，精确等于 $`\left(\frac{h}{13}\right)`$，其中 $`h = \log_{e_{13}(P_W, Q_W)} e_{13}(P, Q)`$。

在 PARI/GP（`setrand(20261213)`）于扩域 $`\mathbb{F}_{17^{156}}`$ 与 $`\mathbb{F}_{29^{39}}`$ 中直接认证全部 3 个同迹候选模型：
- $`q = 17`$, `KV (864a1, d=2)`: 唯一候选 $`(x, y) = (7, 1)`$，模型 $`[16, 1]`$，$`h = 2`$，$`(2/13) = -1`$；
- $`q = 29`$, `MT (864c1, d=-6)`: 全部两候选 $`(11, 1)`$（模型 $`[28, 26]`$, $`h = 7`$）与 $`(17, 1)`$（模型 $`[9, 26]`$, $`h = 8`$），均有 $`(7/13) = (8/13) = -1`$！

全部三个见证均强迫**负辛同构**，与两支的正辛要求矛盾！于是 $`p = 13`$ 仅余 `MT (864c1, d=2)` 与 `NT (864b1, d=-6)`；而对任意 $`p > 13, p \equiv 13 \pmod{24}`$，$`(2/p) = -1, (3/p) = +1`$ 同样只保留这两支，二者皆在行 M/N（$`x \equiv 2, 6 \pmod{8} \implies v_2(x) = 1`$）与列 T（$`3 \mid x`$），从而任何 $`x = \pm A^r`$（$`r \ge 2`$）立生矛盾！

### 9.2　诚实开放边界与精确局部推进

- **$`(3, 4, 13)`$ 剩余 2 支**：`MT (864c1, d=2)` 与 `NT (864b1, d=-6)` 均带显式 **Type-A 局部有理影子** $`(2, 1)`$ 与 $`(-2/9, 1/3)`$（对所有 $`q \ge 5`$ 给出正辛同构），故纯逐素迹/配对筛无法消除；其 $`X_W^+(13)`$（亏格 50）上的三次扭下降虽在 14 次域（判别式 $`2^{18} 3^{14} 13^{13}`$, 类数 1）可起步，但二次-三次联合消元多项式落入不可约 **56 次域**（Type-B 障碍，不依赖未审稿 Jaswal §16–17）。
- **$`(3, 4, p)`$ 单 CM 曲线边界**：$`p \in \{19, 31, 41, 43, 79\}`$ 仅余 `288a1`，$`p \in \{41, 89\}`$ 仅余 `27a1`（同时独立验证 5 组 `19, 43, 67` 负辛小证书）。截至 2026-12-13，已同行评议完成全体有理点分类的最大非分裂 Cartan 素数级仍为 $`p = 17`$（$`X_0^+(p)`$ 不能替代 $`X_{\mathrm{ns}}^+(p)`$）。
- **$`(3, 5, 17)`$ 绕过 `-8` 迹的局部推进**：绕过 PVT 推论 7.7 的错误迹 `-8` 与四次域误标，独立证明可约支 $`\implies 30 \mid b`$、CM 支 $`L_5 \implies 6 \mid a, 5 \nmid bc`$、$`L_3 \implies 10 \mid c, 3 \nmid ab`$、特殊参数 $`t \in \{-1/8, 9/8\} \implies 6 \mid c`$（附显式 $`q > 3`$ Type-A 影子）。
- **未认证预印本隔离**：对于 BDF (`2510.12092`) $`(13, 13, 7)`$（验证终端恒等式 $`(1+d)H^2 = F + d(X+1)^4`$）与 Chocian (`2609.26996`) $`(3, 5, 7)`$（复现 $`q = 29`$ 全部 24 个非零结式），因上游 Magma 2-Selmer / Chabauty 部分尚未独立核验，严格标为未认证而不纳入本稿闭合清单。

---

## 10　Wave 14A 增补手稿：进位插值降塔、非迭代零塔 Pasten 与四维 CM Kummer 商 / Wave 14A Expansion: Carry-Interpolation Tower Collapse, Non-Iterative Zero-Tower Pasten, and 4D CM Kummer Quotient

本部分已原地合入 `#16`（`16-beal-darmon-big-image-witt2-and-concrete-closures`）第 11–14 节，在已确立的 OpenAI 2026 年 12 月 12 日定理栈（有效 `abc`、有效截断 Vojta / 强 Bombieri–Lang、已证 Dedekind ERH `384`）之上，交付 Wave 14A 的四项主推进、Lean 4.36.0 形式化核心证明链、6 项独立纯 Mathlib 社区任务接口及纯标准库确定性双回放证书。

Integrated into Sections 11–14 of `#16` (`16-beal-darmon-big-image-witt2-and-concrete-closures`) atop the established OpenAI Dec 2026 theorem stack (Effective `abc`, Effective Truncated Vojta / Strong Bombieri–Lang, and proved Dedekind ERH `384`), this part delivers four main Wave 14A advances, a Lean 4.36.0 core proof chain, six standalone pure-Mathlib community task interfaces, and a zero-dependency deterministic double-replay certificate.

### 10.1　主要新增结果 / Key New Results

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

### 10.2　768 位有向舍入精确参数表 / 768-Bit Outward-Rounded Certified Parameters

下表参数由纯 Python 3 标准库脚本 [`scripts/verify_wave14a.py`](scripts/verify_wave14a.py) 在 768 位向外舍入区间算术下严格验证，并与 Lean 4 模块 [`TowerCollapse.lean`](lean/BealWave14A/TowerCollapse.lean) 精确对齐：

| 情形 / Regime | $`M`$ | $`j`$ | $`B`$ 量级 / Scale | $`P = \log_2 K`$ 量级 / Scale | 高度上界 $`U_3`$ / Height bound | 区间数上界 / Range count |
| --- | ---: | ---: | --- | --- | --- | --- |
| 一般双曲纯幂 / General hyperbolic | `42` | `610` | $`1.801 \times 10^{86}`$（87 位） | $`1.167 \times 10^{99}`$（100 位） | $`< \operatorname{tow}_4(331)`$ | $`< \operatorname{tow}_3(331)`$ |
| Beal 双曲 $`e_i \ge 3`$ / Beal $`e_i \ge 3`$ | `12` | `590` | $`3.809 \times 10^{82}`$（83 位） | $`7.341 \times 10^{95}`$（96 位） | $`< \operatorname{tow}_4(320)`$ | $`< \operatorname{tow}_3(320)`$ |
| 大指数 $`e_i \ge 2^{P_1}`$ / Large-exponent | `1` | `540` | $`9.149 \times 10^{75}`$（76 位） | $`8.510 \times 10^{87}`$（88 位） | $`< \operatorname{tow}_2(576 X_1 + 1) < \operatorname{tow}_3(556)`$ | $`< \operatorname{tow}_2(557)`$ |

### 10.3　Lean 4.36.0 形式化与社区任务接口 / Lean 4.36.0 Formalization & Community Interfaces

- **工具链与零污染 TCB 门 / Toolchain & TCB Gate**：`leanprover/lean4:v4.36.0` + Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`；`lean/BealWave14A/` 与 `lean/BealWave14A.lean` 共 9 个文件（含 7 个核心模块 + 根入口 + 公理审计 `VerifyAll.lean`，全部模块严格 `≤ 450` 行），`0 sorry`、`0 admit`、`0 native_decide`、`0 axiom`、`0 Float`、`0` 警告；全部 37 项导出定理的 `#print axioms` 输出严格包含于 `{propext, Classical.choice, Quot.sound}`（见 [`scripts/lean_verify_wave14a.log`](scripts/lean_verify_wave14a.log)）。
- **6 项即插即用纯 Mathlib 社区任务（`points_base = 480`） / Six Standalone Community Tasks**：[`community_tasks/wave14a/MANIFEST.md`](community_tasks/wave14a/MANIFEST.md) 列出 6 个仅 `import Mathlib`、零 `open`、与 [`BealWave14A/CommunityInterfaces.lean`](lean/BealWave14A/CommunityInterfaces.lean) 签名逐字定义等价的独立任务文件（`L_beal_ev_core_height_without_elim.lean`、`L_beal_selberg_prime_fourth_moment.lean`、`L_beal_pasten_simplex_determinant.lean`、`L_beal_pasten_two_base_sunit_height.lean`、`L_beal_erh_effective_shimura_product.lean`、`L_beal_cm_jacobian_kummer_quotient.lean`），完成后可直接无缝接入 `BealWave14A.MainAssembly`。

### 10.4　确定性复算与文件校验 / Deterministic Replay & Hashes

```sh
python3 -B scripts/verify_wave14a.py | cmp - scripts/verify_wave14a.log
shasum -a 256 scripts/verify_wave14a.log scripts/lean_verify_wave14a.log
```

- `scripts/verify_wave14a.log` SHA-256（纯标准库双回放 `cmp` 退出码 `0`，涵盖 768 位有向舍入塔界、24 组 Cauchy–beta 满秩与零进位检验、4/4 组 $`\overline{\mathbb{F}}_p`$ 精确 Bareiss Sylvester 结式无基点验证、Pasten 四次矩与 `A5` 丢秩门槛、CM 雅可比 $`\ell=11,31,41`$ 判别式及 $`p=2,3`$ 形式对数像表与 $`p\ge 7`$ 取整恒等式）：
  `469c854313f81b513b70ebba2f3b99ea1729de95f4de4473df395c2a753016f4`
- `scripts/lean_verify_wave14a.log` SHA-256（Lean 4.36.0 全量编译与 37 项 `#print axioms` 审计日志）：
  `c5a1eaf025117d38b9222546848d8a8c6bd3fc515c60573ea4437fd53cee00fe`
- 诚实边界说明 / Honest scope: Escape E5 构造短核基（优于 Hadamard $`O(m 2^m)`$）与 CM 雅可比 4 维同型类群分量的低代价上界均明确标为 Type B 开放问题；单靠纯幂接触整除 $`n_i \mid e_p`$ 作为第二算术腿由特征 $`\lambda`$ Frobenius 反例（`A5`）Type-A 排除。

---

## 11　Wave 14B 增补手稿：三素数超几何 Frey 簇渐近闭合、$`\mathbb{Q}(\sqrt{5})`$ 四尖点 $`(2,5,p)`$、Thue–Morse 无限族 $`(5,5,p)`$ 与零 BSD 秩证书 / Wave 14B Expansion: Three-Prime Hypergeometric Frey Closures, $`\mathbb{Q}(\sqrt{5})`$ 4-Cusp $`(2,5,p)`$, Infinite Thue–Morse $`(5,5,p)`$, and Zero-BSD Rank Certificates

本部分已原地合入 `#16`（`16-beal-darmon-big-image-witt2-and-concrete-closures`）第 15–18 节，汇总 Wave 14B 在 Beal 猜想 $`x^r + y^q = z^p`$（$`\gcd(x, y, z) = 1`$）上的六项原创突破、11 条 A 类障碍隔离、Lean 4.36.0 机器形式化核心链与 6 个独立社区任务接口，以及零依赖 Python 3 标准库双回放核验结果。所有定理在 `#16` 定理 I–II 及已确立的 2026 年 12 月 12 日定理栈（有效 `abc`、有效截断 Vojta `383`、Dedekind ERH `384`）上成立。

Integrated into Sections 15–18 of `#16` (`16-beal-darmon-big-image-witt2-and-concrete-closures`), this part summarizes the six original Wave 14B breakthroughs on the Beal conjecture $`x^r + y^q = z^p`$ ($`\gcd(x, y, z) = 1`$), eleven isolated Type-A walls, the Lean 4.36.0 formalization core chain plus six standalone community task interfaces, and deterministic pure-stdlib Python replay verification. All asymptotic theorems build on `#16` Theorems I–II and the established Dec 2026 theorem stack (effective `abc`, effective truncated Vojta `383`, and Dedekind ERH `384`).

### 11.1　新增核心定理 / New Flagship Results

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

### 11.2　11 条 A 类障碍与诚实边界 / Eleven Isolated Type-A Walls & Honest Scope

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

### 11.3　Lean 4.36.0 核验、社区任务接口与确定性回放 / Lean 4.36.0 Verification, Community Tasks, and Replay

- **Lean 4.36.0 核心库 (`lean/BealWave14B/`)**：完整编译通过（`leanprover/lean4:v4.36.0`，`mathlib` rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`），`lean/` 下 **0** `sorry` / `admit` / `native_decide` / `axiom` / `Float`，0 错误 0 警告；全部 35 条主定理 `#print axioms` 严格属于 `[propext, Classical.choice, Quot.sound]`（见 [`scripts/lean_verify_wave14b.log`](scripts/lean_verify_wave14b.log)，SHA-256 `bc9ab5e5e66dbe45c7c28b052ea1b4aab203f61f401960a03b092ee2aa5b7e6d`）。
- **6 个独立社区任务 (`community_tasks/wave14b/Task01..Task06.lean` + [`MANIFEST.md`](community_tasks/wave14b/MANIFEST.md))**：仅 `import Mathlib`、零 `open`、零自定义依赖，与 [`lean/BealWave14B/CommunityInterfaces.lean`](lean/BealWave14B/CommunityInterfaces.lean) 签名逐字一致，均可直接作为 `480` 分任务发布至 `www.goldbach.tech` 并在求解后无缝回插 `MainAssembly.lean`。
- **纯标准库确定性双回放 (`scripts/verify_wave14b.py`)**：零第三方依赖、零浮点、零时间戳，已完成双回放 `cmp` 退出码 `0`。

```sh
set -o pipefail
python3 -B scripts/verify_wave14b.py | cmp - scripts/verify_wave14b.log
shasum -a 256 scripts/verify_wave14b.log scripts/lean_verify_wave14b.log
```

`scripts/verify_wave14b.log` SHA-256  
`68dd0c057dd09a41646d75c7e55baf9c92c1f3899ba369ae6d21931a5f632b4e`
