# Uniform small points on the projective line · Lean 4

Lean formalization of the main theorem, corollaries and variants of [*Uniform small points for rational maps on the projective line via higher abc*](https://github.com/yutongzhang-scu/uniform-small-points) by Yutong Zhang and Yaoran Yang. The main result uses the proof of sharp higher abc from [openai/math](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean). The final statement has no abc hypothesis. Section 6.1 uses a geometric point model of the moduli quotient with locally homogeneous coordinates. A scheme-level GIT construction is outside the scope of this formalization.

## 主结论

对任意整数 $d\ge 2$ 和 $D\ge 1$，存在只依赖于 $d,D$ 的 $\delta>0$ 和整数 $M\ge 1$。对每个满足 $[K:\mathbb Q]\le D$ 的数域 $K$ 和每个次数为 $d$ 的 $f\in K(z)$，记

$$
\mathcal H_K(f)=1+\min_{\gamma\in\mathrm{PGL}_2(K)} h(\gamma f\gamma^{-1}),
\qquad
\widehat h_f(x)=\lim_{n\to\infty}d^{-n}h(f^n(x)).
$$

则下列集合有限，且满足

$$
\left\lvert
\left\lbrace x\in\mathbb{P}^1(K)\mid
\widehat{h}_f(x)\le\delta\mathcal{H}_K(f)
\right\rbrace
\right\rvert\le M,
\qquad
\left\lvert\mathrm{Pre}(f,K)\right\rvert\le M.
$$

每个游荡点还满足 $\widehat h_f(x)>\delta d^{-M}\mathcal H_K(f)$。两条推论与主定理共用同一对常数。与论文相同，证明给出存在性，未计算具体的 $\delta,M$。

## 如何检查

安装 [elan](https://github.com/leanprover/elan) 和 Git，在包含 `lakefile.toml` 的项目根目录运行以下命令。首次构建需要联网下载工具链、Mathlib 及其他固定版本的依赖。项目已包含需要的 OpenAI Lean 源码。全量编译需要较长时间，Windows 下建议使用较短的目录路径。

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

如只需要验证论文在高阶 abc 前提下的证明，可运行 `lake build UniformSmallPoints.Paper`。如需检查最终陈述，可在 Lean 文件中使用以下命令。

```lean
import UniformSmallPoints

#check UniformSmallPoints.paper
#check UniformSmallPoints.theorem_1_1_and_corollary_1_2
#check UniformSmallPoints.ratFunc_small_points
#print axioms UniformSmallPoints.theorem_1_1_and_corollary_1_2
```

本次编译使用 Lean 4.34.1。Mathlib 固定在 `d13f23b723b8a846827a245b89c10fc7d3f11612`。完整依赖版本见 [lake-manifest.json](lake-manifest.json)。

[构建记录](verification/build.txt)显示 Lake 构建成功。[审计脚本](Audit.lean)检查了 `UniformSmallPoints` 命名空间下的 912 个定理声明，含 Lean 自动生成的声明。主定理、推论和上游高阶 abc 的公理依赖均为 `propext`、`Classical.choice`、`Quot.sound`，不含 `sorryAx`。详见[审计结果](verification/axioms.txt)。额外的 `leanchecker --fresh` 全依赖重放提前停止，未列为已通过的检查。机器检查针对形式化陈述，论文与形式化定义之间的对应关系仍可供人工复核。

## abc 在证明中的作用

[Paper.lean](UniformSmallPoints/Paper.lean) 保留论文的条件版 `paper`。在 [OpenAI.lean](UniformSmallPoints/OpenAI.lean) 中，`openAI_sharp` 的证明项直接引用 [sharp_higher_abc](OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean)。[HigherABC.lean](UniformSmallPoints/HigherABC.lean) 中的 `SharpHigherABC.bounded` 取基域 $\mathbb Q$、$b=D$、$\varepsilon=u=1$，得到论文第 2 节所需的不等式。最终入口把这条证明传给条件版。证明仍然使用高阶 abc，调用最终定理时无需另行假设它成立。

## 论文与源码对应表

下列声明位于 `UniformSmallPoints` 命名空间。可从[最终入口](UniformSmallPoints/OpenAI.lean)向下追踪。

| 论文内容 | Lean 声明或源码 |
| --- | --- |
| 引言中的两个三次映射 | [Cubic](UniformSmallPoints/Cubic.lean) 中的 `both_minimal`、`fixed_counts`、`not_conjugate`、`conjugate_over` |
| 定理 1.1，推论 1.2 | [Main](UniformSmallPoints/Main.lean) 中的 `uniform_small_points`、`UniformBound.consequences`，以及 [OpenAI](UniformSmallPoints/OpenAI.lean) 中的 `theorem_1_1_and_corollary_1_2`、`ratFunc_small_points` |
| 引理 2.1 | [ramification](UniformSmallPoints/Ramification.lean) |
| 命题 3.1 | [configuration](UniformSmallPoints/Configuration.lean) 与 `proposition_3_1`，系数为 $8/k$ 和 $48$ |
| 引理 3.2、3.3 | [shared](UniformSmallPoints/Shared.lean) 与 [exception](UniformSmallPoints/ExceptionalHeight.lean) |
| 引理 4.1 | [Model](UniformSmallPoints/Model.lean) 的 `RatMap.good_mag`、`RatMap.comparison` 和 [BadReduction](UniformSmallPoints/BadReduction.lean) 的 `RatMap.bad_weight` |
| 命题 4.2 | [RatMap.determinant](UniformSmallPoints/DetError.lean)，适用范围为 $m\ge d$ |
| 引理 5.1 | [RatMap.lower_configuration](UniformSmallPoints/Lower.lean)，结合 [插值](UniformSmallPoints/Interpolation.lean) 与 [下降](UniformSmallPoints/Descent.lean) |
| 推论 6.1 | `corollary_6_1`、[几何点坐标](UniformSmallPoints/Moduli.lean)、[局部最小结式](UniformSmallPoints/Resultant.lean) 和 [有理最小结式](UniformSmallPoints/RationalResultant.lean) |
| 第 6.2 节 | `relative_degree`、`relative_degree_lang`，见 [Degree](UniformSmallPoints/Degree.lean) 和 [GeometricLang](UniformSmallPoints/GeometricLang.lean) |
| 第 6.3 节 | [fixed_field_algebraic](UniformSmallPoints/Weak.lean)，保留该节研究的较弱假设 `SublinearABC` |
| 命题 6.2 | `proposition_6_2`，先选择 $\delta,M$，再对每个 $u>0$ 选择 $A$ |

## 定义和证明范围

- [RatFunc](UniformSmallPoints/RatFunc.lean) 从 Mathlib 的约分有理函数构造齐次表示，次数取分子与分母次数的最大值。映射模型要求 Sylvester 行列式非零。[Lifts](UniformSmallPoints/Lifts.lean) 证明齐次表示的比例唯一性和局部本原表示的最小值公式。
- [Projective](UniformSmallPoints/Projective.lean) 将 `PLine K = Option K` 与 Mathlib 的 `Projectivization K (Fin 2 → K)` 对应。`none` 表示无穷远点。`projective_limit` 证明极限收敛，`least_height` 证明最小值可达，`projective_conclusions` 将两个计数和游荡点下界一并转移。可将 `uniform hd hD` 给出的界代入该定理。
- 部分证明采用等价的推导。第 3 节交换样本与参照点来控制平均高度，主线直接控制避开例外集后保留的高度。引理 3.3 的原始不等式也单独证明。第 4 节使用齐次形式的线性张成证明 Baker 基的性质。
- 第 6.1 节的 `Moduli d` 是代数闭包上的共轭商。`ModuliCoordinates` 要求给定的射影坐标在系数空间上局部由齐次多项式表示。由诺特性提取有限覆盖，再证明高度估计。此处未构造概形意义的模空间或 GIT 商，也未形式化从任意概形局部闭浸入到这套坐标数据的转换。

## 来源与许可

本项目使用 AI 辅助将原论文的陈述与论证改写成 Lean 代码，补充了高阶 abc 证明的直接接入及表示相容性证明。

- 原论文 © 2026 Yutong Zhang、Yaoran Yang。[论文仓库](https://github.com/yutongzhang-scu/uniform-small-points)，2026 年 12 月 13 日版本，文件 `Uniform_Small_Points_AMS.tex`，Git SHA-256 提交 `bf23396d98482b729b843a449d283732fe302457353e9eb95db96cb25290d140`。原文依 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 授权，见[原许可声明](LICENSE-paper.txt)。
- [OAI](OAI/) 收录 [OpenAI 数学库](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI) 中高阶 abc 所需的 883 个 Lean 源文件，沿用 [Apache 2.0](OAI/LICENSE)。打包时已逐文件核对上游 Git 对象，见[来源记录](verification/sources.txt)。Mathlib 由 Lake 下载，沿用其上游许可。

