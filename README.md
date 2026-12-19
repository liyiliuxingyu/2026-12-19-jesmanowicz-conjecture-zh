# Jeśmanowicz 猜想的三个证明（中文译本 + Lean 4 源码）

本仓库收录三篇关于 Jeśmanowicz 猜想的证明的中文严谨译本：两篇 Hexagon 预印本（2612.02877、2612.03352）与 Letian Cheng 的 alphaXiv 预印本（2612.jesmanowicz）。全书按默认 `ctexbook` 格式排版，并附相关文献、两个 Lean 4 代码仓库的完整副本及中文注释摘录。

## 交付物

- `deliverable/Jeśmanowicz猜想的三个证明-中文译本.pdf`（92 页，XeLaTeX 编译）
- `deliverable/Jeśmanowicz猜想的三个证明-中文LaTeX源码.zip`
- `deliverable/Jeśmanowicz猜想的三个证明-Lean4源代码.zip`
- `main.pdf`（与交付 PDF 相同，便于直接查看）
- 根目录下的完整可编译 LaTeX 源码
- `lean4/`：`openai/math` 固定提交下的 Lean 4 源码树
- `lean-jsm/`：Letian Cheng 的 `jesmanowicz-lean` 仓库固定提交副本

## 三篇原文

1. Yunbo Tian, Ren Hu, Pan Lian, *A spectral proof of Jeśmanowicz's conjecture*, Hexagon `2612.02877v1`, 2026-12-16，CC BY 4.0。
   <https://hexagonmath.org/2612.02877>
2. Caiwu Gu, *Proof of Jeśmanowicz's conjecture*, Hexagon `2612.03352v1`, 2026-12-17，CC BY 4.0。
   <https://hexagonmath.org/2612.03352>
3. Letian Cheng, *A Proof of Jeśmanowicz's Conjecture*, alphaXiv `2612.jesmanowicz`, 2026-12-16。
   <https://www.alphaxiv.org/abs/2612.jesmanowicz>

译文分别作为第一章、第二章、第三章。各章定理、公式与交叉引用采用书内统一编号；原文标签与编号公式均予保留（第二章、第三章的标签分别加 `p2:`、`p3:` 前缀以避免冲突）。

## 新增文献

下列文献已纳入参考文献与附录 C，并在正文或附录中给出中文题名与摘要译文：

- OpenAI 数学仓库：<https://github.com/openai/math>
- R. Styer, *At most one solution to $a^x+b^y=c^z$ for some ranges of $a,b,c$*, 2024：<https://doi.org/10.3336/gm.59.2.02>
- M.-J. Deng, G. L. Cohen, *On the conjecture of Jesmanowicz concerning Pythagorean triples*, 1998：<https://doi.org/10.1017/S0004972700031920>
- G. Soydan, M. Demirci, I. N. Cangül, A. Togbé, *On the conjecture of Jeśmanowicz*, 2017：<https://arxiv.org/abs/1706.05480>
- M. Le, R. Scott, R. Styer, *A Survey on the Ternary Purely Exponential Diophantine Equation $a^x+b^y=c^z$*, 2018：<https://arxiv.org/abs/1808.06557>
- T. Miyazaki, I. Pink, *Number of solutions to a special type of unit equations in two variables*, 2020：<https://arxiv.org/abs/2006.15952>
- D. Goel, *Pillai's (1936) conjecture proved without abc; Sierpiński's (1970) question settled*, 2026：<https://hexagonmath.org/pdf/2612.02411v1>
- Letian Cheng 的 Lean 4 仓库：<https://github.com/LetianCheng-Math/jesmanowicz-lean>

## 目录结构

- `main.tex`：主文件，`\documentclass{ctexbook}`（默认格式）。
- `p1_1.tex`–`p1_8.tex`：第一章（2612.02877）。
- `p2_1.tex`–`p2_4.tex`：第二章（2612.03352）。
- `p3_1.tex`–`p3_3.tex`：第三章（alphaXiv:2612.jesmanowicz）。
- `lean_appendix.tex`：附录 A，OpenAI 的 Lean 4 声明摘录与中文注释。
- `lean_jsm_appendix.tex`：附录 B，Letian Cheng 的 Lean 4 验证代码摘录与中文注释。
- `refs_appendix.tex`：附录 C，原始论文、代码仓库与相关文献的来源及中文说明。
- `bibliography.tex`：三篇论文及相关文献的合并参考文献（24 条）。
- `sources/`：两篇 Hexagon 原文的 LaTeX 源与第二篇的辅助计算脚本，以及全部来源链接。
- `lean4/`：`openai/math` 提交 `d8a83e95f2784780115951f4e26343f0de305676` 的 `lean/` 目录副本，含 Beal 证明的完整 Lean 子树（655 个 `.lean` 文件）及 Comparator 配置，共 659 个 `.lean` 文件；Apache 2.0，见 `lean4/LICENSE`。
- `lean-jsm/`：`LetianCheng-Math/jesmanowicz-lean` 提交 `5acd9f994ed86600b564fc9e5b23faa9557f1ef7` 的完整副本，25 个 `.lean` 文件及数值验证代码；上游未声明许可证。

## Lean 4 代码

- `lean4/`：OpenAI 的 Lean 4 开发，附录 A 摘录了其中与循环高度不等式相关的声明。原论文说明：Jeśmanowicz 方程的特殊化与论文中的计算性证明没有在 Lean 中形式化；Lean 开发提供的是所引用的外部结果。
- `lean-jsm/`：Letian Cheng 的配套形式化与数值检验代码，附录 B 给出带中文注释的摘录。预印本称 `JesAudit.jesmanowicz` 有四个显式假设（含 Beal 定理）；当前固定提交已移除 Beal 假设，使用 `DihedralInput`、`SeriesInput`、`RootCoverage` 三个显式假设。
- 附录 B 的非注释代码行已与固定提交源码逐行核对；`lean4/` 中所引的 11 个文件已逐字节核对。
- 本仓库未在本机重新编译这两个 Lean 4 项目；它们用于源码对照与复现。

## 编译 LaTeX

需要 TeX Live（`xelatex`、ctex、amsmath、amssymb、amsthm、booktabs、enumitem、listings、hyperref）与 Fandol 中文字体；附录 A、B 的代码环境使用 DejaVu Sans Mono。

在本目录运行（建议运行三遍，或以日志中不再出现 `Rerun` 提示为准）：

```sh
xelatex main.tex
xelatex main.tex
xelatex main.tex
```

## 核对摘要

- 三篇论文的编号公式分别为 23、10、17 个，均与原文一致；原文标签全部保留，全书 108 个不同的 `\ref`/`\eqref` 引用均可解析。
- 全书 84 处 `\cite` 引用覆盖全部 24 条参考文献，包含本任务列出的全部文献链接。
- 数值常量、表格数据与不等式方向已逐节对照原文核对；新增第三篇与附录 B、C 亦经独立校对。
- 洁净目录 XeLaTeX 编译：0 error、0 undefined reference/citation、0 overfull hbox、0 缺字；保留 2 条 fontspec 字体脚本提示与若干 underfull vbox。
- 附录 B 的 6 段 Lean 代码已与固定提交 `5acd9f9` 逐行核对，非注释代码行未改写。

## 使用边界

译文供研究参考；数学正确性与优先权以英文原文为准。本仓库未对论文的数学结论作独立审稿，也未重新编译 Lean 4 形式化库。

原论文文本采用 CC BY 4.0；`lean4/` 下的 OpenAI 源码采用 Apache License 2.0（见 `lean4/LICENSE`）；`lean-jsm/` 上游未声明许可证。
