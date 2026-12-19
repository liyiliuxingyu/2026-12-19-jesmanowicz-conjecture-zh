# Jeśmanowicz 猜想的两个证明（中文译本 + Lean 4 源码）

本仓库收录 Hexagon 两篇关于 Jeśmanowicz 猜想的预印本的中文严谨译本，按默认 `ctexbook` 格式排版，并附 OpenAI 的 Lean 4 开发源码（固定提交）供对照。

## 交付物

- `deliverable/Jeśmanowicz猜想的两个证明-中文译本.pdf`（68 页，XeLaTeX 编译）
- `deliverable/Jeśmanowicz猜想的两个证明-中文LaTeX源码.zip`
- `deliverable/Jeśmanowicz猜想的两个证明-Lean4源代码.zip`
- `main.pdf`（与交付 PDF 相同，便于直接查看）
- 根目录下的完整可编译 LaTeX 源码
- `lean4/`：`openai/math` 固定提交下的 Lean 4 源码树

## 两篇原文

1. Yunbo Tian, Ren Hu, Pan Lian, *A spectral proof of Jeśmanowicz's conjecture*, Hexagon `2612.02877v1`, 2026-12-16，CC BY 4.0。
   <https://hexagonmath.org/2612.02877>
2. Caiwu Gu, *Proof of Jeśmanowicz's conjecture*, Hexagon `2612.03352v1`, 2026-12-17，CC BY 4.0。
   <https://hexagonmath.org/2612.03352>

译文分别作为第一章、第二章。各章定理、公式与交叉引用采用书内统一编号；原文标签与编号公式均予保留（第二章的标签加 `p2:` 前缀以避免与第一章冲突）。

## 目录结构

- `main.tex`：主文件，`\documentclass{ctexbook}`（默认格式）。
- `p1_1.tex`–`p1_8.tex`：第一章（2612.02877）。
- `p2_1.tex`–`p2_4.tex`：第二章（2612.03352）。
- `lean_appendix.tex`：附录 A，从 Lean 4 源码摘录的 6 段声明与定义，注释为中文。
- `bibliography.tex`：两篇论文合并并去重后的参考文献。
- `sources/`：两篇原文的 LaTeX 源与第二篇的辅助计算脚本，来自 Hexagon 源码包（CC BY 4.0）。
- `lean4/`：`openai/math` 提交 `d8a83e95f2784780115951f4e26343f0de305676` 的 `lean/` 目录副本，含 Beal 证明的完整 Lean 子树（655 个 `.lean` 文件）及 Comparator 配置，共 659 个 `.lean` 文件；Apache 2.0，见 `lean4/LICENSE`。

## Lean 4 代码

`lean4/` 是 `openai/math` 仓库固定提交 `d8a83e95f2784780115951f4e26343f0de305676` 中 `lean/` 目录的原样副本。附录 A 所引的 11 个文件已逐字节核对该提交的源码；`lean4/OAI/NumberTheory/Beal/` 为该提交的完整 Beal 子树。

说明：

- 本仓库未在本机重新编译 Lean 4 库；`lean4/` 用于源码对照。
- 原论文明确说明：本方程的特殊化与文中的计算性证明没有在 Lean 中形式化；Lean 开发提供的是所引用的循环高度不等式。

## 编译 LaTeX

需要 TeX Live（`xelatex`、ctex、amsmath、amssymb、amsthm、booktabs、enumitem、listings、hyperref）与 Fandol 中文字体；附录 A 的代码环境使用 DejaVu Sans Mono。

在本目录运行（建议运行三遍，或以日志中不再出现 `Rerun` 提示为准）：

```sh
xelatex main.tex
xelatex main.tex
xelatex main.tex
```

## 核对摘要

- 原文 89 个 `\label` 全部保留；85 个不同的 `\ref`/`\eqref` 引用全部解析。
- 编号公式：第一篇 23 个、第二篇 10 个，均与原文一致；theorem / lemma / proposition / proof 环境数量与原文一致。
- 引用：两篇共 41 处 `\cite`，引用键全部保留；参考文献合并去重后 15 条。
- 数值常量、表格数据与不等式方向已逐节对照原文核对。
- 洁净目录 XeLaTeX 编译：0 error、0 undefined reference/citation、0 overfull hbox、0 缺字；保留 2 条 fontspec 字体脚本提示与 7 条 underfull vbox。
- 书末附录 A 的 6 段 Lean 代码已与固定提交源码逐行核对，非注释代码行未改写。

## 使用边界

译文供研究参考；数学正确性与优先权以英文原文为准。本仓库未对论文的数学结论作独立审稿，也未重新编译 Lean 4 正式化库。

原论文文本采用 CC BY 4.0；`lean4/` 下的 OpenAI 源码采用 Apache License 2.0（见 `lean4/LICENSE`）。
