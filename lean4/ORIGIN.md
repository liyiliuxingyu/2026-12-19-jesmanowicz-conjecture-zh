# Lean 4 源码来源

本目录是 `openai/math` 仓库提交 `d8a83e95f2784780115951f4e26343f0de305676` 中 `lean/` 目录的原样副本，用于与中文译本附录 A 对照。

- 仓库：<https://github.com/openai/math>
- 提交：`d8a83e95f2784780115951f4e26343f0de305676`
- 上游目录：<https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean>
- 许可证：Apache License 2.0，见 `LICENSE`。

## 内容

- `OAI/NumberTheory/Beal/`：Beal 猜想的完整 Lean 4 子树，655 个 `.lean` 文件。
- `ComparatorChallenges/`：Comparator 目标与配置。
- `OAI.lean`、`lakefile.lean`、`lake-manifest.json`、`lean-toolchain`、`formalization.yaml`、`docs/` 等构建与说明文件。
- 整个目录共 659 个 `.lean` 文件。

## 与译本的关系

译本附录 A 摘录并中文化注释了其中 6 段关键声明。附录所引的 11 个文件已与上述固定提交的源码逐字节核对。

原论文说明：Jeśmanowicz 方程的特殊化与论文中的计算性证明没有在 Lean 中形式化；Lean 开发提供的是所引用的循环高度不等式等外部结果。

本仓库未在本机重新编译该 Lean 4 库。
