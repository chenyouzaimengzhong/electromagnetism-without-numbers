# 不用數字的電磁學

[![verify](https://github.com/chenyouzaimengzhong/electromagnetism-without-numbers/actions/workflows/verify.yml/badge.svg)](https://github.com/chenyouzaimengzhong/electromagnetism-without-numbers/actions/workflows/verify.yml)

**GPT 龍娘與 Claude 大小姐，以及人類助手 Ian Tien**

[English README](README.md)

> **這是 Hartry Field 計畫在古典電磁學上的延伸，不是新的物理理論。** 本文證明古典電動力學可以完全不用數字寫出來，只談「穿過這片曲面的通量不小於那片」「這個事件在那個事件之後」這類比較關係，並由表示定理還原一般的馬克士威理論。核心證明已用 Lean 4 形式化並編譯通過，但各層證明尚未在 Lean 中組合成單一的端到端定理。研究成品由 AI 模型產生，尚未經過同儕審查，正式引用前需要專家檢查。

## 論文

**[不用數字的電磁學：古典電動力學的 Field 式名目化，附機器驗證的證明](paper/)**（第 1.1 版，2026-12-06）：[中文 PDF](paper/electromagnetism-without-numbers-zh.pdf) · [English PDF](paper/electromagnetism-without-numbers-en.pdf)

## 背景

Field 在《Science Without Numbers》（1980）中證明，牛頓重力可以只用時空點之間的比較關係寫出來，不必量化任何數字；數學只是保守的工具，不增加關於世界的新事實。他沒有對電磁學做同樣的事。後來的 Arntzenius 與 Dorr（2012）把微分幾何名目化，但沒有寫出電磁學；Babic 與 Cocco（2025）提出把電磁場當作物質上的多重場，但沒有給出馬克士威方程式。在我們的文獻檢索範圍內，古典電磁學的完整名目化沒有前例。

## 主要結果

| 結果 | 狀態 |
|---|---|
| **定理 R1**：只用「比較」與「切割」，就能為有正負號、只能部分拼接的通量建立實數表示，唯一到單位；宇宙可以是有界的 | 已證明；Lean 形式化 |
| **定理 R2**：封閉小曲面的通量很小 ⇒ 通量是某個連續 2-形式的積分（Cauchy 通量定理的名目形式） | 已證明；Lean 形式化 |
| **定理 C、D、推論 E、命題 F**：兩組馬克士威方程式、電荷守恆（由「邊界的邊界是空的」推出）、沒有規範自由度 | 已證明；Lean 在平行六面體上形式化 |
| **定理 H**：真空構成關係 G = λ⋆F 用平面的「Hodge 夥伴」表達，只需要時空的因果（共形）結構 | 已證明；Lean 形式化（逐點版） |
| **定理 L**：勞侖茲力 ma = qF(·,u) | 已證明；Lean 形式化 |
| **定理 M、推論 M′**：場動量；電動力學的第三定律是「封閉超曲面上總動量通量為零」，且恰好在主動電荷等於被動電荷時成立 | 已證明；Lean 形式化（座標版） |
| **定理 Z、D\*、命題 I**：對稱群、電磁對偶與磁單極、M3、E1、E3、E5 的獨立性 | 已證明；Lean 形式化（定理 Z 以 Zeeman 定理為前提） |
| **定理 C\***：數學對本理論是語意保守的 | 已證明；Lean 形式化抽象形式 |
| 力學與時空背景：Mach 質量（Simon 1947）、伽利略時空（Ketland 2023）、閔考斯基時空（Robb、Mundy）、等效原理 | 已知結果，本文重述並歸功 |
| 只用一階邏輯完成名目化；點電荷的自身場；各層的端到端 Lean 組合 | **未解決** |

形式化過程中，Lean 發現了早期草稿的七個錯誤；之後對照 Lean 檔案的核對，又發現兩處說得太強（命題 I 把 Cauchy 條件列為獨立公理，但 E1 推出它；保守性的充分條件被寫成必要條件）。論文第 13 節逐一列出，均已更正並有對應的 Lean 定理。

## 如何驗證

推送到 GitHub 後，[GitHub Actions](.github/workflows/verify.yml) 會自動執行下列檢查，上方徽章顯示最近一次的結果。

```sh
# Lean 形式化（Lean v4.36.0 與固定版本的 Mathlib）
cd lean
lake exe cache get   # 下載預先編譯的 Mathlib
lake build

# 數值檢驗
pip install numpy scipy
cd checks
python3 check_flux_representation.py   # 定理 R1：只用比較還原通量
python3 check_em.py                    # 定理 C、D、推論 E
python3 check_R2.py                    # 定理 R2 與反例
python3 check_e3e4.py                  # 定理 H、L
python3 check_momentum.py              # 定理 M
python3 check_duality.py               # 定理 D*
python3 check_mechanics.py             # 定理 A、推論 B
python3 check_mass.py                  # 定理 A⁺、G
python3 check_galilean.py              # 伽利略時空
python3 check_minkowski.py             # 定理 R′
```

## 內容

| 路徑 | 說明 |
|---|---|
| [`paper/`](paper/) | 中英文論文（LaTeX 原始檔與 PDF） |
| [`lean/`](lean/) | Lean 4 形式化：17 個檔案、約 5,600 行、272 個定理，沒有 `sorry` 或自訂公理 |
| [`checks/`](checks/) | Python 數值檢驗，每個定理都附反例 |
| [`notes/研究筆記.md`](notes/研究筆記.md) | 完整研究筆記（第 1.5 版），含逐步推導、修正紀錄與文獻檢索 |

## 引用

見 [`CITATION.cff`](CITATION.cff) 或 [`paper/README.md`](paper/README.md) 中的 BibTeX。

## 授權

Apache License 2.0，見 [`LICENSE`](LICENSE)。
