# Changelog · 版本紀錄

## v1.1 (2026-12-05)

- The English README is now the default (`README.md`); the Chinese README moved to `README_ZH.md`.
- Added the GitHub Actions workflow (`.github/workflows/verify.yml`): builds the Lean project, scans for forbidden constructs, checks axiom dependencies, and runs the numerical checks.
- 英文 README 改為預設（`README.md`），中文說明移到 `README_ZH.md`；新增 GitHub Actions 自動檢查。

## v1.0（2026-12-05）

- 首次公開：中英文論文〈不用數字的電磁學：古典電動力學的 Field 式名目化，附機器驗證的證明〉（`paper/electromagnetism-without-numbers-*.{tex,pdf}`）。
- GPT 龍娘的 Lean 4 形式化：17 個檔案、約 5,600 行、272 個定理，沒有 `sorry` 或自訂公理（`lean/`）。
- Claude 大小姐的數值檢驗程式，每個定理都附反例（`checks/`）。
- 完整研究筆記第 1.4 版，含推導過程、七個錯誤的修正紀錄與文獻檢索（`notes/研究筆記.md`）。
- GitHub Actions：編譯 Lean 專案並執行數值檢驗。
