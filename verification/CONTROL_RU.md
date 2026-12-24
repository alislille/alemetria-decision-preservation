# Контрольная проверка P102 — 24.12.2026
Исходный архив P102_Lean_v1.0.zip, SHA-256 bbe809b765042a9b0ac076331909cec99e3cf8ff4e34db931cce3311316db533.
Локальный исходный P102_RU_v14.pdf, SHA-256 4ef96e8f921ad58471403383093002b2d987d9923e7c06032114d1ccd5318125, совпадает с закреплённой редакцией в pins/versions.txt.
Исходники src/* и оригинальные скрипты не редактировались. Исходный SHA256SUMS проверен до запуска.
Команда: PATH=<Lean 4.33.1>/bin:$PATH MATHLIB_ROOT=<проверенный Mathlib v4.33.1> bash check.sh --fresh.
Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, manifest SHA 1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03. SHA архивов Lean и Mathlib совпали с pins/versions.txt.
12 файлов в пустом каталоге результатов, 39 публичных теорем, 17 приватных лемм. Повторный replay 11 модулей и fresh Decisions: PASS. Контроль неверного доказательства: отклонено, код 1. Весь check.sh --fresh: код 0.
Границы: основная теорема 1 и следствие decision_threshold, не все утверждения препринта. 
