# Автономная формализация (Lean 4.36.0)

Требуются elan, Git, Python 3 и доступ к репозиториям/кэшу Mathlib при первой сборке. Из этой директории:

    lake exe cache get
    lake build
    lake env lean AxiomAudit.lean > axiom-replay.log
    python3 audit_axioms.py AxiomAudit.lean axiom-replay.log
    lake env leanchecker -v Audit
    lake env leanchecker -v Residue

Не делайте lake update для повтора: lake-manifest.json фиксирует все 9 ревизий (включая mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842). В results/ лежат журналы сборки, аксиом и replay; сборка выполнена в отдельной директории с уже доступным кэшем закреплённых пакетов. Загрузка на полностью чистом внешнем хосте не проверена.

Файлы formal_proofs/Audit.lean и Residue.lean перенесены побайтно из сохранённой сессии 14.12.2026. AxiomAudit.lean перечисляет 21 декларацию с полными именами. Декларация `Cube.dichotomy` относится к целочисленному кубу, а `Gap.doubling` использует отдельную модель двух различных чтений. В `Residue.lean` доказаны периоды заданных функций остатков. Ссылки на декларации собраны в [корневом README](../README.md#воспроизведение).
