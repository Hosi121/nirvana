# C fixtures

機械語へのコンパイルとnative実行の参照に使うC11ソースです。
元Cを実行結果の正本とし、自作デコーダから得たIRと、再コンパイルした生成Cを照合します。

## ファイル

| パス | 内容 |
| --- | --- |
| `cases/*.c` | 基本の分岐・ループ・演算・メモリアクセス |
| `cases.tsv` | fixture ID、手書きIRとの対応、特徴 |
| `recovery/*.c` | 幅、alias、添字、複数入口、途中脱出、変数の再利用 |
| `evaluation/*.c` | [固定corpus](../../docs/evaluation.md)の構造・整数演算・メモリ回復を比較する入力 |
| [`algorithms/*.c`](algorithms/README.md) | BFS・DFS・リングキュー・連結リスト・二分探索木 |
| [`input-breadth/*.c`](input-breadth/README.md) | 密なswitch、負の下限、入れ子のジャンプテーブルを含むリンク済みELF |
| [`dispatch-programs/*.c`](dispatch-programs/README.md) | 分類表、状態機械、stack再利用によるdispatchと実行境界の比較 |
| [`stripped-modules/*.c`](stripped-modules/README.md) | 別翻訳単位・関数ポインタ・strip後の関数範囲と呼出し |
| `bzip2-buffer/*.c` | bzip2 1.0.8の元ライブラリと、外部呼出しごとに一時停止する生成Cの全バッファ解凍テスト |
| `types/*.c` | フィールド・配列・メモリ経由のポインタ型候補を検査する専用ABIの入力 |
| `division-runtime.c` | 32/64-bit・符号あり／なしの実行時の商と剰余 |
| `inputs.tsv` | IDと4個の入力状態ワード |
| `golden.tsv` | 手計算した返り値と最終状態の期待値 |
| `fixture.h` | 共通の関数宣言 |
| `harness.c` | 標準入力から状態を読み、返り値と最終状態を出力 |
| `helpers.c` | 外部呼出しを残すfixture用の別翻訳単位 |
| `value-lifetimes.c` | O0/O2のループ・分岐・関数呼出しを含む値追跡用の独立した実行ファイル |
| `value-swap.c` | O0/O2の変数の入替えと、機械語から局所変数Cへの復元 |

共通インターフェースは`uint64_t fixture(uint64_t state[4])`です。
演算はunsigned 64-bitの折返しを許し、添字とループ回数は小さな範囲に制限しています。
fixtureの特徴は元Cの分類です。最適化後の命令列とCFGは、各コンパイル結果から検査します。

## 実行検査

Rustと`cc`で呼べるC11コンパイラを使います。

```sh
cargo test --test end_to_end native_c::
cargo test --test end_to_end machine_pipeline:: -- --nocapture
cargo test --test end_to_end recovery_fixture:: -- --nocapture
cargo test --test end_to_end algorithm_fixtures:: -- --nocapture
cargo test --test end_to_end divide_compiler:: -- --nocapture
NIRVANA_CLANG=clang-18 cargo test --test end_to_end divide_compiler::clang_ -- --ignored --nocapture
```

`native_c`は元CのO0/O2と手計算の期待値、対応する手書きIRを比較します。
`machine_pipeline`はELFから得た機械語を入口にし、`recovery_fixture`は追加の回復例を検査します。
返り値と状態に加え、readable CとIRではゲストメモリ全体のdigestも照合します。
固定seedによる追加ソースの生成は[generated_recovery.rs](../end_to_end/generated_recovery.rs)にあります。
`divide_compiler`は`NV_BITS`・`NV_SIGNED`で4形式をビルドし、ゼロ除算・signed overflowをC側で分岐します。
命令自身の#DEとRAM faultの順序は[命令単位の比較](../module/module_divide.rs)で検査します。

## オブジェクトと参照結果を保存する

```sh
python3 tools/build_fixtures.py --case diamond --opt O2
```

`target/c-fixtures/cc-0/O2/`に`.o`、実行ファイル、参照結果を保存します。
manifestにはコンパイラ、フラグ、入力と生成物のハッシュを記録します。
`--case`を省くと基本corpus全体、`--opt`を省くとO0/O2を生成します。
このツールはCのコンパイルと参照結果の保存を担当します。生成物は`target/`に保存します。

検証の範囲とSMT検査は[検証ガイド](../../docs/verification.md)を参照してください。
