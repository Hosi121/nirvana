# M0 Evaluation

M0の[構造評価器](../tools/evaluate_structure.py)は、元Cと生成CをClang 18の[debug.DumpCFG](https://clang.llvm.org/docs/analyzer/developer-docs/DebugChecks.html)で読み、制御の形を比較します。[初回corpus](../tools/corpora/structure-initial-v1.json)は開発用4ソース族とhold-outの2ソース族を分け、GCC/Clang × O2/O3の24構成へ固定しています。[追加の整数corpus](../tools/corpora/structure-integer-v1.json)は、狭いsigned演算、反復中の添字とalias、ベクトル化の3族・12構成を開発用として保持します。従来の[16構成のsmoke集合](../tools/corpora/structure-smoke.json)も個別の比較に使えます。

```sh
python3 tools/dev.py cargo build --locked --bin nirvana --example evaluation_probe
python3 tools/dev.py run --keep -- python3 tools/evaluate_structure.py --cases tools/corpora/structure-initial-v1.json \
  --clang clang-18 --compiler gcc=cc --compiler clang18=clang-18 \
  --semantic-probe target/debug/examples/evaluation_probe --c-footprint --measure-rss \
  --out '{out}'
NIRVANA_CLANG=clang-18 python3 -m unittest discover -s tools/tests
```

入力のコンパイラと、生成Cを再コンパイルする`--c-compiler`（既定`cc`）を個別に固定します。元Cを各入力compilerで前処理し、そのCから作った機械語だけをNirvanaへ渡します。
corpusの`input_flags`は、入力compilerの追加フラグを固定します。たとえば`["-fno-stack-protector"]`で、外部のcanary runtimeを伴わない入力を評価できます。manifestに指定がある場合はその条件を使い、個別実行には`--input-flag=-FLAG`も使えます。生成Cは既定の再コンパイル条件で評価し、比較器は入力フラグの一致も確認します。
出力先は空のディレクトリを使い、`report.json`と各入力の前処理C・object・生成C・生のCFG・正規化グラフ・コマンド記録を保存します。
`nirvana --version`とprobeの`--version`は、ビルド時のcommitとRust入力の変更有無を返します。Git情報のないアーカイブはunknownです。報告の`workspace_revision`は評価器のcheckout、`decompiler.build`はbinaryが返した出所で、binaryのSHA256を別に保持します。比較形式v2も`evaluation_revision`と`binary_build`を分け、凍結した旧binaryの版を評価器の版から推測せずに残します。
compiler・実行ファイル・評価器・入力・グラフのhash、時間、探索予算を報告し、未対応・エラー・timeoutも要求した全構成に含めます。終了コード0は報告の生成を示します。

[v2のcorpus](../tools/corpora/structure-initial-v2.json)は、開発用24構成とfresh hold-out 8構成を固定します。初回hold-outの集計が配置方針の採否に使われたため、その2族を開発用へ移し、GCDとビット列チェックサムの2族を補充しました。元のv1の24構成は過去との比較用に保持します。方針の凍結と集合の移動はmanifestの`lineage`、同じ入力での結果と採用理由は[配置回復のcheckpoint](../tools/corpora/structure-placement-v1.m2.json)に記録します。

## 大きいOSSの入力評価

生成に成功した入口の本文を調べる手順と、サイズ別の過去の到達率は[生成Cの監査](research/source-recovery-audit.md)にあります。以下の「次の境界」は各測定時点の判断です。現在の優先順位は[ロードマップ](x86-64-roadmap.md)を参照してください。

[固定入力](../tools/corpora/large-programs-v1.json)はSQLite 3.46.1とLua 5.4.7です。公式配布物のhashを検査し、GCC 13.3の`-O2 -g0`で実行ファイルを作りました。入力Cの物理行数はそれぞれ288,778行・23,940行です。デコンパイラはELFと対象シンボルを入力とし、機械語から値・型候補・制御構造を回復します。

[初回checkpoint](../tools/corpora/large-programs-v1.m5.json)はNirvana `448fa3a`を使い、サイズ付き`STT_FUNC`の全領域を走査しました。同じアドレス・サイズの別名をまとめ、cold分割やcompiler cloneも領域として数えています。各単一関数のIR/C生成は3秒、並列数2、各プロセスのアドレス空間は1GiB、各出力ファイルは16MiBを上限とします。表の生成Cの再コンパイルはC11・警告をエラーにする条件で各8秒を使います。

| 入力 | 対象領域 | IR生成 | readable C生成 | 再コンパイル O0 / O2 | 回収した領域のbyte比 |
| --- | ---: | ---: | ---: | ---: | ---: |
| SQLite | 1,888 | 210 | 208 | 208 / 208 | 1.64% |
| Lua | 698 | 63 | 63 | 63 / 63 | 3.23% |

全2,586領域を試行し、未試行は0件でした。byte比は宣言された領域サイズの合計に占める割合です。小さい関数に成功が偏る傾向を、件数と合わせて示します。[全件の観測表](../tools/corpora/large-programs-v1.observations.tsv)に失敗・時間切れ・Cのhashも保持しています。

`main`を入口とする`module-ir`と`module-locals-c`は、両入力とも512関数のcatalog上限で停止しました。単一関数の経路で最初に拒否された直接CALLは計1,143件、TLS guardの`FS:0x28`読込みは計608件です。module経路はCALL/TLSの実行モデルを持つため、大きいcatalogを処理し、その経路を評価へ接続することが次の境界です。件数は最初の障害を数えたもので、後続の障害は対応範囲を広げて確認します。

[具体実行の記録](../tools/corpora/large-programs-v1.execution.json)は、SQLiteの`sqlite3GetVarint`・`walChecksumBytes`、Luaの`luaO_utf8esc`・`luaV_shiftl`を対象にします。元ELFから取り出した位置独立・明示的stack操作のないleafの機械語をnative oracleとして使い、各2,048入力、計8,192入力を実行しました。生成CはO0/O2とUBSanで計16,384比較を通過しました。観測は返り値（void関数を除く）とcaller所有の256-byte RAM全体です。別領域のゲストRAMへ同じ数値アドレスを対応付け、varintの入出力aliasやchecksumのin-place更新も含めます。返り値・RAMを別々に壊した二つの負例も検出しました。この結果の適用範囲は、指定した4関数の通常実行と固定入力です。

[予算の追加調査](../tools/corpora/large-programs-v1.budget.json)では、3秒で時間切れだった`KeccakF1600Step`と`pragmaLocate`を同じELFで確認しました。全レジスタCは3秒以内に生成でき、O0/O2再コンパイルを通りました。readable Cも30秒上限では約3.7秒で生成し、O0/O2再コンパイルを通りました。固定3秒の基準値と、この追加調査を別々に保存しています。プログラム全体の実行比較、stripped入力、ソース構造との距離は、次の評価項目です。

```sh
python3 tools/dev.py cargo build --locked --bin nirvana
python3 tools/dev.py run --keep -- python3 tools/prepare_large_elf.py --output '{out}' --evaluate
python3 tools/audit_large_elf.py --verify-checkpoint tools/corpora/large-programs-v1.m5.json
```

一つのmanaged runへ入力・生成C・実行比較をまとめます。`evaluation/checkpoint.json`と`observations.tsv`は全件の集計、`leaves-checkpoint.json`は具体実行の結果です。[別ディレクトリでの再現](../tools/corpora/large-programs-v1.reproduction.json)も通り、同じ入力バイナリのhash、時間以外の全2,586行、271件の生成Cのhash、4関数の実行観測が一致しました。長期保存にはcheckpointと観測表を残し、配布ソース・実行ファイル・中間生成物は[容量管理](../README.md#開発)付きの短期出力として扱います。

### 再開用Cに含める補助関数

[既存11入口](../tools/corpora/large-module-entries-v2.json)で `31004aa` と `11f8ee6` の未編集の `module-locals-c` を[比較しました](research/module-support-v1.json)。GCC 13.3 と Clang 18.1.3 でそれぞれ C11、`-Wall -Wextra -Werror -pedantic`、O0とO2でオブジェクトを作ります。Clangには診断数を制限しない `-ferror-limit=0` も付けました。各処理30秒、アドレス空間1 GiB、出力16 MiBです。

| 生成器 | C生成 | GCC O0 | GCC O2 | Clang O0 | Clang O2 |
| --- | ---: | ---: | ---: | ---: | ---: |
| `31004aa` | 8/11 | 8/11 | 8/11 | 0/11 | 0/11 |
| `11f8ee6` | 8/11 | 8/11 | 8/11 | 8/11 | 6/11 |

旧版は8件ともClangで未使用関数の診断を受けました。[出力器](../src/codegen/module_emit.rs)はC本文を生成してから、実際に呼ぶ関数と、その関数から必要になる処理を選びます。コメント・文字列中の名前を除き、外部関数の橋渡しが使うメモリ操作も含めます。8ファイルから合計113個の補助関数定義を省き、20,796 bytes減りました。モジュールIRと、各ファイルの最初の関数コメントから末尾までの全バイトは同一です。比較記録の `remainder_sha256` はこの末尾までを指します。診断名は先頭4,096文字に現れたものだけです。

Clang O2では `SHA3Final` と `BZ2_decompress` が時間切れでした。両版で生成に失敗したのはSQLite・Lua・bzip2の各 `main` で、共通の分母に含めています。手元で[補助関数の実行検査](../tests/module/module_emit.rs)を追加するには次を使います。外部関数なし、繰り返しコピー、離れた領域にデータのある無効命令、通常リンクの4例を3形式・2最適化で実行します。

```sh
NIRVANA_CLANG=clang-18 python3 tools/dev.py cargo test --locked --test module -- \
  module_emit::clang_accepts_module_support_at_both_optimization_levels --ignored
```

### zlibとLibYAMLの追加12入口

[ビルド条件](../tools/corpora/large-programs-transfer-v1.json)と[12入口](../tools/corpora/large-module-entries-transfer-v1.json)を `cefd5fe` で固定しました。zlib 1.3.1 と LibYAML 0.2.5 の配布物を検査し、GCC 13.3 の `-O2 -g0` でビルドしました。作業ディレクトリを変えて各2回ビルドし、ELFのSHA-256が一致することを確認しました。シンボルを残したLinux x86-64 ELFで関数名を指定します。サイズは入口のシンボルが占めるbytesです。呼び先は含めません。

[比較結果](../tools/corpora/large-module-entries-transfer-v1.m0.json)は `cefd5fe` の生成物を保存し、`11f8ee6` を固定した後で両方を開いて集計しました。各生成・コンパイルに30秒、アドレス空間1 GiB、出力16 MiBを適用しました。GCCの厳格なC11でO0とO2を両方通した件数を集計し、生成失敗と時間切れを分母に含めました。実行時間は各試行の記録です。負荷を制御していないため速度の優劣は判定しません。

**ここで2族を開発用に移します。** 元のmanifestは比較時のハッシュを保つため `holdout` の表記を維持します。以降はこの2族の別関数や最適化違いも独立した評価から外します。

| 集合 | 入口 | IR | 再開用C生成 | 同CのO0・O2 | 領域C生成 | 同CのO0・O2 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| zlib | 6 | 6 | 5 | 3 | 5 | 5 |
| LibYAML | 6 | 3 | 3 | 3 | 3 | 3 |
| **全体** | **12** | **9** | **8** | **6** | **8** | **8** |
| 1 KiB未満 | 3 | 2 | 1 | 1 | 2 | 2 |
| 1 KiB以上4 KiB未満 | 6 | 4 | 4 | 4 | 3 | 3 |
| 4 KiB以上 | 3 | 3 | 3 | 1 | 3 | 3 |

**両版で成功した入口は各段階で同じでした。** IRが出た9件で内容が一致し、再開用の `module-locals-c` 8件では、呼び先を含む再開PCの集合と、最初の関数コメント以降の全バイトが一致しました。補助部分だけが8件合計18,777 bytes減りました。入口から境界まで読む `module-result-c` 8件はファイル全体が一致しました。bzip2で減ったジャンプは、この12入口には波及しませんでした。読者による正答率や所要時間は測っていません。

この結果から、次の調査を三つに絞りました。

- **命令の未対応**　LibYAMLの `yaml_parser_scan`、`yaml_parser_load`、`yaml_parser_parse` は共通の呼び先 `yaml_parser_fetch_more_tokens` の同じ命令で止まりました。ELFの `0x169a3`、ロード後の `0x269a3` にあるメモリ形式の `paddq` です。ここを通過した後の停止理由も入口ごとに残します。
- **関数のごく一部だけが見える出力**　4 KiB以上の3件は領域Cの再コンパイルに成功しましたが、`deflate` は11行、`inflate` は6行、`yaml_emitter_emit` は15行しかありませんでした。1,874命令位置を持つ `inflate` の最初の停止位置は、冒頭の `movq %rdx,%xmm0` です。領域を広げる際には、同じ初期状態からどこまで処理が進み、何を書き込むかを調べます。
- **時間の上限**　`uncompress2` では再開用C、`inflate_fast` では領域Cの生成が30秒を超えました。`deflate` と `inflate` の再開用CはどちらもO0で通り、O2で30秒を超えました。生成器と再コンパイラの計測を分けます。

#### ベクトル命令を含む領域の広さ

公開後に開発用へ移した同じ12入口を、メモリ形式の `paddq` に対応した `5b23e6a` と、[領域の投影](architecture.md#長い入口領域を一つの関数として読む)を変えた `095d8e1` で比較しました。表の分母は入口シンボル内でデコードした命令位置です。処理に含めた位置と、その命令を実行する直前に止まる位置を分けます。再開用の生成Cは呼び先も対象にするため、この表とは範囲が異なります。

| 入口 | 元の位置数 | 処理に含めた位置 | 直前で停止 | 含めた命令の合計bytes |
| --- | ---: | ---: | ---: | ---: |
| `uncompress2` | 121 | 25 → 32 | 1 → 1 | 106 → 147 |
| `adler32_z` | 297 | 293 → 293 | 4 → 4 | 1,133 → 1,133 |
| `inflate_table` | 344 | 2 → 342 | 1 → 2 | 6 → 1,343 |
| `inflate_fast` | 402 | 401 → 401 | 1 → 1 | 1,406 → 1,406 |
| `deflate` | 1,051 | 9 → 9 | 1 → 1 | 22 → 22 |
| `inflate` | 1,874 | 4 → 18 | 1 → 1 | 15 → 73 |
| `yaml_parser_scan` | 61 | 14 → 52 | 3 → 4 | 78 → 246 |
| `yaml_event_delete` | 78 | 65 → 65 | 9 → 9 | 241 → 241 |
| `yaml_parser_update_buffer` | 437 | 65 → 415 | 4 → 5 | 332 → 1,970 |
| `yaml_parser_load` | 185 | 34 → 34 | 3 → 3 | 153 → 153 |
| `yaml_parser_parse` | 628 | 32 → 32 | 3 → 3 | 135 → 135 |
| `yaml_emitter_emit` | 912 | 17 → 886 | 2 → 8 | 72 → 4,061 |
| **計** | **6,390** | **961 → 2,579** | **33 → 42** | **3,699 → 10,930** |

各ELFで命令位置・幅・種類を照合し、旧版で含めた位置をすべて維持しました。6入口でベクトル命令の先まで進みました。`deflate` と `inflate` は最初のCALLで止まるため、入口だけでは圧縮・展開の本体を読めません。`inflate_fast` は401命令を含むIRができても、`095d8e1` の領域Cの生成は30秒を超えました。

`095d8e1` の同じ制限での単回計測で、モジュールIRは12件、領域Cは11件を生成し、領域Cは全11件がGCC 13.3のO0・O2を通過しました。再開用Cは8件を生成し、7件が両方を通過しました。`inflate` とLibYAMLの `yaml_parser_scan`、`yaml_parser_load`、`yaml_parser_parse` は再開用Cの生成、`uncompress2` はO2のコンパイルで時間切れです。上限付近の通過件数は実行環境の負荷によって揺れます。

Luaの `genlink` は32命令と停止位置3個、SQLiteの `sqlite3_complete` は319命令と停止位置3個、bzip2の `BZ2_decompress` は2,207命令と停止位置12個を維持しました。bzip2の従来の到達数2,219には停止位置も含まれます。

#### 支配木を使ったときの生成と再コンパイル

[同じ12入口の実測](../tools/corpora/large-module-entries-transfer-v1.m2.json)では、`095d8e1` と [支配木](architecture.md#cfgの構造化)を使う `22c25fb` で、共通して生成できた31出力のSHA-256がすべて一致しました。内訳はモジュールIR 12件、領域C 11件、再開用C 8件です。上表の12件と既存の3件は、入口に含む位置と停止位置もすべて同じです。入力は既に開発用です。

| 段階ごとに30秒以内で成功 | `095d8e1` | `22c25fb` |
| --- | ---: | ---: |
| モジュールIR | 12 | 12 |
| 領域Cの生成 | 11 | 12 |
| 領域CのGCC O0・O2 | 11 | 12 |
| 再開用Cの生成 | 8 | 12 |
| 再開用CのGCC O0 | 8 | 9 |
| 再開用CのGCC O0・O2 | 7 | 6 |

`inflate_fast` の領域Cは時間切れから6.22秒になり、本文は337行で `goto` は34本です。再開用Cの生成は `inflate_fast` が21.50秒から2.30秒、`uncompress2` が28.93秒から9.13秒になりました。旧版で時間切れの `inflate` は6.54秒、`yaml_parser_scan` は9.99秒、`yaml_parser_load` は13.83秒、`yaml_parser_parse` は11.72秒でした。いずれも計測用の処理を挿入していない開発ビルドでの単回計測です。

再開用CのGCCは `uncompress2`、`deflate`、`inflate` がO2で、上記のLibYAML 3入口がO0・O2の両方で時間切れです。`deflate` は前回26.19秒で通った生成物と同一です。また `deflate` とこの3入口は、モジュール全体の値解析の保存量が上限に達し、全関数で局所変数の復元を断念しています。生成数、コンパイル数、読みやすさを別々に追います。

#### 同じ命令を複数箇所に出力する場合の再開位置

[`22c25fb` と `53b904b` の比較](../tools/corpora/large-module-entries-transfer-v1.m3-steps.json)では、同じ12入口すべてでモジュールIRと領域Cがバイト単位で一致しました。再開用Cの全関数で命令予算を検査する49,894箇所を保ち、再開ラベルを46,485箇所に絞りました。これらは入口別に生成したモジュールの合計で、共通の呼出し先を含みます。

旧版には複製した命令のラベルを参照するために、実行されない `if(0) goto` が3,409本ありました。関数ごとにこれと対応するラベルだけを取り除き、命令予算の検査で `return` を波括弧で囲むと、全12件の新版と完全に一致しました。再開用の分岐表と命令の効果は同じです。領域Cの `goto` 削減には数えません。

| 再開用CをGCC 13.3でコンパイル | O0の秒数 | O2の秒数 |
| --- | ---: | ---: |
| `uncompress2` | 23.95 → 6.66 | 時間切れ → 時間切れ |
| `deflate` | 17.42 → 5.90 | 時間切れ → 18.58 |
| `inflate` | 14.57 → 5.87 | 時間切れ → 時間切れ |
| `yaml_parser_scan` | 時間切れ → 9.16 | 時間切れ → 時間切れ |
| `yaml_parser_load` | 時間切れ → 11.21 | 時間切れ → 時間切れ |
| `yaml_parser_parse` | 時間切れ → 11.57 | 時間切れ → 時間切れ |
| **12入口のうち30秒以内に成功** | **9 → 12** | **6 → 7** |

単回計測で、コンパイラの設定と時間・メモリ・出力の上限を維持しました。波括弧の効果を切り分けるため、旧版の `deflate` で命令予算の検査だけを波括弧付きにすると、同じ警告設定での構文検査が12.88秒から3.20秒になりました。これは上のオブジェクト生成時間と分けた診断です。

#### 同じ行先を持つ連続した条件分岐

`53b904b` と `fcad5ea` で、上の12入口から生成した `module-result-c` の本文を[同じ方法](../tools/audit_region_slots.py)で数えました。メモリの読み書きの静的な箇所数と出口の集合は各入口で一致し、12件ともGCCのO0とO2でコンパイルできました。

| 入口 | `goto` | 本文の行数 |
| --- | ---: | ---: |
| `inflate_table` | 28 → 27 | 318 → 319 |
| `inflate_fast` | 34 → 33 | 337 → 338 |
| `yaml_parser_scan` | 3 → 2 | 76 → 77 |
| `yaml_parser_update_buffer` | 76 → 74 | 371 → 369 |
| `yaml_emitter_emit` | 210 → 186 | 811 → 815 |
| 残り7件 | 23 → 23 | 410 → 410 |
| **全12件** | **374 → 345** | **2,323 → 2,328** |

エミッタでは同じ場所に飛ぶ空白とタブの判定を `if ((value14 == 32) || (value14 == 9)) goto bb66;` にまとめました。後の判定のために次のバイトを読む場合は、その読み込みごと内側の `if` に置きます。これで分岐が減る一方、波括弧の分だけ行が増える場合があります。ほかの場所からも飛んでくるラベルは残します。

[短絡評価のテスト](../tests/module/module_region_source.rs)では、比較だけの列と、途中に読み込みを含む列でそれぞれ125入力を試しました。後者は先頭の判定で抜けるときに1バイト、次の判定で抜けるときに2バイトしか読めないようにし、GCCのO0・O2で出口PC・RAX・RAMを検査します。

#### 呼出し先を含む局所変数の復元

[`53b904b` と `0837068` の比較](../tools/corpora/large-module-entries-transfer-v1.m3-locals.json)では、モジュールIRは12件とも同一で、全関数の再開位置も46,485か所のままです。領域Cは上記の `fcad5ea` と12件とも一致しました。再開用Cは、値解析を1関数ずつ済ませてから[頻出する代入を共有](architecture.md#再開可能なcでの部分的な局所変数復元)します。

| 入口 | 局所変数を使う関数数 / 全関数数 | 再開用CのGCC O2 |
| --- | ---: | ---: |
| `deflate` | 0 → 20 / 21 | 18.58秒 → 24.36秒 |
| `yaml_parser_scan` | 0 → 16 / 26 | いずれも時間切れ |
| `yaml_parser_load` | 0 → 25 / 38 | いずれも時間切れ |
| `yaml_parser_parse` | 0 → 25 / 36 | いずれも時間切れ |
| `uncompress2` | 13 → 13 / 15 | 時間切れ → 22.73秒 |
| `inflate` | 8 → 8 / 9 | 時間切れ → 20.20秒 |
| **全12入口の延べ数** | **27 → 113 / 156** | **30秒以内に7 → 9入口** |

同じ呼出し先も各入口で数え、レジスタとの併用も含みます。入口自体は4件から6件で局所変数を使えました。たとえば `yaml_parser_parse` では628命令中541命令が引き続きレジスタを使います。`deflate` の入口は4,024行から8,182行に増えました。O0は全12件で引き続き成功しました。いずれも単回の記録です。

再開表に出力した読込みは合計63,735行から83,136行になりました。共有だけの影響を調べるため、4件で値解析の保存方法だけを変えた中間出力と残り8件の旧出力から、各PCで必要な局所変数とレジスタの組を抽出しました。197,931組すべてで、共通部分と個別の上書きを合わせた新版の代入元が一致しました。本文では `inflate` とそれを含む `uncompress2` のそれぞれで、`0x1b634` の分岐後4か所にあった32行を分岐前の8行にまとめています。

`0837068` と `d42e4be` を同じ12入口で比べると、末尾CALLと呼出しの多い関数の扱いを変えた後、入口自体で局所変数を使える例は6件から12件、呼出し先を含めて113件から153件に増えました。モジュールIR、領域Cと46,485か所の再開位置は変わりません。再開表に出力した読込みは83,136行から111,122行に増えました。GCC 13.3.0のO2で1件30秒以内に通ったのは9件から12件です。測定時の負荷は揃えていないため、この1回の測定値から速度改善の大きさは判断できません。残る3件は、同じ `yaml_parser_fetch_more_tokens` が3つの入口でSSAの代入数上限に達したものです。

#### 元のライブラリと生成したCを実行する

[実行テスト](../tests/module/transfer.rs)では、下記の手順で用意したELFとソース配布物のSHA-256を検査し、各入口の比較用プログラムから元のライブラリを呼びます。生成Cを編集せず、GCCのO0・O2で厳格なC11とUBSanを使って検査しました。ここではコンパイルを完了まで待ちます。上の30秒以内に通るかどうかは別に測ります。

| 入口 | 入力 | 元の関数と照合した動作 | IRで通った位置 | 両方の行先を確認した条件分岐 |
| --- | ---: | --- | ---: | ---: |
| [`adler32_z`](../tests/fixtures/transfer/adler32.c) | 73 | 返り値を1バイトずつの独立した計算とも照合 | 297/297、RET全4箇所 | 13/13 |
| [`inflate_table`](../tests/fixtures/transfer/inflate-table.c) | 120 | 返り値、ルートのビット数、次の空き位置、作業配列と復号表の全バイト | 336/344 | 39/43 |
| [`inflate_fast`](../tests/fixtures/transfer/inflate-fast.c) | 228 | 展開結果、消費したビットとバイト、辞書、次の処理と異常状態 | 402/402 | 37/37 |
| [`yaml_event_delete`](../tests/fixtures/transfer/yaml-event.c) | 26 | 51回の解放の順序とイベント全体のゼロ化 | 71/78 | 8/13 |
| [`yaml_parser_scan`](../tests/fixtures/transfer/yaml-scan.c) | 78 | キューからの取り出し、トークンの全80バイト、終了とエラー | 53/61 | 6/7 |
| [`yaml_parser_update_buffer`](../tests/fixtures/transfer/yaml-reader.c) | 274 | UTF-8とUTF-16の変換、未読数、エラー位置とメッセージ | 414/437 | 55/60 |

[分岐の計測](../tests/module/transfer/coverage.rs)は元の入口関数にある条件分岐のうち、行先が異なるものを分母にします。実行列の隣り合うPCを調べ、停止したときは最後の命令が選んだ次のPCも行先に使います。実行していない停止先は命令の通過数に含めません。スキャナの通過数と分岐数には下の3件、文字デコーダには5件のCALL直前までの入力も含めました。

`adler32_z` にはNULLによる初期化、長さ0〜11,105、16と5,552の前後、異なる初期値・バイト列・アラインメントを含めました。保存レジスタと入力を含むスタック外のメモリも検査します。`yaml_event_delete` には公開APIで作った10種類のイベントを使い、版指定、タグの個数、アンカー、途中にゼロを含む値を変えました。元の関数の `free` を記録し、アドレスをゲストRAMへ対応付けます。IRと生成Cの外部処理は解放要求を記録します。解放後のアドレス再利用は再現しません。

[復号表の入力](../tests/module/transfer/inflate_table.rs)には3種類の符号、空の表、長さ15の符号を含む木、固定符号、まばらな分布、過剰・不完全な組合せを含めました。途中の深さで満杯になる副表と、640枠を使う長さの表も試しました。元の関数では正常終了77件、不正な組合せ11件、容量不足32件となり、容量不足のうち24件でテーブルに一部書き込んでから戻りました。呼出し前に未使用領域を同じ値で埋め、途中の書込みと境界外の変更も照合します。

[高速復号](../tests/module/transfer/inflate_fast.rs)では固定表と2段の表を使い、全256種のリテラル、辞書の折返し、同じバイトを読みつつ書き込むコピー、不正な符号や距離を試しました。15ビットの符号を含む2つの木で、開始時に保持するビット数を0〜7に変え、長さと距離の途中で追加のバイトを読む処理も確認しました。全体で125,224命令を実行し、終了時の状態は `LEN` 4件、`TYPE` 210件、`BAD` 14件です。うち4件は内部状態の対照実験です。履歴領域全体を初期化して6バイトを有効とし、距離7の同じ符号で `sane` の設定だけを切り替えました。これで37分岐の最後の片側にも到達しました。この対照実験を除く224入力では36分岐の両方向を通りました。元の関数との比較からはスタックの104バイトを除きます。戻り値のない関数なので、RAXはIRと生成Cの間で検査します。

[スキャナ](../tests/module/transfer/yaml_scan.rs)では、実際のYAMLから得た全21種類のトークン37個と、ストリーム終了後、エラー後の2状態を2通りの配置で試しました。読み込み済みのキューを使う経路が対象です。別の3件ではNULL引数の検査と空キューの補充に入る直前で止め、元の関数の呼出しを避けて、PCとRAMを独立に予測してIRと領域Cで照合しました。

[文字デコーダ](../tests/module/transfer/yaml_reader.rs)では、UTF-8とUTF-16の両バイト順で、BOMによる自動判別、変換幅の境界、日本語、絵文字を試しました。入力済みのバッファを使い、正常208件では変換後のバイト列と未読文字数も別に検査しました。異常66件は途中で切れた文字、制御文字、サロゲートの不整合、入力サイズ上限などです。元の関数が返した11種類のエラー文をELF内でそれぞれ一意に照合し、エラーまでの書込み、オフセット、値、メッセージのアドレスも検査しました。追加データの到着前に文字が途中で切れていれば、未変換の末尾が残ることも確かめました。別の5件は読込み関数が未設定、BOMの途中、未読文字の移動、空のバッファ、UTF-8の途中で、それぞれ次のCALL直前のRAMとPCを検査しました。外部の読込み処理は呼びません。

表の799入力のそれぞれで、[再開用C](../tests/fixtures/transfer/resumable.c)は一度に実行する場合と、1命令ごとに予算を使い切って再開する場合を検査します。どちらもIRと停止状態・PC・命令数・残予算・解放列・全レジスタ・全RAMを比較します。1命令ずつの実行では生成Cから毎回のPCも出力させ、IRの実行列と照合します。再開するPCやレジスタの正解を生成Cには渡しません。

領域Cは同じ入力から最初の境界まで実行し、そのPCと全RAM、RETなら直前のRAXを比較します。呼出しで止まった領域の結果には、その先の解放や書込みを含めません。`yaml_event_delete` の26件では、この境界までの再開用Cも別途検査しました。

別に [`inflate` の冒頭](../tests/module/transfer/zlib.rs)は、最初のCALL直前の `0x1b5a9` まで18命令を比較しました。スタック位置と初期値を変えた16入力について、独立に組み立てた152 byteのフレームには保存レジスタ、引数、TLS guard、2つの固定表のアドレスが入ります。IRと領域CのPCと全RAMが一致し、CはO0とO2の計32件が通りました。展開結果の検査はこの比較の範囲外です。

[`inflate` の1回の呼出し全体](../tests/module/transfer/inflate.rs)については、[元のzlib](../tests/fixtures/transfer/inflate.c)で `inflateInit2` を実行してポインタをゲスト上の配置に置き換え、実行IRと再開用Cへ同じ初期状態を渡しました。生のDEFLATE、zlib、gzipで固定符号と動的符号、出力容量257・258バイトの境界、チェックサムと長さの不一致などを試しました。`Z_FINISH` で正常終了23件、データエラー8件、入力不足4件です。元の関数とは戻り値の下位32ビット、10,344バイトのストリーム・内部状態・入出力領域、固定表の内容、診断の文字列を比較しました。新たな履歴領域の確保が必要な場合は対象外です。

35入力では高速復号と復号表の構築も含めて171,048命令を実行し、入口関数の1,874命令中1,090命令、条件分岐238か所中52か所の両方向を通りました。状態表の `0x1b634` から直接進んだ行先は2種類です。追加の52件では内部状態を変え、31枠すべて、代入を共有する4つの行先での途中停止、表の書換えによる未知の移転を調べました。入口で `TYPE` が `TYPEDO` に進むため、0始まりのインデックス11の行先はインデックス12の枠を書き換えて通しています。これらの対照実験はIRと再開用Cの間で比較しました。

[`yaml_emitter_emit`](../tests/module/transfer/yaml_emit.rs) は、文書・列・写像の開始6件で、イベントを保持して1を返すまでを検査しました。スカラー170件は日本語、絵文字、改行、埋込みゼロなど85入力でUnicode設定を切り替え、[元のキュー操作と解析処理](../tests/fixtures/transfer/yaml-emit.c)の結果と9通りのフラグの組合せを照合しました。IRと2形式のCで `0x1a136` の間接分岐まで実行し、全18枠とゲストRAMの表を書き換えた場合の行先を含む19箇所を確認しました。入口の669/912命令、条件分岐の両方向は70/197箇所を通りました。状態ごとの出力処理や、最終的なYAMLは検査していません。

| 比較対象 | 入力・区間 | 生成Cの実行比較数 |
| --- | ---: | ---: |
| 表の6入口 | 799 | 4,794 |
| スキャナとデコーダのCALL直前、エミッタの保持と分岐 | 3 + 5 + 176 | 1,104 |
| `yaml_event_delete` の最初の境界まで、再開用Cのみ | 26 | 104 |
| `inflate` の冒頭、領域Cのみ | 16 | 32 |
| `inflate` 全体と状態分岐、再開用Cのみ | 35 + 52 | 348 |
| **合計** | | **6,382** |

1入力に対し再開用Cの連続実行・1命令ずつの実行、領域Cの3通りをそれぞれO0・O2で検査すると6件です。同じ入力に対する検査を含むため、実行比較数と独立の入力数は区別します。

```sh
NIRVANA_TRANSFER_INPUTS="$INPUTS" python3 tools/dev.py cargo test --locked \
  --test module -- transfer:: --ignored --nocapture
```

#### 同じ入口で再計測する

入力は次の手順で一度用意します。`INPUTS` には生成された `out` の保存先を指定します。版をまたぐ保存には `target/checkpoints` 以下に空のディレクトリを用意し、保持枠が入れ替わる前に退避します。

```sh
python3 tools/dev.py run --keep -- python3 tools/prepare_large_elf.py \
  --manifest tools/corpora/large-programs-transfer-v1.json --output '{out}'
```

各版のクリーンなソースを `python3 tools/dev.py cargo build --locked --bin nirvana` でビルドし、`target/debug/nirvana --version` で版と変更の有無を確認します。評価器は両版で同じ `b910ac5` の [audit_module_entries.py](../tools/audit_module_entries.py) を使います。`GENERATOR` にはその回のCLIの絶対パスを指定します。測定中は再ビルドを避けます。

```sh
python3 tools/dev.py run --keep -- python3 tools/audit_module_entries.py \
  --check-result --manifest tools/corpora/large-module-entries-transfer-v1.json \
  --nirvana "$GENERATOR" --inputs "$INPUTS" --output '{out}'
```

2回の出力先をそれぞれ `BEFORE` と `AFTER` に指定します。[比較器](../tools/compare_module_recovery.py)は各出力の長さとハッシュ、診断、コマンド、入力名とELFのハッシュを記録と照合します。[再開位置](../tools/profile_module_c.py)の一致は、各関数の命令ラベルと再開表の対応を検査した上で、PCの集合を入口ごと、さらに呼び先を含むモジュールごとにハッシュ化して判定します。これだけでは各値や副作用が同じかどうかは分かりません。

`module-ir` のファイルのSHA-256が異なる場合、命令のDebug表記について空白と閉じ括弧直前のカンマを除いた比較も `debug_tokens` に記録します。関数・importの行はそのまま比較します。文字列を含む命令や空白で単語が連続する形式にはこの比較を適用しません。

```sh
python3 tools/compare_module_recovery.py "$BEFORE" "$AFTER" \
  --manifest tools/corpora/large-module-entries-transfer-v1.json
```

[領域の計測器](../examples/measure_module_region.rs)は入口の各命令を、既知の辺をたどって処理に含めた位置 `included`、実行直前に止まる位置 `stop-before`、その領域の外側 `outside` に分けます。合成した比較命令は除き、連結した部分は元のPCへ展開します。静的な範囲なので、実行した入力が全経路を通ったか、最終的にCを出せたかは別に検査します。

```sh
python3 tools/dev.py cargo build --locked --example measure_module_region
target/debug/examples/measure_module_region "$INPUTS/zlib/minigzip" inflate_table
```

### 元コードと生成Cを左右で読む

[比較用HTMLの生成器](../tools/build_source_view.py)は、zlibとLibYAMLの12入口に、bzip2の `BZ2_decompress`、SQLiteの `sqlite3_complete`、Luaの `genlink` を加えた[15関数](../tools/source_view/catalog.py)を収録します。生成したHTMLは単体で開けます。左右どちらかの行を選ぶと、下の「命令」で対応する機械語と複数の候補を確認できます。`Ctrl+K` で関数を選択し、`/` で検索します。左右の保存ボタンから元ファイルと補助関数を含む生成Cを取り出せます。

「読解用C」は `module-result-c` です。`measure_module_region --result-lines` で変換後の文に残った命令位置を出し、行を連結した結果がCLI出力と一致することを検査します。「再開用C」は `module-locals-c` です。各命令を実行する直前の `nv_begin_step` を探し、同じ命令の複製も表示します。

Nirvanaに渡すのはハッシュを固定した `-O2 -g0` のELFです。元の行番号を取得するため、同じアーカイブから `-O2 -g` でもビルドします。両ELFの `.text` の開始アドレスと全バイトが一致する場合に限り、`addr2line` の行情報を採用します。[照合処理](../tools/source_view/references.py)では `objdump` で各命令の境界とバイト列も検査します。

`eff135a` では延べ9,433命令すべてで元の行と再開用Cの位置を確認しました。入口からの読解用Cの領域に含まれるのは5,137命令です。これは静的な範囲で、文の数や実行済みの命令数とは異なります。最適化やインライン化、式の統合によって複数の対応が生じます。文に残る位置からは、式を作ったすべての命令や意味の等価性までは判断できません。

再生成にはPython 3.12、GNU binutils、固定ELFを再現できるGCCを使います（計測時はUbuntuのGCC 13.3.0）。[再計測の手順](#同じ入口で再計測する)で用意した `INPUTS` と、次の最初のコマンドが `Kept run` に表示する `out` を `LEGACY` として使います。どちらも準備済みならビルドから始められます。

```sh
python3 tools/dev.py run --keep -- python3 tools/prepare_large_elf.py \
  --manifest tools/corpora/large-programs-v2.json --output '{out}'

python3 tools/dev.py cargo build --locked --bin nirvana --example measure_module_region
python3 tools/dev.py run -- python3 tools/build_source_view.py \
  --legacy "$LEGACY" --transfer "$INPUTS" --out '{out}' --html "$HOME/Nirvana.html"
```

### 大きいcatalogの実体化

[8入口の比較](../tools/corpora/large-module-entries-v1.m5.json)は、同じSQLite/LuaのELFを`61fc927`と`dd69b43`で比較しました。各生成・再コンパイル30秒、1GiBのプロセスメモリ、16MiBの出力ファイルという同じ条件で、module IR・C生成は各0/8→6/8となり、6件ともO0/O2再コンパイルを通りました。`SHA3Final`は直接呼び出す3関数を含めて生成できました。対象は[開発用の選択入口](../tools/corpora/large-module-entries-v1.json)です。

入口の直接呼出し閉包を先に実体化し、大きいcatalogでは範囲外の関数を理由付きで保留します。動的にそのPCへ移転した場合は`UnknownTarget`となります。小さいcatalogでは予算内で追加の関数も保持します。初期imageのC表記も16-byte行へまとめ、Luaのシフト入口のCは4,140,088→1,651,335 bytesとなりました。内容は全RAMのbyte比較を含むmoduleテストで照合しました。

この段階のmoduleテストは61件成功・Z3用1件保留で、既存4関数のreadable Cのhashも維持しました。当時の`main`の境界はSQLiteのMOVQ loadとLuaのUD2です。この6件は入口を指定したmodule生成の到達率として扱います。

準備済みの入力ディレクトリには、次の比較器を使えます。checkpointには旧版・新版の版、入力hash、全入口の失敗理由、生成Cのhashと再コンパイル結果を保存しています。

```sh
python3 tools/dev.py run --keep -- python3 tools/audit_module_entries.py --inputs INPUTS --output '{out}'
```

### SIMDを含む大きい関数

[v2の入力](../tools/corpora/large-programs-v2.json)はSQLite/Luaを維持し、bzip2 1.0.8を追加します。bzip2全体は6,419行のCで、11,642-byteの`BZ2_decompress`を含む整数処理を評価します。[11入口](../tools/corpora/large-module-entries-v2.json)は従来の8件と、bzip2の`main`・buffer復号・復号本体です。

[比較checkpoint](../tools/corpora/large-module-entries-v2.m5.json)は、同じELF・入口・30秒/1GiB/16MiBの条件で`b58c029`と`560dd3b`を比較しました。基準版にはMOVQ loadとUD2対応を含み、後続のPUNPCK・MOVD/MOVQ・半分転送と、コード量に応じた実体化の効果を測っています。

| ゲート | 基準版 | 改善後 |
| --- | ---: | ---: |
| module IR生成 | 6/11 | 8/11 |
| module locals C生成 | 6/11 | 8/11 |
| C11再コンパイル O0 | 6/11 | 8/11 |
| C11再コンパイル O2 | 6/11 | 7/11 |

既存6件の生成Cはhashまで一致しました。新たな復号本体の入口は4関数を含み、Cは2,216,196 bytes、O0/O2の再コンパイルは約9.6/24.3秒です。buffer復号入口は8関数・2,872,530-byteのCを生成し、O0は約14.7秒で通りました。O2の30秒時間切れも分母に残します。

catalogが512領域またはコード合計32KiBを超える場合は、入口の直接呼出し閉包を実体化します。関数数が少なくても大きいbzip2をこの方針へ含め、必要な関数へ出力量を絞りました。範囲外への動的移転は`UnknownTarget`として観測します。選択した入口からの生成と、アプリケーション全体の実行は別のゲートです。

命令の検証は、全XMM番号・alias・実CPUの値とflag・RAM境界を含む12テストと、UD2の74ケース×3種類のC出力×O0/O2で行いました。allocator callbackを含む[バッファ解凍の実行比較](#bzip2のバッファ解凍)は後のM5で実施しました。当時の`main`の境界は、SQLiteのLOCK付きOR、Luaのcold領域へ向かう条件分岐、bzip2のscalar FPです。この段階でM5の次対象をcold分岐とし、M4にはbuffer復号Cの最適化負荷を残しました。

最終のmodule回帰は64件成功・Z3用1件保留で、Clippyの全target検査も通りました。

ビルドと評価は順に実行します。比較器は実行前後にNirvanaのhashを検査し、Cargoの再リンクなどで途中変更された計測を無効にします。

```sh
python3 tools/dev.py cargo build --locked --bin nirvana
python3 tools/dev.py run --keep -- python3 tools/prepare_large_elf.py --manifest tools/corpora/large-programs-v2.json --output '{out}'
python3 tools/dev.py run --keep -- python3 tools/audit_module_entries.py --inputs INPUTS --manifest tools/corpora/large-module-entries-v2.json --output '{out}'
```

### cold領域をまたぐ条件分岐

[cold領域のcheckpoint](../tools/corpora/cold-regions-v1.m5.json)は、`ae9e6b9`で同じ11入口を再評価しています。IR/C生成は8/11を維持し、既存8件のCのhashも一致しました。O0/O2は各8件成功です。O2の前回7件との差は、同じCでの30秒予算の時間変動として記録します。

Luaの`main`は`genlink`のcold分岐を通過し、次の停止箇所が`tostringbuff`のMOVSD loadへ進みました。[追加のgenlink入口](../tools/corpora/cold-regions-v1.json)は、hot/coldの2領域で1,654,885-byteのCを生成し、O0/O2再コンパイルを通りました。この追加入口は、従来の11件と分けて数えます。

[領域間移転のテスト](../tests/module/module_regions.rs)では、任意名の離れた領域、元領域の途中への戻り、ループと選択したcold側でのfaultを使います。通常ELFとPIEのnative 28入力を確認し、各373ケース×3種類のC出力×O0/O2で4,476回の全RAM byte比較を通りました。host深さ1でも12回の状態・RAM digest比較を通り、命令途中の飛び先・未知の入口flag・領域外fallthroughの負例を検査しました。module回帰は65件成功・Z3用1件保留です。既存の大きい除算行列を1件除き、Clippy全targetとformat検査を通しました。

物理領域は独立したC本文を持ち、PCディスパッチで接続します。領域を一つのソース関数へまとめる処理と、領域をまたぐflagの根拠は次の回復対象です。追加のLua入口の実行比較も、生成・再コンパイルのゲートから区別します。次の実行範囲の候補はbzip2のallocator callbackで、FP搬送・外部関数の浮動小数点ABIには別の評価profileを設けます。

```sh
python3 tools/dev.py cargo test --locked --test module module_regions -- --nocapture
python3 tools/dev.py cargo build --locked --bin nirvana
python3 tools/dev.py run --keep -- python3 tools/audit_module_entries.py --inputs INPUTS --manifest tools/corpora/cold-regions-v1.json --output '{out}'
```

### Luaの分岐表と書込み先

2026-12-16、[固定Lua入口](../tools/corpora/cold-regions-v1.json)の `genlink` を使った開発集合の比較。[変更前の観測](research/source-recovery-audit.md)と[実際の生成C](research/genlink-region.c)を保存しました。生成Cは `74294c5` の `module-region-c` を無編集で保存したものです。SHA-256は `f09bf740cfe0fcd09885b53db1de3ecb0ad65fa20680d7651c4f499d50ad9ccd` です。

| 観測 | 変更前 | 変更後 |
| --- | ---: | ---: |
| 初期画像とのキー対応 | 4/34 | 34/34、行先の誤り0 |
| 異なる行先 | 4/6 | 6/6（領域内5、cold側1） |
| module実行IRの正常復帰 | 1,797/2,048 | 1,798/2,048 |
| cold側のアドレス0への書込みfault | 250 | 250 |
| 未発見の行先で停止 | 1 | 0 |
| 再開可能な `module-locals-c` のhot側本文 | 419行 | 441行。関数単位の退避は継続 |

`97b1140` で先に実行比較を固定し、`7ce81e7` で既存4行先がSSAと構造木へ届くことを確認しました。`7eea335` で下位byteの範囲とcold出口を追跡し、tag=10、下位3 bit=5のときの未発見PC `0x25b47` が正常側に加わりました。`74294c5` はその5行先の実target比較をswitchへまとめます。返すのは領域の出口PCです。入口からの読解用Cの本文は46行で、共通の3書込みを1か所に保持します。再開可能なCとは契約が違うため行数の改善率を計算しません。

- [実行とCの検査](../tests/module/module_region_source.rs)では、全256タグ × 8状態、高位bitを含む印、引数の同一基点を使いました。module実行IRでは期待する終了種別とRAM全体を検査しています。領域用Cはcold側に入る直前で区切り、同一基点と別基点を含む2,048入力をO0/O2・UBSanで実行し、全RAMと出口を独立の期待値に照合しました。4,096比較の不一致は0です。独立の期待値は固定ELFの表と命令から手で作りました。Lua本体をnative実行した結果との比較ではありません。
- 従来の3種類のmodule Cも同じELFで、通常・fault・命令予算の38ケース × O0/O2を実行しました。module実行IRの全レジスタ・PC・予算・fault・RAM digestとの228比較に不一致はありませんでした。テスト時はstackを4,096 bytesに設定し、保存例はCLI既定の65,536 bytesを使います。
- 専用fixtureでは、同じ表の枠を別の行先や未知のPCへ書き換えたときに、領域用Cが実targetを使うことを検査します。[ガードを消す負例](../tests/module/module_tail_dispatch.rs)は構造対応検査が拒否します。全PC再開は従来のmodule実行側の契約です。
- [固定11入口](../tools/corpora/large-module-entries-v2.json)では各段30秒・1 GiB・出力16 MiBの条件でmodule IR/C生成8/11、O0成功8/11、O2成功6/11でした。以前の8/11からbzip2の2入口がO2で時間切れとなりました。生成済み8件のCは[従来の記録](../tools/corpora/cold-regions-v1.m5.json)と同じhashです。時間変動の原因は未分離です。追加Lua入口はO0/O2に成功しました。再コンパイル測定には `7ce81e7` に表探索の変更を加えた作業版（生成器SHA-256 `fa89bee11cf3d8028430fbc4018ad9892557b4690b2f3f986dcf0aaea983477d`）を使い、`74294c5` のクリーンビルドでも全11入口の生成可否と8件のCのhash、追加Lua入口のCのhashを再確認しました。

[大きい入力の準備](#simdを含む大きい関数)で作成したディレクトリを `INPUTS` に指定します。

```sh
NIRVANA_LUA_ELF="$INPUTS/lua/lua" python3 tools/dev.py cargo test --locked --test module -- module_region_source region_guard_keeps --include-ignored
python3 tools/dev.py cargo build --locked --bin nirvana
python3 tools/dev.py run -- sh -ec '
  mkdir -p "$1"
  target/debug/nirvana "$2/lua/lua" --symbol genlink --emit module-region-c > "$1/region.c"
  cmp docs/research/genlink-region.c "$1/region.c"
' sh '{out}' "$INPUTS"
```

### SQLiteの引用符走査と状態表

[固定SQLite 3.46.1](../tools/corpora/large-module-entries-v2.json) の `sqlite3_complete` は1,331 bytesです。[無編集の生成C](research/sqlite-complete-result.c)の入口は `nirvana_readable` です。元ソースは検証だけに使いました。

#### 分岐表を見落とした理由

`f551e09` では[初期表](research/source-recovery-audit.md#長い関数で試す二つの反例)の検出が0件でした。直接辺で到達する281命令で旧探索順を再現すると、ループ側だけで64経路を使い切りました。39経路で深さ64に達し、基点を設定するゲストPC `0x5d570` は一度も通りませんでした。

`a31ccb4` では入口から幅優先で先行辺を並べ、間接分岐から最短の入口経路を先にたどります。探索上限は同じです。`0x5d5ca` の符号付き相対表は26/26枠、5/5行先、[初期画像との不一致](../tests/module/sqlite_complete.rs)は0件です。未探索の経路があるので `context_limited_branches` と未知行先への出口は残します。

#### 生成Cを読む

`2c10bbd` でRET直前のRAXを観測できるようにし、`8ba146d` で状態表の役割名と1 byteの範囲判定を復元しました。

- 文字から34を引いたキーの0と5が二重引用符と単一引用符です。初期画像ではどちらも行先が `382512` です。実際の行先が一致すると [bb12](research/sqlite-complete-result.c#L151) に進み、同じ引用符が現れるまで内側のループで読み進めます。途中のセミコロンは外側の判定に戻りません。閉じる前にNULが来ると [bb38](research/sqlite-complete-result.c#L369) でRAXが0になります。
- 引用符が閉じた後は `token = 2`、外側のセミコロンは `token = 0` です。[bb10](research/sqlite-complete-result.c#L111) で `state = read8((uint64_t)state * 8 + 1205248 + token)` を実行します。行先を決める分岐表とは別のデータ表です。通常終了では `state == 1` を返します。
- `returned` が0なら `pc` は移転先または停止位置です。[表を書き換えるテスト](../tests/module/module_region_source.rs)では、未解決の行先がRETと同じ番地でも正常終了として扱いません。

#### 実行比較

[固定入力の検査](../tests/module/sqlite_complete.rs)で、同版の未変更の `sqlite3.c` を別にO0でコンパイルし、生成CをO0/O2・UBSanで実行しました。

- 引用符、コメント、空文字列、複文、トリガーを含む23件で、生成Cの終了PC・戻り値・RAM全体と、module実行IRの戻り値・RAM全体が期待値に一致しました。
- 同じ23件に加え、全256バイトを文頭、引用符内、コメント内、セミコロン後の4か所に置いた1,024件を使い、元ソースの戻り値との2,094比較で不一致0件でした。NULを置くとそこで入力が終わるため重複があります。

#### 再開可能なCの回帰検査

分岐表を復元した直後は新しい41命令が直接辺のSSAに含まれず、関数全体で局所変数を失いました。`69bbad5` では[再開時の値の復元](architecture.md#再開可能なcでの部分的な局所変数復元)を利用し、直接辺で到達する範囲の局所変数を維持します。

| `module-locals-c` の入口本文 | 変更前 | 変更後 |
| --- | ---: | ---: |
| 元命令のstep検査 | 281 | 322 |
| 局所変数 | 45 | 45 |
| 再開時の値の対応 | 3,526 | 3,526 |
| レジスタのみの命令 | 0 | 41 |
| 本文の行数 | 8,190 | 8,758 |
| 構造化の複製予算 | 562超過 | 644超過 |

8入力 × 12通りの命令予算 × O0/O2の192比較で、実行IRと生成Cの全レジスタ、PC、終了状態、残予算、fault情報、RAMのダイジェストが一致しました。[合流テスト](../tests/module/module_tail_dispatch.rs)では、レジスタ側でRAXを書き換えてから共通処理へ戻ります。

[固定11入口](../tools/corpora/large-module-entries-v2.json)のmodule IRと再開可能なCの生成成功は8/11のままです。7件は[以前のC](../tools/corpora/cold-regions-v1.m5.json)と同一hashです。変化したSQLiteと別枠のLua `genlink` はO0/O2再コンパイル成功、Luaの `module-region-c` は保存例と一致しました。測定には `69bbad5` コミット直前の実行ファイル（SHA-256 `2e26a7a313b4c5581760697b754b9355069ac837b9e8f9f1ac9fc208ccddb7b5`）を使用し、中断後の最後の2入口も同一ファイルで再測定しました。

SQLiteの `module-result-c` 保存例のSHA-256は `7611736440e22334e7690e5fd9e9d4cde195ed0cd4e7e3a37302fdd7e699ea1f`。支援コードを含め395行、ループ12個、goto 63個です。他のテストとの並行実行で一度30秒を超え、同じ上限で単独実行した際は27.73秒で生成できました。読者の理解度は未測定です。

[大きい入力の準備](#simdを含む大きい関数)で作成したディレクトリを `INPUTS` に指定します。テストのスタックは4,096 bytes、CLIは既定の65,536 bytesです。

```sh
NIRVANA_SQLITE_ELF="$INPUTS/sqlite/sqlite3" \
NIRVANA_SQLITE_SOURCE="$INPUTS/sqlite/sqlite-amalgamation-3460100/sqlite3.c" \
  python3 tools/dev.py cargo test --locked --test module -- sqlite_complete --include-ignored --test-threads=1
python3 tools/dev.py cargo build --locked --bin nirvana
python3 tools/dev.py run -- sh -ec '
  mkdir -p "$1"
  target/debug/nirvana "$2/sqlite/sqlite3" --symbol sqlite3_complete --emit module-result-c > "$1/result.c"
  cmp docs/research/sqlite-complete-result.c "$1/result.c"
' sh '{out}' "$INPUTS"
```

### bzip2の入力待ちと再開

[固定bzip2 1.0.8](../tools/corpora/large-module-entries-v2.json) の `BZ2_decompress` に `BZh!` を1 byteずつ渡します。ELFのSHA-256は `cf106e9c77e81ef294197a34a2a1c5df5e4212fa712b0bdad4358fd5bafd64f4`。以下はロードバイアス `0x10000` 込みのゲストPCです。

| 渡す文字 | 入口で読む状態 | 処理を再開するPC | 入力を消費した後の状態 | 戻り値 |
| --- | ---: | --- | ---: | --- |
| B | 10 | `0x19cf8` | 11 | 0 |
| Z | 11 | `0x1b150` | 12 | 0 |
| h | 12 | `0x1b0e0` | 13 | 0 |
| ! | 13 | `0x1b6a0` | 13 | −5 |

毎回 `0x19bd0` から呼び、`0x19c07` で引数の構造体の `+8` から状態を読みます。10は初期化へ、それ以外は状態から11を引き、範囲内なら `0x19cf1` で40枠の相対表から分岐します。最初の3回は次の文字がないので、`+0x20` に読み込んだビット列、`+0x24` に残りビット数0を残します。共通の保存処理は `0x1b260` から始まり、`+0xfa24` から `+0xfa8f` までの108 bytesを書き戻します。`0x1b33b` で通常のRETを実行します。4回目はブロックサイズに使えない文字を読み、同じ保存処理を通ってエラーを返します。状態13だけでは入力待ちと異常終了を区別できません。

[固定入力テスト](../tests/module/bzip2_decompress.rs)では、呼び出し間でRAMを保持し、命令予算で各処理の入口、保存途中の `0x1b2fe`、RET直前で止めます。中断時はPCとレジスタを引き継ぎ、通常のRET後は新しい引数と入口から実行します。元の `decompress.c` を含む同版のソースをO0/O2で別途コンパイルし、表の値、入力位置、ビット列、保存域の初期化を確認しました。保存域は初回に非ゼロで埋めます。さらに各回の保存途中で先頭4 bytesを上書きし、再開後に保存命令が0を書き戻すことも検査します。このヘッダ試験はメモリ確保の前で終わります。確保以降は[バッファ解凍](#bzip2のバッファ解凍)で別に検査します。

```sh
NIRVANA_BZIP2_ELF="$INPUTS/bzip2/bzip2" \
  python3 tools/dev.py cargo test --locked --test module -- bzip2_decompress --ignored
```

テストのスタックは131,072 bytesです。4回の呼び出しで各3回の中断と1回のRETを比較し、生成CのO0/O2で合計32回、実行IRと終了状態、PC、80レジスタ、RAM全体のダイジェストが一致しました。この実行テストでは下記の再コンパイル時間ゲートを適用していません。

#### 同じELFに対する局所変数の復元

次の比較はCLIの既定スタック65,536 bytesで生成した `module-locals-c` です。関数行数は識別コメントから末尾の波括弧までを含みます。代入数は対象関数の再開時に出力した行だけを数えます。

| 生成器の状態 | 局所変数を使える命令 | 再開時の代入 | 関数行数 | C全体のbytes |
| --- | ---: | ---: | ---: | ---: |
| 変更前、局所変数を断念 | 0 / 2,686 | 0 | 33,766 | 2,216,196 |
| 局所変数を復元、全PCで個別に読込み | 2,656 / 2,686 | 60,400 | 109,861 | 3,531,957 |
| [共通の読込みをまとめた版](research/bzip2-decompress-profile.json) | 2,656 / 2,686 | 6,110 | 55,571 | 2,355,205 |

変更前のCのSHA-256は `ad983eee55c14d058b66abef0c47382ef7d758d64b79603262670bdf1930d7a4`、中間版は `3ee7725b9482add1d4d0e5728a5b169c86e83581d2a4af6c3b82d0c3de699fe9` です。最終版の生成器は `6c2cb11a727c1331e0f67233dccdf49d3122c6b78329400c3d140b4aaccbf412` です。同じ入力で `module-ir` と公開の `module-values` はいずれも変更前と同じhashです。公開の値解析は引き続き4関数中3関数で成功し、`BZ2_decompress` は上限で止まります。既定の各段30秒・1 GiB・出力16 MiBで、最終版と同じhashのCはGCCのO0再コンパイルに成功し、O2は時間切れでした。

局所変数の復元でCの総量は変更前より増えています。143個の共通の読込みを出しても、再開表は11,456行を占めます。特に状態11〜13の入口そのものは、間接分岐からしか入れない30命令に含まれます。後続の局所変数を復元した範囲に合流するときに値を読み直します。既約な制御フローのため構造化は関数全体で退避します。次は状態ごとの入口と共通の保存処理を、再開表から分けて読めるかを判定します。

#### 関数全体の構造化が難しいときのループ復元

[変更前](research/bzip2-decompress-profile.json)は基本ブロック内で次の命令へ進むたびに `goto nv_step_…` を出力していました。変更後は、次の命令へ順に進める場所と、繰り返しや脱出をループで書ける場所を分けました。PCごとの再開表は保持しています。関数全体の構造化に失敗した理由も同じです。

[ヘッダ検査の生成Cの計測](research/bzip2-decompress-header-profile.json)では、2,686命令を重複なく配置し、59個のループを生成しました。再開表より前の本文で命令ラベルへ飛ぶ `goto` は267件、再開表へ戻るものは入口を含めて24件、終了処理へ飛ぶものは2,736件です。終了処理には命令予算の検査が含まれます。

状態11の先頭 `0x1b150` で残りビット数を読み、局所変数を復元して `0x1b153` で状態を書きます。そのまま `0x1b19c` のテストを先頭とするループに進みます。ここまで再開表への移転はありません。8 bit以上あればループを抜け、足りなければ `0x1b160` で入力残量を読みます。`0x1b166` から入力待ちの共通処理 `0x1bab8` へ行く辺は明示的なジャンプとして残ります。次の入力を取り込めた場合、離れた場所にある入力カウンタの桁上がり処理 `0x1bd50` もループの中に配置します。これらの意味は元ソースと実行経路で確認したものです。型名やフィールド名の自動復元はまだできていません。

**同じ入力での比較。** `8bc4a6f` と変更後の生成器（SHA-256 `be119058122f44d2d20c139a993441e34edff4845d2a91a8409e3532eb239a47`）で、既定のスタックサイズと従来の各段30秒・1 GiB・16 MiB上限を使いました。対象は `module-locals-c` の入口関数だけです。左から右へ変更前と変更後を示します。

| 関数 | 命令ラベルへのgoto | 再開表へのgoto | 終了処理へのgoto | 部分的なループ | 関数行数 |
| --- | ---: | ---: | ---: | ---: | ---: |
| SQLite `sqlite3_complete` | 377 → 63 | 35 → 35 | 327 → 327 | 0 → 9 | 8,761 → 8,480 |
| Lua `genlink` | 44 → 17 | 1 → 1 | 41 → 41 | 0 → 0 | 683 → 656 |

bzip2は変更前が2,956件、52件、2,736件、0個、55,571行でした。変更後のCLI生成は2回とも30秒で停止し、同条件の比較は未成立です。上のヘッダ検査は同一ELFを使いますが、スタックが131,072 bytesで生成時間の制限も異なるため別枠にしました。ホスト負荷と実装変更の影響は切り分けていません。

**実行検査。** 変更後もヘッダの32比較とSQLiteの192比較が一致しました。[複数入口のテスト](../tests/module/module_readable_render.rs)では、二つの既約な領域の手前に自然ループを置き、全命令のPCから5種類の予算で実行しました。[既存の再開検査](../tests/module/module_outline.rs)でも28,392入力を3種類の生成CとO0/O2で実行し、170,352比較で終了状態、PC、レジスタ、RAM全体が一致しました。この件数は小さな検査用プログラムの結果で、bzip2全体の網羅率を示すものではありません。

#### 状態11の比較式

上記のタイムアウト後、同じbzip2 ELF、既定のスタック、各段30秒・1 GiB・出力16 MiBで `--symbol BZ2_decompress --emit module-locals-c` の生成を再測定しました。変更前の `21e2c37` と[比較式の復元](architecture.md#比較式と命令途中からの再開)を加えた版の両方が時間内に完了しました。生成C全体のSHA-256は順に `c0785b6f40c5c945da1740cbe06fdbc0992b6f72911fd85a77af46c8cdc89b35`、`a2ac7c0bc3be46b9052f9f453028cc151a01b8637b5515a95034d060977d83ef` です。生成速度と再コンパイルの時間ゲートは今回の判定対象外です。

入口関数で通常経路の比較を直接書いた箇所は0件から118件に増えました。関数は53,723行から51,575行に減りました。共通化したフラグ更新関数はこの行数に含みません。ループ59個、命令ラベルへのジャンプ267件、レジスタだけで実行する30命令は変わりません。

| 比較PC → 分岐PC | 通常経路で計算する式 | 成立した場合の処理 |
| --- | --- | --- |
| `0x1b19c` → `0x1b19f` | `nirvana_signed32(v_39) > 7` | 8 bit以上あるので取込みループを抜ける |
| `0x1b164` → `0x1b166` | `(uint32_t)v_71 == 0` | 入力が尽きたので `0x1bab8` へ行く |
| `0x1b1ac` → `0x1b1ae` | `(uint8_t)v_122 == 'Z'` | 次の文字の処理へ進む。不一致なら `0x1b144` で −5 を設定する |

変更後も固定bzip2のヘッダ32比較とSQLiteの192比較が一致しました。表の右列は元ソースと対応付けた解釈です。生成器は局所変数の番号と演算の幅を復元しました。入力残量などのフィールド名や、`0x1b260` 以降の保存処理のまとまりは推定していません。

[複数入口の検査](../tests/module/module_readable_render.rs)では46命令それぞれから予算0、1、2、7、64で実行しました。初期状態を標準のものと、比較する値にかかわらずCF、ZF、SF、OFを2、3、4、5に設定したものの2通りにしました。3種類の生成CをO0/O2とUBSanで実行し、2,760比較で実行IRとPC、全レジスタ、予算、障害情報、RAMのダイジェストが一致しました。比較から分岐までの間に被比較レジスタが上書きされる例は、フラグ式のまま残ることも検査しました。

#### 入力待ちの変数名

同じELFと生成条件で、`8cee999` の比較式に[フィールドの根拠](architecture.md#入力を補充するループの変数名)が付くかを調べました。状態11の比較PC `0x1b19c` と `0x1b164` で、生成Cからそれぞれ次の2行を抜き出しました。

```c
const int32_t buffered_bits = nirvana_signed32(v_39); /* inferred: r[3]+0x24, load 0x1b150, store 0x1b17e */
nv_pending = buffered_bits > 7;
```

```c
const uint32_t input_remaining = (uint32_t)v_71; /* inferred: r[10]+0x8, load 0x1b160, store 0x1b192 */
nv_pending = input_remaining == 0;
```

残りビット数は8増やして `+0x24` に、入力残量は1減らして `+0x8` に書き戻します。表は各経路の読込み、比較、書込みのPCです。読込みと書込みは同じ反復で必ず両方を実行するわけではありません。

| 状態 | `buffered_bits` | `input_remaining` |
| --- | --- | --- |
| 11 | `0x1b150` → `0x1b19c` → `0x1b17e` | `0x1b160` → `0x1b164` → `0x1b192` |
| 12 | `0x1b0e0` → `0x1b12c` → `0x1b10e` | `0x1b0f0` → `0x1b0f4` → `0x1b122` |
| 13 | `0x1b6a0` → `0x1b6ec` → `0x1b6ce` | `0x1b6b0` → `0x1b6b4` → `0x1b6e2` |

入口関数の比較118件中、名前と根拠を付けた比較が0件から6件になりました。局所宣言とスコープの分だけ51,575行から51,593行に増え、命令2,686件、部分ループ59個、命令ラベルへのジャンプ267件は同じです。生成CのSHA-256は `178e6a9624ed5ad101c5af7063d313ba4863c46ef8a86cd83f506bbd127f95f0`。この6件は開発用の同一関数にある類似経路で、別のプログラムでの精度は未測定です。

[別のレジスタと更新順を使った検査](../tests/module/module_readable_render.rs)では、同じ構造体に4フィールドを置き、16 bitを要求するループでも両方の名前を確認しました。入力残量0、1、2と6種類の予算を組み合わせ、3種類の生成CをO0/O2とUBSanで実行して108比較が一致しました。シフト量の変更、フィールドの重なり、ポインタの増分変更、残量の書込み先変更、ビット数の読込み元変更の5例には名前を付けませんでした。固定bzip2の32比較、SQLiteの192比較、複数入口の2,760比較も一致しました。

#### 入力待ちと異常終了が合流する保存処理

同じbzip2のELFと `module-locals-c` の既定設定で、[共通の書き戻し](architecture.md#戻り値と共通の書き戻し)を調べました。状態11の入力残量とヘッダの検査から、次のラベルを追えます。

| 通常の実行での条件 | 値を設定するPC | 生成Cのラベル | 合流時のEAX |
| --- | --- | --- | --- |
| `input_remaining == 0` | `0x1bab8` | `nv_step_1930_result_i32_0` | `0x0` |
| 取り出した文字が `'Z'` と異なる | `0x1b144` | `nv_step_1349_result_i32_neg5` | `0xfffffffb`（符号付き32 bitで−5） |

どちらも `nv_step_1420_writeback`（`0x1b260`）に合流します。保存先は `r[3]+0xfa24` から `r[3]+0xfa8f` までの108 bytesです。4 bytesの書込みが13回、8 bytesが1回、16 bytesが3回あります。例えばアドレス順では最後の8 bytesを `0x1b2f7` で書いてから、先頭16 bytesを `0x1b2fe` で書きます。この17回は機械命令の書込み回数で、元の構造体のフィールド数は推定していません。スタックの検査を通って `0x1b33b` で戻る経路では `RAX` の値が保存されます。検査失敗側の `0x1c495` は別経路です。

**比較結果。** `0d2efdf` では合流先のPCと命令だけが表示されました。`3d3161d` は直前の代入から20本の直接流入辺のうち12本を特定しました。さらに同一ブロック内で最後の定義を追うと[20本の値と17回の書込み](research/bzip2-header-writeback.json)を特定できました。戻り値を符号付き32 bitで解釈すると0が9本、−4が8本、−5、−3、4が各1本です。条件付きの3本は `0x1b0cf`、`0x1c03a`、`0x1c4a7` で分岐が成立した経路に限ります。ヘッダ以外の経路を含むので、0を返す9本がすべて同じ理由で停止するとは解釈できません。

固定ELFの `objdump -d --no-show-raw-insn -Mintel` から `b260` へのジャンプ19本と直前からの流入1本を取り、各辺の前にある即値設定または自己XOR、分岐の位置、書込みの順序と幅、RETの位置を照合しました。アドレスにロードバイアス `0x10000` を加えた結果がすべて一致しました。対象は静的な直接辺であり、任意PCからの再開や動的な到達性を示すものではありません。生成Cの関数行数51,593、命令2,686、ループ59、命令ラベルへのジャンプ267、直接比較118はいずれも同じです。変更後の生成は30秒・1 GiB・16 MiBの上限内で完了しました。

**実行検査。** 固定bzip2のヘッダ32比較、SQLiteの192比較、複数入口の2,760比較、入力補充の108比較が一致しました。加えて[共通の保存処理のテスト](../tests/module/module_readable_render.rs)では `main` の先頭から最初のRETまでの13命令すべてを開始位置にし、2入力と3種類の命令予算で78ケースを作りました。初期RAXは設定予定の値とは異なります。3種類の生成CをO0/O2とUBSanで実行し、468比較でPC、レジスタ、予算、障害情報、RAMのダイジェストが一致しました。初版のテストでは `main` の前にある別関数のRETで走査が終わっていたため、対象入口と件数を検査するよう直して再実行しました。保存先の穴、重なり、ベースの書換え、戻り値の上書き、同じ定数への合流、定数以外による上書きの6例には名前を付けませんでした。

#### 状態11の入力補充を同じ命令区間で比較する

固定ELFから `BZ2_decompress` を選び、`module-locals-c` の生成順で `0x1b19c` から `0x1b1a1` の直前までを比較しました。[変更後の56行](research/bzip2-state11.inc)には21命令分の予算検査と、途中再開に必要なレジスタへの代入も含まれます。命令ラベルを含む行の途中で切らず、両端とも行頭を使いました。[比較記録](research/bzip2-refill-comparison.json)にELFと生成物のハッシュ、各命令のPC、変数の定義、11入口の成否を残しました。

| 観測 | `b7555ec` | `bb1841d` |
| --- | ---: | ---: |
| 補充ループの行数 / bytes | 332 / 12,350 | 56 / 3,016 |
| 区間内に直接現れるフラグ参照 / 代入 | 44 / 35 | 0 / 0 |
| 入口関数の行数、うち再開表 | 51,593 / 11,456 | 19,271 / 9,532 |
| 入口関数での直接比較 / 再開時の条件復元 | 118 / 0 | 161 / 245 |
| 再開表の代入（共通の初期値を含む） | 6,110 | 3,941 |
| 命令ラベル / 再開表へのジャンプ | 267 / 24 | 267 / 24 |
| 終了処理へのジャンプ / 予算切れの早期リターン | 2,736 / 0 | 50 / 2,686 |
| C全体の行数、うち関数外の支援コード | 62,482 / 7,073 | 29,479 / 7,445 |

**何が読めるか。** `buffered_bits > 7` で取込みを終え、`input_remaining == 0` なら0を返す保存経路へ進みます。`input_cursor` から1 byte読み、左に8 bitずらした `shifted_buffer` と合わせ、`refilled_buffer` を書き戻します。入力の累計を増やした結果で上位語に繰り上がるか判定します。カーソルと残量の保存後も、累計の値を読み直しません。元の算術命令のフラグと一時値の計算は支援関数に残ります。分岐の削減、実行速度、読者の正答率はこの短縮だけからは判断できません。

**照合。** `objdump -d --no-show-raw-insn -Mintel` の番地に `0x10000` を加え、3ループ計24個の定義の命令種と書込み先レジスタ、メモリ上の加算41個と減算2個からJEまでの全PC、保存処理の20入力と17書込みを照合しました。名前の分離だけを行った案では、分岐の両側へ同じ値を渡すためにZFを読み直していました。検査済みのコピー列が一致した場合は一度だけ実行します。

**実行。** [固定bzip2のテスト](../tests/module/bzip2_decompress.rs)は従来のヘッダ32比較に、各命令での停止、累計の繰上がり、残りビット数と入力先が重なる場合、入力の読込み障害を含む118比較を加え、全150比較が一致しました。スタックは131,072 bytesです。[小さな対照例](../tests/module/module_readable_render.rs)ではレジスタ配置と順序を変えた補充ループ450比較、同じメモリへの後続書込み240比較、比較後へジャンプ表から直接入る例192比較が一致しました。後者の表は書換え可能で、途中入口に関するヒントも与えています。小さな例は実行IRと3方式のCをO0/O2・UBSanで比べています。

**11入口。** [固定した開発集合](../tools/corpora/large-module-entries-v2.json)で各段30秒、1 GiB、出力16 MiB、既定スタック65,536 bytesを使いました。両版で実行IRの出力と失敗箇所が一致し、C生成とO0再コンパイルはいずれも8/11でした。O2は6/11から8/11になりました。以前時間切れだったbzip2の2入口は今回19.8秒と21.1秒で完了しました。ホスト負荷が異なるため、時間の短縮は未判定です。3件の `main` はSQLiteの `0xb9c8e`、Luaの `0x2d673`、bzip2の `0x20213` で引き続き復号できません。

#### 前方の条件分岐

上と同じELF、既定スタックの `BZ2_decompress` で13箇所の前方分岐を `if` に復元しました。命令間のジャンプは267本から254本、関数は19,271行から19,284行になりました。命令2,686箇所、ループ59個、再開表へのジャンプ24本は同じです。状態11の入力切れから `0x1bab8` への移転は共有出口なので残しています。生成CのSHA-256は `6ef32ab7bd8e9bb8e43f0583c38dd6397d105c9bb22e027b69bbfedd68f4115a` です。

[入れ子のテスト](../tests/module/module_readable_render.rs)では12命令それぞれから6入力、5種類の予算で実行し、3方式のCとO0/O2・UBSanで2,160比較が一致しました。外部から別の辺が入る場合はジャンプを維持します。固定bzip2の150比較、SQLiteの192比較とLuaの再開検査も通りました。

#### 再開可能な状態分岐

[実際の分岐先を検査する処理](../src/codegen/module_readable/selectors.rs)は、初期画像の表から得たキーと、現在のRAMから計算したPCの両方が一致した場合に各処理へ直接進みます。対応が崩れた場合は実際のPCで判定し直します。すでにキーで検査したPCが残ったときは再開表を経由するので、表の書き換え時には検索が1回増え得ます。`77b4735` では、[制御の再検査](../src/codegen/module_readable/partial/arms/placement.rs)に通った22個の処理を `case` 内に移しました。命令ラベルへのジャンプは209本から187本になりました。

次に、レジスタを直接使う1命令だけの入口と、その次にある局所変数を使う処理の境界を調べました。[共通化](../src/codegen/module_readable/selectors/shared.rs)の前後で、上と同じELF、既定スタック、`module-locals-c` の `BZ2_decompress` だけを比較しました。

| 観測 | 配置後 | コピー共通化後 |
| --- | ---: | ---: |
| 関数の行数 | 19,262 | 18,701 |
| 再開表の前でレジスタから局所変数へ単独代入 | 1,201 | 640 |
| 命令ラベル / 再開表へのジャンプ | 187 / 14 | 187 / 14 |
| 異なるPC / 重複した命令位置 | 2,686 / 0 | 2,686 / 0 |
| 部分復元したループ / 条件分岐 / 直接比較 | 59 / 27 / 204 | 59 / 27 / 204 |
| 再開表の行数 / 代入 | 8,973 / 3,339 | 8,973 / 3,339 |

28か所から585行の代入を除き、状態分岐の前に24行を追加しました。差分の各代入について、分岐前と再開表の両方に同じ読込みがあり、対象の命令がそのレジスタを書き換えないことを検査しました。状態11の入口で最初に残りビット数を読む命令は `r[1]` を更新します。この値を含む4行は命令の後に残ります。再開表以降はバイト単位で一致しました。生成物全体のSHA-256は順に `79b21585fc485602698f7b871c372230eaaa1e49e1631f9a7e3ec76795198907` と `23bd0f9d936b0456c2966805eed77b8d3ff7a4d975a04cc9c0756196116b8182` です。

[実行比較](../tests/module/bzip2_decompress.rs)では、40枠それぞれで、通常の分岐、入口直後での停止と再開、別の枠への書換え、保存した値を変えて先頭命令の前後で止める実行を使いました。280観測に[ヘッダと入力待ち](#bzip2の入力待ちと再開)の75観測を加え、O0/O2の計710件で、PC・全レジスタ・RAMのダイジェスト・予算・停止理由がIRに一致しました。これとは別に[バッファ解凍](#bzip2のバッファ解凍)で部分出力と呼出し先を検査します。

#### 40枠の入力補充を読む

固定した `BZ2_decompress` の状態11から50は、分岐命令 `0x19cf1` が使う相対表の枠0から39に対応します。最初の[未編集の生成C](research/bzip2-refill-region.c#L61)は `43e3b53` の枠0です。入口 `0x1b150` でのレジスタ3が `bit_state`、10が `input_stream` です。残りビット数が7以下の間に入力を取り込み、下位の消費量カウンタが0になったら上位を増やします。補充後のバッファを読み直し、取り出したバイトと `'Z'` を比較します。

| 枠0を離れる理由 | 次に実行するPC | 領域外にある処理 |
| --- | --- | --- |
| 入力が足りない | `0x1bab8` | `eax` を0にして `0x1b260` の保存処理へ |
| 読んだ文字が異なる | `0x1b144` | `eax` を−5にして同じ保存処理へ |
| `'Z'` を読んだ | `0x1b0e3` | 状態12の処理に合流。次回の分岐表から入るPCは `0x1b0e0` |

枠ごとのCは、選択した行先に入ったときの入力で開始します。実行する範囲は出口の直前までで、観測対象は出口PCとゲストRAMです。任意のPCから再開するには前節の `module-locals-c` を使います。この比較で使った `43e3b53` は関数入口で2,048命令の上限に達しました。現在は[直線部分をまとめて](architecture.md#長い入口領域を一つの関数として読む)入口からも読めます。

[比較記録](research/bzip2-region-comparison.json)の初期版 `3ae4cb1` は枠17、18、21でベクトル命令の前に止まり、ループまで到達するのは37枠でした。レジスタだけを扱うXMM命令を展開すると13枠で境界が変わり、枠と出口の組合せは97通りから101通りに増えました。以下は**40枠すべてで入口PC、引数レジスタ列、出口PCと種類、読出しと書込みの呼出し総数が枠ごとに一致**した比較です。

| 生成器 | 本文行数 | 本文bytes | `goto` | `for (;;)` | `while` 条件 | `continue` | `value`＋番号の出現回数 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `e8e5a77` XMMのレジスタ演算を含む | 1,805 | 64,086 | 4 | 44 | 1 | 45 | 1,271 |
| `da2d763` ループ出口と符号付き比較を復元 | 1,716 | 58,138 | 0 | 2 | 43 | 42 | 1,259 |
| `43e3b53` 入力の役割、桁上がり、宣言位置を復元 | 1,471 | 68,506 | 0 | 2 | 43 | 2 | 61 |

本文は関数宣言の先頭から閉じ波括弧までです。補助関数や末尾の改行は含めません。`while` には後判定を含めます。比較表の3版で読み出し381か所、書込み355か所、生成と厳格なC11でのO0/O2再コンパイルは各40/40です。新しい変数名と16進の出口表記で本文のバイト数は増えました。最長行は333文字から214文字になり、最後の版では枠21の引数列です。枠21では反復を続ける場合にだけ行う更新があり、内外に `for (;;)` が残っています。読みやすさの数値は出力の特徴であり、読者の理解度は未測定です。

[実行比較](../tests/module/bzip2_region.rs)では、まず領域IRと、同じPCから実行して出口直前で止めた元のモジュールIRで、実行した命令PC列、出口PC、RAM全体を比較します。次にUBSanを有効にした生成Cで出口PCとRAM全体を照合します。全枠で各8入力を与え、101通りの出口に少なくとも一度到達しました。全入力の網羅性や不正なメモリアクセス時の再開はこの検査の対象外です。

| 検査 | O0とO2の実行比較数 |
| --- | ---: |
| 40枠 × 8入力、各65,536 bytesのRAM | 640 |
| 先頭3枠、全256バイト値、境界、桁上がり、メモリの重なり | 1,752 |
| 3枠でXMM由来の添字、ビットマップとセレクタ | 216 |
| 枠16で復元した位置、符号付き上限と32 bitの折返し | 144 |

合計2,752比較が一致しました。検査間で入力の重複は許しています。保存した `e8e5a77` の40ファイルも同じ640比較で一致しました。再現時は[再開の検査](#bzip2の入力待ちと再開)と同じ `INPUTS` を指定します。各生成・コンパイルは30秒、1 GiB、出力16 MiB、CLIの既定スタックは65,536 bytesです。

```sh
python3 tools/dev.py cargo build --locked --bin nirvana
python3 tools/dev.py run -- python3 tools/audit_region_slots.py --inputs "$INPUTS" --out '{out}'
NIRVANA_BZIP2_ELF="$INPUTS/bzip2/bzip2" \
  python3 tools/dev.py cargo test --locked --test module -- bzip2_region --ignored
```

[監査ツール](../tools/audit_region_slots.py)は終了時に集計を表示します。各枠のCと詳細を残す場合は空の保存先に `report.json`、`jumps.json`、`s0.c` から `s39.c` を退避します。自分で生成し信頼できる保存先を `NIRVANA_BZIP2_REGION_REPLAY` に指定すると、全枠の検査で引数と境界を確認した後、そのCをコンパイルして実行します。

#### bzip2の関数入口から状態保存まで

[未編集の `module-result-c`](research/bzip2-entry-result.c#L160) は関数の入口 `0x19bd0` から始まります。`BZ2_decompress` のヘッダ検査、再開時の分岐、入力切れと異常終了が合流する保存処理を、同じC関数の中で追えます。

* [分岐表](research/bzip2-entry-result.c#L261)では、実際にメモリから読んだ行先PCを `switch` で判定します。`initial state` は初期画像の表と照合した注記です。変更された表が未知のPCを返した場合は、そのPCを返して止まります。
* [状態11](research/bzip2-entry-result.c#L493)では、入力切れは `set_result_0`、文字が `'Z'` と異なる場合は `set_result_neg5` に進みます。どちらも [`write_state`](research/bzip2-entry-result.c#L707) で次回のための値を保存します。
* [状態40と41](research/bzip2-entry-result.c#L1109)では、`bit_width` ビットを取り出した後、表と比較しながら `code_bits` に1ビットずつ追加します。[`ensure_bits`](research/bzip2-entry-result.c#L151) は反復ごとに入力ポインタを読み直します。状態11では入口で読んだ値を使い続けます。

**範囲**　元の2,686命令位置のうち、既知の辺で到達する2,219地点を残しました。1,661命令を331列にまとめ、行先を検査する41地点を加えた表示用IRは930地点です。2,219地点には、直前で止まる [12か所の境界](research/bzip2-entry-result.c#L4) を含みます。内訳はCALLが8か所、繰り返し文字列命令が3か所、RETが1か所です。RETに到達すると `returned` が1になり、`rax` に実行直前の値が入ります。入口の領域だけでファイル全体を展開することはできません。

[同じELFの比較記録](research/bzip2-entry-comparison.json)では、引数レジスタ、分岐表、出口の種類とPCを固定しました。各行は厳格なC11のO0とO2でコンパイルが通ったものです。

| 観測対象 | 生成器 | 行 | bytes | `goto` | `case` | 初期値のない整数宣言 | `value`＋番号の出現回数 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 出口PCとRAM | `13062fd` | 3,202 | 108,655 | 354 | 0 | 831 | 3,967 |
| 出口PCとRAM | `77b29fe` と `2f22dec` | 1,325 | 53,583 | 125 | 40 | 38 | 957 |
| 上記とRET直前のRAX | `13062fd` | 3,221 | 109,530 | 356 | 0 | 831 | 3,982 |
| 上記とRET直前のRAX | `77b29fe` | 1,345 | 54,926 | 161 | 40 | 39 | 957 |
| 上記とRET直前のRAX | `2f22dec` | 1,345 | 54,839 | 151 | 40 | 39 | 957 |

[配置を変えた比較](research/bzip2-entry-order.json)では、[状態の分岐直後](research/bzip2-entry-result.c#L705)に、入力切れの戻り値0と共通の保存処理を置きました。補充ループそのものが関数呼出しにまとまった21か所で、入力不足なら `break` で進めます。[異常終了](research/bzip2-entry-result.c#L758)の−4を設定するためのジャンプは11本増え、全体で10本減りました。出口PCだけを示すCと全40枠はバイト単位で一致しました。旧版を再実行した際、枠の検査が古いビット連結式を探していることが分かり、`a9255f5` で更新しました。全枠で式全体の一致を要求し、両版の出口とRAMを再確認しました。

行とbytesは関数本体と生成された補充用の補助関数を各1回数え、両版共通のメモリアクセス等の支援コードを除いています。新しい両形式には `for (;;)` が12個、`while` が5個あります。うち1個の `while` は37か所から呼ばれ、残り4個と合わせると補充の検査は41か所です。補助関数の読み書きを呼出し元ごとに数え直すと各版とも読出し530か所、書込み563か所です。実行時の回数は入力で変わります。

**実行比較**　[入口のテスト](../tests/module/bzip2_region.rs)ではスタックを131,072 bytesに設定します。初期状態10と表の40状態、1 byte入力、消費量の桁上がり、負の残量、分割入力、重なったアドレス、変更した分岐表など208入力を使いました。領域IRを実行して列を展開し、元のモジュールIRの実行と、命令PC列、出口PC、全レジスタ、RAM全体を比較します。生成Cでは出口PCとRAM全体、戻り値を含む形式では復帰の有無と復帰時のRAXも比較します。各版で208入力 × 2形式 × O0/O2の832件がUBSan付きで一致しました。別に、復元した符号幅が0の3状態で起きる読出し失敗は両IRで照合しました。不正アクセス時の読解用Cは停止し、障害の詳細や再開状態を返しません。

次の手順は既定の65,536 bytesのスタックでCを計測し、続いて入口テストを実行します。計測時の上限は各段階30秒、アドレス空間1 GiB、出力16 MiBです。

```sh
python3 tools/dev.py cargo build --locked --bin nirvana
python3 tools/dev.py run -- python3 tools/audit_region_slots.py \
  --check-entry --inputs "$INPUTS" --out '{out}'
NIRVANA_BZIP2_ELF="$INPUTS/bzip2/bzip2" \
  python3 tools/dev.py cargo test --locked --test module -- \
  bzip2_region::entry_projection_reaches_all_states_and_observes_actual_targets_and_ram --ignored
```

比較用に残す場合は `python3 tools/dev.py run --keep -- ...` で保存した `out` を、次の計測の前に `target/checkpoints` 配下の空の保存先にコピーします。`--keep` の保持枠は入力データを含めて直近2件、合計512 MiBです。[`python3 tools/compare_region_slots.py BEFORE AFTER`](../tools/compare_region_slots.py) は2組の保存先から入口2形式と全枠のCを読み直し、ハッシュ、引数、出口、読み書き、コンパイル条件を検査します。静的な再計測に実行比較は含みません。入口テストに `NIRVANA_BZIP2_ENTRY_REPLAY` で自分が生成した信頼できる保存先を渡すと、保存した `entry.c` と `result.c` を再コンパイルして実行します。

### bzip2のバッファ解凍

**どこまで戻せたか。** 固定bzip2 1.0.8の `BZ2_bzBuffToBuffDecompress` を起点に、圧縮済みのバイト列から出力を得るまで実行しました。既定では8関数を読み込み、最初の動的な確保要求で `UnknownTarget(0x1cab0)` になります。`e54171d` の [`--follow-callbacks`](machine-frontend.md) を有効にすると、初期化処理がアドレスを保存する `default_bzalloc` と `default_bzfree` が加わり10関数になります。両者ともゲストの機械語から生成します。間接呼出しの行先を固定する変更はありません。

**元のライブラリとの照合。** [65入力](../tests/module/bzip2_buffer.rs)を、同じ配布アーカイブから独立にコンパイルした[元の関数](../tests/fixtures/bzip2-buffer/original.c)とモジュールIRへ渡しました。通常解凍と省メモリ解凍を使い、空入力の圧縮、全256種類のバイト、765個の連続するゼロ、反復列、固定seedの疑似乱数、余分な末尾、連結したストリームなどを含めました。正常時は圧縮前のデータとも比較します。異常時も戻り値、長さ、部分出力を含む1,024 bytesと前後各8 bytes、確保要求と解放の回数を照合しました。65件すべてで一致し、IRで2,670,327命令、異なる3,040地点を実行しました。数値は呼出し先を含みます。

| 期待する結果 | 件数 |
| --- | ---: |
| 解凍成功 | 22 |
| 出力が1 byte不足 | 14 |
| 途中で入力終了 | 12 |
| マーカーまたはCRCの破損 | 6 |
| 先頭の識別子または圧縮レベルが不正 | 4 |
| 指定回のメモリ確保に失敗 | 5 |
| 不正なモードまたはログレベル | 2 |

**生成Cの照合。** 無編集の `module-locals-c` を[実行用ドライバ](../tests/fixtures/bzip2-buffer/replay.c)に含めました。GCCのC11、O0/O2、警告をエラーに設定、UBSanで計130件を実行し、IRと終了状態、PC、実行済みと残りの命令数、80レジスタ、外部操作の回数、RAM全byteが一致しました。既定のスタック65,536 bytesに加えて、連続RAMの末尾へ入力・出力とヒープ用の1 MiBを追加しました。1件あたり200万命令、外部操作4,096回が上限です。実行検査のビルドは通常の30秒の生成・再コンパイル計測とは別です。

**外部依存。** テスト用の環境で `malloc`、`free`、`memmove` を扱います。IRは `Environment` を使い、生成Cは外部操作の直前に予算0で停止し、ドライバが対象のPCとRAM範囲を検査してから処理し、実際の戻りスロットから再開します。確保は16 bytes境界で、解放後の領域を再利用しません。生成C単体での汎用ヒープ、任意の外部関数、複数ブロックにまたがる大容量入力の検証は含みません。

[入力の準備](#大きいossの入力評価)で作ったELFとその隣の `bzip2-1.0.8.tar.gz` のSHA-256をテストで検査します。

```sh
NIRVANA_BZIP2_ELF="$INPUTS/bzip2/bzip2" \
  python3 tools/dev.py cargo test --locked --test module -- bzip2_buffer --ignored --nocapture
```

### 生成した関数ごとの調査

[静的な計測ツール](../tools/profile_module_c.py)は、未編集の `module-locals-c` を一つ読み、関数を行数の降順に並べます。次の実行例では一時ファイルを残さずJSONを標準出力へ書きます。

```sh
python3 tools/dev.py cargo build --locked --bin nirvana
python3 tools/dev.py run -- sh -ec '
  mkdir -p "$1"
  target/debug/nirvana "$2/bzip2/bzip2" --symbol BZ2_decompress --emit module-locals-c > "$1/decompress.c"
  python3 tools/profile_module_c.py "$1/decompress.c"
' sh '{out}' "$INPUTS"
```

状態11の入力補充だけを調べるには、上の計測コマンドに `--span 0x1b19c 0x1b1a1` を追加します。`--excerpt 0x1b19c 0x1b1a1` なら同じ範囲のCをそのまま出力します。開始ラベルの行を含め、終了ラベルの直前までを**生成順**に数えます。PCの大小は問いません。同じ関数内に各境界が一つずつ、この順にある場合だけ受け付けます。`flag_assignments` はその範囲内で直接フラグレジスタに書き込む式の数です。支援関数に含まれる代入は含みません。

- `sha256` で生成物を特定します。`start_line` は関数コメントの行、`resume_start_line` は再開表の開始行で、どちらも1始まりです。
- `locals_fallback` と `goto_fallback` は、局所変数の復元と制御の構造化をそれぞれ断念した理由です。`register_only_pcs` は部分復元時にレジスタのまま残したPCです。関数全体で局所変数を断念した場合は空の配列になります。
- `partial_loop_heads` は部分的に復元したループの先頭PCです。`body_step_gotos`、`body_resume_gotos`、`body_exit_gotos` は再開表より前の本文から、それぞれ命令ラベル、再開表、終了処理へ飛ぶ `goto` の数です。
- `partial_ifs` は部分復元した関数で、前方分岐を `if` にした箇所の分岐PCと本体の先頭PCです。
- `body_reloads` は再開表より前で、局所変数へレジスタを直接読み込む単独の代入行を数えます。
- `body_budget_returns` は各命令で予算が切れたときの早期リターンの数です。旧形式ではこの移転が `body_exit_gotos` に含まれます。ゲストの分岐と区別します。
- `direct_comparisons` は通常経路で比較を直接書いた箇所の数です。`comparisons` で比較PC、分岐PC、生成Cの行番号、式を確認できます。分岐PCだけから再開するときに使うフラグ式は数えません。役割を推定した場合は `inferred_operand` に名前、元の値、フィールドの位置、読込み・書込みのPCも記録します。
- `resume_predicates` は再開表でフラグから分岐条件を復元するPCの数です。`refill_definitions` は入力補充で推定した名前、計算結果を書いたレジスタ、PC、行番号です。再開表の読込みは含みません。
- `writebacks` は保存先の範囲とRETのPCを示します。`fields` は実行順の書込みPC、変位、バイト数、`results` は確認できた値の設定PC、EAXのビット列と符号付き解釈です。条件分岐の成立時に合流する場合は `taken_at` が分岐PCです。
- `steps` は複製を含む静的な命令位置、`resume_cases` は異なるPCの数です。`resume_reloads` は再開表と共通部分に出力した代入の数です。同じ代入の2回目以降を `repeated_resume_reloads` に数え、上位5組を `most_repeated_reloads` で示します。分岐先ごとに値が必要なので、重複件数をそのまま削除可能とはみなしません。
- 対象は現行のC出力形式です。PCと再開ラベルの対応を確認できない場合は失敗します。実行時間や読者の理解度は測りません。

## 観測と指標

指標`nirvana-control-topology-v1`は、入口・出口・return・分岐・残るflowをラベルにした有向多重グラフを使います。式・名前・分岐の極性を捨て、明示的に剪定された辺と入口から届かないblockを除きます。出口は保持し、単一後続のflowを縮約します。自己循環は残します。関数内のdispatcherも同じ規則で比較します。
距離は入口・出口を対応させ、nodeの追加・削除・ラベル変更とedgeの追加・削除をそれぞれ1と数えます。`exact`と、探索予算で止まった`upper_bound`を区別し、下限・上限・対応表・停止理由を保存します。対応表は`control_graph.graph_from_json`と`mapping_cost`で再計算できます。
探索の下限には、未対応ラベルの不足数と、固定した対応の内側・境界・残余に分けた辺数の差を使います。[全部分対応のoracle](../tools/tests/test_control_graph.py)で小グラフの下限と最短距離を照合します。

`--c-footprint`は[Clang JSON AST](https://clang.llvm.org/docs/IntroductionToTheClangAST.html)から`nirvana-c-ast-footprint-v1`を測ります。対象関数の演算・リテラル・型、条件式の規模、メモリ参照構文、checked read/write helperの呼出し箇所を記録します。局所変数を宣言順のIDへ対応付け、名前変更を吸収した条件・関数のfingerprintを保存します。`_Generic`は選択された式、`sizeof`は未評価のoperandを区別して数えます。重複条件は同じ構文の出現数で、可変な局所変数が各使用点で持つ値の同一性は別の解析対象です。helper呼出し箇所も静的な構文の観測です。元Cとの差分は指標ごとに示し、意味的な距離や総合点への換算は将来の対応解析で扱います。

`selected_c.result_origins`は、最終表示IRの意味付き結果とCの局所変数を対応付ける品質観測です。`selected-result-origins.json`に商・剰余・ビット数の値ID・代入位置・直接/途中/条件付きの文脈を保存し、同じC変数へ入るその他の定義も数えます。値IDの範囲と解析位置を明示し、Cの所属メンバ・件数を再検査します。元変数の推定精度と意味の検査は、それぞれ別の観測として扱います。

ASTの生データとhashを保持し、比較器が集計値とfingerprintを再計算します。Clang 18の版を固定し、対象外のAST構文・読取り失敗も全構成の分母に保持します。これにより、制御の距離だけでは見えない処理や条件の増減を確認できます。
配列は固定長を対象とします。可変長配列の宣言や`sizeof`には実行時の評価が関わるため、未対応として保持します（[C11草案 §6.5.3.4](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf)）。

`--state-memory-sites`は、固定の`state[4]` ABIについて元Cと生成Cの参照位置を対応付けます。`--c-footprint`と`--semantic-probe`を併用します。元Cの第0引数を、probeが記録したRDI（NirvanaのレジスタID 7）と生成Cの引数の対応へ結び、read/writeのバイトoffset・幅・静的な出現数を保存します。たとえば`state[2]`と、入口アドレスから16バイトの位置への8バイトアクセスを対応付けます。生成Cのconstなview初期値とアドレス式を使い、field名には依存しません。

動的添字、書換えられるアドレス引数、未解決の参照元や呼出しは`partial`として件数を残します。整数の切詰め・wrapは幅を保って扱います。これはABIの状態ワードとの位置の対応で、元の局所変数・型・格納値の同一性は次の評価対象です。生ASTとhash付きのABI情報から対応と集計を再検査し、対応範囲の喪失を比較結果へ記録します。

`--state-values`は、同じABIの元Cと生成Cを[型付きの値グラフ](../tools/evaluation/state_values/)へ変換し、返り値と32-byteの状態に差がある入力をSMTで探します。対象は整数演算、閉じた`if / return`、関数本体の後続ラベルへのgotoと、`while / for / do`です。gotoは現在の値のsnapshotを後続処理へ渡します。ループは16回まで展開し、`break / continue`と反復ごとの局所値を保持します。展開後にも実行が続く入力をSMTの差分条件へ加え、全入力で展開内に終了するときに同値性を判定します。残る反復がある場合は`unknown / loop_bound_exhausted`と入力を保存します。局所変数への代入は値のsnapshotへ、メモリはbyte列へ対応付け、部分書込みとcastの幅を保持します。x86-64 LP64、有効な状態ポインタ、状態内の参照、既知のchecked-memory helper契約を前提にします。各反復で確定する添字も扱い、sourceのポインタ演算は中間位置も状態object内かone-pastかを検査します。未知のsigned overflow・範囲外のsigned cast・ゼロ除算・未解決の参照・制御は、評価の未対応として記録します。

`equivalent_under_model`は4状態ワードの全域に対するモデル下の結果です。SATは値グラフで再実行し、`counterexample_under_model`として入力と差を保存します。sourceの変数名や寿命、機械語全体の正しさはそれぞれ別の評価項目です。無効ポインタのfault、全RAM、PC・予算は既存の具体実行検査へ結びます。値グラフの規模・fingerprintは構文的な補助観測として扱います。

値モデルv7は、生成Cのrecord・view・整数アドレスを宣言時の値として保存します。ループ内の宣言は各反復で捕捉し直します。signed演算は保守的な区間で候補を作り、幅を広げた独立のSMT式でcastの範囲・overflowなどの前提も検査します。前提の反例は`unknown / definedness_not_established`として再実行します。既知の整数helperには別の全域契約を使い、符号拡張、mask付き算術シフト、8/16/32-bitの商・剰余と、範囲内のsigned wordへの変換を扱います。helperの返り型も照合し、Cの整数昇格へ結びます。C演算の未定義動作とhelperの全域定義を区別します。

値モデルv8は、現在または祖先のblockの後続ラベルへ、値とメモリのsnapshotを渡します。各blockの自動変数は反復ごとに初期化状態を作り直し、合流ではguard付きの値・byte・viewを結びます。初期化済みメモリcontextも経路ごとに保持します。空の初期化・増分を持つforの直前ラベルへの移転は、同じ外側loopのcontinueとして表現します。その他の後方移転やloop途中への入場は未対応として保持します。状態は不変なwordのbyte射影で保存し、必要なLoadで展開するため、4,096値node・64経路・10,000work・16反復の上限を保ちます。

定数除算では、同じ幅・分子・除数の商を任意の関数へ置き換えた保守的な抽象化も使います。剰余は`n-q*d`、signed除数は絶対値と結果の符号へ分けます。この広いモデルでUNSATなら元の演算でも同値です。抽象化のSAT・unknownは通常のbit-vector式で再検査し、反例は元の演算で再実行します。抽象化には最大0.25秒（指定予算の1/4以下）、通常問い合わせと反例取得にはそれぞれ`--value-seconds`を使い、最大3回の起動と合計の完了時間を記録します。通常式と抽象式、各応答の問い合わせ区分を別々に保存・再検査します。

```sh
python3 tools/evaluate_structure.py --cases tools/corpora/structure-initial-v1.json \
  --clang clang-18 --compiler gcc=cc --compiler clang18=clang-18 \
  --semantic-probe target/debug/examples/evaluation_probe --c-footprint --state-memory-sites \
  --state-values --value-solver target/verification-venv/bin/z3 --out target/structure-values
```

AST・ABI情報から値グラフと問い合わせを再構築し、hash付きのsolver出力とSAT入力を照合します。UNSATは保存したsolverの判定を使います。報告の評価器revisionとmodule hashを揃えて再解析します。solverの完了した起動ごとの時間を保存し、そのRSSは未計測として扱います。Z3の準備と正負対照は[検証ガイド](verification.md)にまとめています。

## リンク済みleaf関数

`evaluation_probe --module`は、リンク済みELFの`fixture`に固定の`state[4]`を渡します。通常入力と、各命令PCから0/1/2/4/8/16/32命令で停止する再開ケースを保存します。module IRとcore/readable/localsの生成CをO0/O2・UBSanで比較し、全80レジスタ・RAM・PC・停止結果・fault・命令開始数・残り予算を照合します。RAMは生成observer内でbyte比較し、保存行にはdigestを残します。native oracleとの比較対象は返り値と4状態ワードです。このleaf profileの観測項目は上記の状態で、命令traceや外部I/Oの列は別profileで評価します。

```sh
target/debug/examples/evaluation_probe --module input.elf inputs.txt target/module-leaf native-oracle
python3 tools/compare_module_reports.py target/module-before target/module-after > target/module-comparison.json
NIRVANA_MODULE_PROBE="$PWD/target/debug/examples/evaluation_probe" \
  python3 -m unittest discover -s tools/tests -p test_module_evaluation_probe.py
```

比較器は同名の構成ディレクトリを要求し、ELF・入力・profile・予算・nativeの観測を照合します。全行と期待RAMの再生、生成Cの保存行の比較を行い、未対応や評価器エラーも要求分母に残します。1関数256命令、4,096ケース、期待RAM計128 MiBを上限とします。追加整数corpusのベクトル化4構成は、閉じたET_RELでは定数の再配置が未対応です。同じobjectをリンクしたELFではSSE2のmodule経路で評価し、閉じた関数の回収率と別に報告します。

`--semantic-probe`は、同じobjectのnative実行とIRの返り値・4状態ワード、IRと生成Cの全RAM・最初のfaultを各行へ結びます。入力は固定境界値とseed付きの16組で、正常・末尾境界・無効pointerを使います。生成CはO0/O2・UBSanで比較し、停止予算切れを未判定として分母に保持します。構造の読取りに失敗した行でも、意味の比較を別に進めます。

同じprobeの`stage_checks`は、Low IR→Middle IRの再構成、直接MIR実行と戻し変換、経路条件回復後のMIRを別々に記録します。0/1/2/4/8/16/32/64/128と指定上限の各予算で、全レジスタ・全RAM・最初のfault・PC・traceを元IRと照合します。総実行予算を超えた段階は未判定として残します。反例や観測器のエラーがあっても、native/Cの比較は独立に進めます。

段階形式v3は`middle_memory`と`middle_saved`を加えます。前者はメモリ定数を回復したMIRの直接実行とLow IRへの戻し変換、後者は保存値を回復したMIRの直接実行とsnapshot展開後のLow IRを、元の機械レジスタ空間で照合します。snapshot用の追加レジスタは0/`UINT64_MAX`で初期化し、その内部レジスタだけを除いて比較します。各段階の入力・MIR・出力dump、回復件数、全状態のJSON Linesを保存し、再検査時にhash・入力・比較順・件数・状態の一致を確認します。適用なし・未判定・反例を区別します。

段階形式v2以降の`selected_semantic`は、選ばれたC出力が保持する[実際の意味IRの入力と下ろし変換](../src/model/semantic_ir.rs)を比較します。入力は幅・変数の整理後の表示IRで、その全レジスタを保存し、追加した意味演算の捕捉レジスタだけを除いて照合します。入力側の仮想レジスタと捕捉レジスタを0/`UINT64_MAX`の2パターンで初期化し、同じ予算ごとのRAM・fault・PC・traceも比較します。機械レジスタと表示IRの値IDは別の範囲です。前段の還元を含む返り値・RAM・faultは、同じ行のnative/IR/C比較で扱います。

意味IRの入力・出力dumpとhash、捕捉数・置換数、観測件数を保持します。`architecture_execution`は各段階の状態を要求した全構成から集計し、未適用・未実行も残します。比較器は保存データを再検査し、通過していた段階の脱落を回帰、prefix予算の変更を比較条件の変更として扱います。従来の段階形式v1/v2も読み取れます。

下位bitの共有値を捕捉した場合は、正の`projections`件数も記録します。入力・商・剰余・射影の捕捉数の合計を追加レジスタ数へ結び、射影だけの計画も同じ全状態の契約で比較します。既存の算術計画は従来の件数形式を保ちます。

`state_pairs`は、各ケース・予算・初期値で比較した全状態をJSON Linesへ保存します。再検査器はレジスタ・全RAM・返り値/fault・PC・traceを比較し、件数・順序・幅・初期状態を確認します。nativeの入力ベクトルが全件ある場合は、初期RAMも共通の512-byte profileへ結び、`input_binding: native-vectors`と記録します。それ以外は`stage-profile`です。記録量は1行4 MiB・1構成128 MiBを上限とし、上限到達は未判定となります。以前の件数だけの報告は`metadata_only`として区別し、保存済み状態の検査が脱落した比較を回帰に含めます。これらは記録した入力・予算での具体比較です。

`encoding: register-rle-u64-v1`を持つ記録は、各snapshotの`registers`をdense配列か`{"rle":[[個数,値],...]}`で保存し、短い表現を選びます。元IRのレジスタ数を使って展開前に個数と論理バイト数を検査し、上記の容量上限を物理・復元後の両方へ適用します。`sha256`は保存ファイル、`decoded_sha256`は従来のdense JSON Linesへ戻した正確なバイト列、`decoded_bytes`はその長さです。RAM・fault・PC・traceなどのバイト列はそのまま保持します。encodingの宣言がない旧記録はdense形式として再検査し、未知のencodingや宣言のないRLEを拒否します。
[固定比較](../tools/corpora/state-records-v1.m0.json)では、Semantic IRの4,080記録が46.3→21.9 MB、MIRの7,140記録が38.3→37.8 MBとなりました。全件の復元hash・生成C・IR dump・検査結果を維持しています。レジスタ数の小さいMIRでは、RAMが記録量の多くを占めます。

SSEの段階形式v10は、`machine_state`で80スロットの配置と16-byteアクセスを宣言します。32個のscalarスロット、XMMの32〜63、scratchの64〜79を元の状態へ結び、その後の仮想レジスタを各変換の初期化規則で比較します。scalar32は従来のv9を使います。[固定比較](../tools/corpora/ir-sse-state-v1.m5.json)には、同じC本文を保った再検査の対応範囲と、継続するO0の幅解析の未判定を記録しています。

段階形式v4の`analysis_checks`は、元のLow IRに対するMemorySSAの世代グラフ検査と候補被覆検査を、具体入力の実行比較と別に記録します。入力IR・MemorySSAのJSON・検査器名・件数・未判定理由を保持し、`architecture_analysis`は生成できなかった行も含む全構成を集計します。保存データの再検査ではhash・形・件数とprobeの生JSONとの一致を確認し、通過した解析検査の脱落を回帰に含めます。世代・byte・SSAの意味の検査はRustの検査器が担当します。旧版v1〜v3のprobeも同じ評価器で比較できます。

v5は`memory_addresses`と`unsigned_bounds`を加え、元Low IR・MemorySSA・型制約の報告をhashで結びます。前者は64-bitアフィン等式と全アクセス位置、後者はunsigned整数の上限と全SSA入力を検査します。`phi_checked`はアドレスのφ入力まで検査できたかを表し、その範囲の縮退も回帰へ含めます。型制約のレイアウトと元C型は引き続き候補として扱います。評価器は旧版の分母を保持し、v4/v5を同じ入力で比較できます。
[v5の固定比較](../tools/corpora/ir-affine-v1.m1.json)では、同じ開発用4構成のC本文と構造・実行結果を保ち、追加した2検査が各4件の通過となりました。保存先を移動した報告も、元の出力パスを正規化して比較でき、compiler flagと入力パスの変更は引き続き検出します。

v6は`storage_widths`を加え、Cの保存幅と表示変換が使う`ValueWidths`の検査を元Low IRへ結びます。`storage-widths.json`には到達blockの入口条件、全レジスタの保存幅、検査結果を保存し、失敗時も理由を保持します。再検査器は入口条件・到達範囲・件数と生JSONの対応を確認し、意味の帰納条件はRustの`value_width::validate`が照合します。[固定比較](../tools/corpora/ir-storage-v1.m1.json)では同じ4構成のC本文と構造を保ち、旧v5の未記録4件から通過4件となりました。

v7の`selected_storage`は、採用されたCの保存幅を、その候補が実際に解析した表示IRへ結びます。`selected-storage-input.ir.txt`・`selected-storage.json`・`selected-readable.c`を保持し、同じ入力への幅検査、unsigned局所変数と所属レジスタの幅、CLI出力との本文一致を確認します。解析位置は表示変換前とDCE後を区別します。[固定比較](../tools/corpora/ir-selected-storage-v1.m1.json)では開発用6構成で検査を通し、同じデコンパイラのv6/v7比較でC本文と構造を保ちました。signed表現・Cの整数昇格・途中PCからの再開は、それぞれの契約で評価します。

v8の`selected_signed_storage`は、signed局所変数を選んだ最終display IR・SSA・符号拡張の証跡・生成Cを対応付けます。各localの全メンバが選択したsigned幅へ収まることを再検査し、`prepared-display`という解析位置を記録します。再検査helperのhashも評価器の版へ含めます。[固定比較](../tools/corpora/ir-signed-storage-v1.m1.json)では、既存のsigned例4構成で各3個のsigned localを検査し、初回24構成とともにC本文と意味比較を維持しました。旧v4〜v7の結果も同じ評価器で読み、検査の追加・脱落・未判定を分けて集計します。

v9の`selected_load_consumer`は、Cが選んだLoadと消費式の変換前後を、各prefix・0/`UINT64_MAX`の初期値で比較します。元のLoad位置と単一使用をRustで検査し、変換前後のIR・引数・各foldの位置・私有レジスタ集合・生の全状態対を保持します。比較では、その私有集合だけを射影し、返り値・全RAM・最初のfault・PC・trace・ほかのレジスタを照合します。予算0では私有値も含む初期状態を確認します。新しい観測は独立した400万workを使い、既存の段階比較の800万workを保ちます。再検査器は除外集合とfoldの一致、入力・hash・件数を確認し、旧v1〜v8も読み取ります。 `checked-memory-value-consumer-v3`は各foldに`producer_kind`を加え、元の式全体の形と安定入力を記録します。直接Loadだけの結果は従来のv1/v2へ分類し、同じ私有値の射影を使います。
[固定比較](../tools/corpora/ir-load-consumer-observations-v1.m0.json)は32+2構成を同じ評価器で測り直し、通常出力・明示的なループ復元の両方でC本文と既存の検査を保ちました。各方針の10構成で15,960状態対を再生し、6,904対の私有値の差をそのまま記録しています。未適用の24構成も分母に保持します。
[安定入力v2の比較](../tools/corpora/ir-stable-load-consumer-v2.m3.json)は、同じ32+2構成と評価器で測定しました。32構成の局所変数は137→132個、式nodeは5,403→5,288となり、構造距離を保ちました。内訳は開発集合81→79個・hold-out 56→53個で、hold-outは集合単位の集計に使っています。通常出力と明示的なループ復元の両方で意味・構造・既存検査の回帰は0件です。変換の適用は32構成の8→24構成となり、未適用も同じ分母へ残しています。

[v4統合のcheckpoint](../tools/corpora/structure-analysis-v1.m0.json)は、[開発用2ソース](../tools/corpora/structure-analysis-v1.json)のGCC/Clang O2、計4構成を固定しています。同じobject・デコンパイラ・8入力・4096-step上限でv3/v4を比較し、2種類の解析検査が各4件の未記録から通過へ進みました。生成Cと正規化グラフは同じで、native 32件・O0/O2生成C 192件・IRの全状態比較2,400件を維持しています。保存した実データへの5種類の欠落・改変も拒否しました。checkpointには版・hash・再現条件を残し、生データは[容量管理](../README.md#開発)付きの短期保存へ置きます。

`low_coverage`は元IRで開始した命令と観測したCFG遷移を数え、通っていない遷移のPC対も保持します。遷移の分母は構文上の`(block末尾PC, 移転先PC)`の集合で、実行可能性の証明とは分けて使います。`selected_c`には採用した経路条件の根拠と構造対応検査の有無を記録します。

`continuations`はC保存先の確定後に検査した終了処理の共有を、モデルID・条件nodeの減少数・照合グラフ規模で示します。v2の`shared_fragments`は、非空のStep/Evaluate/Return断片の減少数です。条件の複製を一箇所へまとめる場合も、各経路での評価を保持します。v3は`store_order`に保持するprefix node数・成功読込みの範囲数・Store交換数を加えます。これらは静的な変換根拠で、C文数や動的な実行回数と分けて扱います。v4の`effect_order`はStore同士と独立な局所更新との交換数を分けます。比較器はv1〜v4を読み、[設計](architecture.md#c保存先確定後の継続処理)に記したCの観測境界とMIRの全状態検査を別々に集計します。対応検査と具体入力での一致は、それぞれの対象範囲を持つ検証結果です。

## 検査付きループ復元

検査付きループ復元を比較する場合は、同じコマンドへ`--loop-solver /path/to/z3`を加えます。
CLIとprobeへ同じ設定を渡し、選んだCの本文一致、実際に使った保存幅・Semantic IRの検査を維持します。
基準C、候補C、採否、復元にかかった時間、領域の証明経路とSMT式を`loop_recovery`へ結びます。

候補がある構成では、元IR・復元元の表示IR・復元後IRの返り値、512-byte RAM、最初のfaultを終端で比較します。
私有保存先を0/`UINT64_MAX`で初期化した記録を保存し、再検査器が元のABI入力、生成C用の期待値、件数、各byteの一致を照合します。
命令数の異なるIRの終端比較と、既存の予算ごとの機械状態比較は独立した観測です。
未判定で基準Cを保持した場合も、採否と未適用の件数が分母に残ります。保存記録の再検査は具体実行の確認で、SMT証明の再構築はRustとsolverの境界です。

`nirvana-loop-recovery-evaluation-v2`は、入口条件の提案・帰納検査・lane拡張の段階と所要時間も記録します。採用した入口条件には、コンパクトな元IR、条件式、初回到達と一巡後のSMTを対応付けます。`loop_entry_invariants`は未試行・予算切れ・未判定も含む全構成の集計です。従来のv1記録も同じ終端契約で再検査できます。

v3は復元方式を`load_update_store`と`guarded_regions`で区別し、検査した密な番号空間の元IR・候補IRも保存します。条件付き領域では各反復の対応と完了検査を結び、v1/v2と同じ返り値・全RAM・最初のfaultを再検査します。

`nirvana-loop-recovery-evaluation-v4`は、既存ループの更新を共有する`loop_latches`を追加します。切り出した元と候補のDAGを保存し、`region`に対応する2経路・境界PC・検査したcut数を結びます。この方式の`completion: acyclic`は領域の非循環性を示し、反復を新しく導入する既存方式の完了検査`unsat`と区別します。終端の具体比較は同じ契約で行い、保持したRustの証明記録と別に再検査します。

[2laneの比較](../tools/corpora/paired-lanes-v1.m2.json)では、Clang O2が展開した処理を二重ループへ戻し、元ソースとの構造距離15→4、条件式node数37→18、C全体5,764→5,069 bytesとなりました。カウンタを追加して局所変数は7→8個、非局所脱出のgotoは0→1個です。既存32+2構成は両出力方針でCを維持し、追加2構成も同じ入力のnative・IR・O0/O2生成C比較を通しました。採用理由は処理と条件の重複削減です。全入力のC値モデルはnode予算で未対応となり、IRの検査と具体実行の範囲を分けて記録しています。

[単一関数のSSE対応](../tools/corpora/core-sse-v1.m5.json)では、未対応だったGCC O2の二分探索木から7,284 bytesのCを生成しました。同じobjectを保持し、アルゴリズムcorpusは9/10→10/10、IR比較は767→850件、生成Cの返り値・全RAM digest比較は3,068→3,400件となりました。範囲・整列違反は全80レジスタとRAMを比較し、Cの事前検査では64 bytes全てと最初のfaultを直接比較しています。既存36構成のC本文は両出力方針で同じでした。

[word比較の表示](../tools/corpora/word-comparisons-v1.m4.json)は、切り詰めた差のゼロ判定を両辺の下位ビットの比較へ戻し、保存幅の根拠を使って式を簡潔にします。同じ二分探索木のO0/O2で、条件式node数92/22→32/10、C全体9,598/7,284→9,221/7,209 bytesとなりました。既存の入れ子ループ2構成にも条件式の削減があり、固定32構成と回復済みループのCは同じでした。36構成の両出力方針で、構造距離・局所変数数・goto数と既存の意味比較を維持しています。

[word更新の役割推論](../tools/corpora/word-counter-v1.m3.json)では、同じO2 binaryの走査回数を`counter`としてキー生成の一時値から分離しました。局所変数11→12個、式node数558→556、C全体7,209→7,224 bytesです。用途の区別を採用理由とし、元の名前や型との対応は別の評価対象とします。10構成のアルゴリズム比較を通し、既存36構成のCは両出力方針で維持しました。

[ビット集合の入力拡張](../tools/corpora/bitsets-v1.m5.json)では、GCC O2のBTS/BTR/BTCを扱い、固定6構成の回収率を3/6→6/6へ広げました。全64ビット位置を含む65入力で比較し、既存のO0出力と36構成の両出力方針のCを維持しました。レジスタの幅・別名・即値・フラグはnativeと照合し、ジャンプテーブルの解析も実際のIR書込みに沿って無効化します。

[POPCNTの入力拡張](../tools/corpora/population-count-v1.m5.json)は、GCC/Clang O0/O2の8構成を未対応からC生成へ進めました。同じ65入力でnative 520件、O0/O2生成C各1,560件を比較し、既存46構成の82通りのC本文を維持しました。新規8構成のbuiltin/helperに対するC値モデルは、未対応として分母に保持しています。

[ソフトウェアのビット数回復](../tools/corpora/software-population-v1.m3-m4.json)は、Clangの4構成で式node合計650→437、C本文18,278→17,455 bytesとなりました。入力保存により局所変数は11→13個です。同じ62入力・98出力設定で既存54入力の90通りのC本文を維持し、GCCの外部補助関数呼出し4構成は未対応として保持しました。初期試行で見つかった実行費用の過大計上と固定helper ABIの観測不足も、修正・再比較の根拠とともに保存しています。

[結果の命名](../tools/corpora/count-result-names-v1.m4.json)では、同じ98出力設定の型・式・制御・局所変数数を保ち、O2の6構成で`bit_count`を選びました。O0の6構成は、退避先と別名参照の書換えをまたぐ寿命を未確定として従来の名前を保ちます。命名後のCは合計72 bytes増え、既存46入力の82通りのC本文は同じです。

[LZCNT/TZCNTの入力拡張](../tools/corpora/zero-count-v1.m5.json)は、32/64-bitのGCC/Clang O0/O2の16構成を全件Cへ通しました。68入力でnative 1,088件・O0/O2生成C各3,264件を比較し、既存62入力の94通りのC本文を維持しています。16-bit命令は別の実CPU比較に含み、新規命令の57,024件を確認しました。Cのbuiltin/helperの値モデルとメモリ参照位置は、それぞれ未対応・部分対応として報告しています。

[C保存幅による抽出の整理](../tools/corpora/c-storage-projections-v1.m4.json)では、同じ78入力・114出力設定で1構成の式node数58→55、C本文を33 bytes減らしました。残る109通りのC本文と、全110通りの保存先の検査結果は同じです。整数の昇格は既存の型付きC比較で検査し、意味・構造・解析の回帰は0件でした。

[O0の寿命分離の試行](../tools/corpora/count-lifetimes-v1.m3.json)は専用ブランチへ保存しました。ソフトウェア実装2構成で計算結果と後続の再読込みを分け、局所変数13個を保ちました。一方、POPCNTのO0・4構成で選択候補が変わり、Load消費式の検査が`passed`から`not_applied`となったため、現行ゲートでは採用を見送りました。比較済み32構成のうち28構成はC実行比較を通り、4構成は従来の未対応です。別名参照の回帰テストはmainへ取り込み、退避したビット数から64を超える値が再読込みされる3種類の実コンパイラ出力で、IRと生成Cの返り値・全RAM・faultを2,340件照合しました。
命名側の変更だけを適用した切分けでは、16構成中の生成できる12構成でC本文・比較ゲートがbaselineと一致しました。寿命分離と候補選択の変化は、追加した保存先のヒントへ切り分けています。

## 追加入力

[追加入力の探索](../examples/evaluation_witnesses.rs)は、元の非debug objectと入力集合から未観測のCFG遷移を求めます。`checked-memory-path-inputs-v1`は512-byteのRAM、RDI/RSP、他レジスタを固定し、4状態ワードだけを任意値とします。生成Cのprobeと[同じ初期化](../examples/evaluation/fixture.rs)を使います。SAT入力は元IRで命令prefixと次のPCを再現し、正常returnまで実行できたものを`inputs.txt`へ加えます。途中停止やfaultへ至った候補も根拠を残します。

対象命令の先祖領域がDAGなら、[上限付きの全経路列挙](../src/verification/block_verify/paths/enumerate.rs)で全prefixを求めます。その全てがUNSATの場合だけ、固定入力profileでの到達不能を`infeasible_dag`と記録します。循環を含む領域では観測済みのprefixを使い、未知・列挙上限・問い合わせ上限を残します。構文上のcoverageの分母は維持し、到達不能の判定を別軸で報告します。これは有効ポインタ時の元IRに対する結果で、全ABIやnative命令の一般的な到達不能とは分けて扱います。

`report.json`には各辺・列挙の完全性・問い合わせと入力、出力先には元object・初期入力のコピー、SMTとsolver結果、具体実行を保存します。問い合わせ数、solver起動ごとのミリ秒、実行step数を順に指定できます。固定した追加入力は`--semantic-inputs FILE --semantic-cases N`でnative・IR・生成Cへ渡し、同じ入力集合で変更前後を比較します。hold-outで得た入力は、凍結済み実装の追加検証として扱います。

[17組の固定入力](../tools/corpora/structure-branch-inputs-v1.txt)は、既定の16組に、開発用Clang 18 O2のループ脱出例から得た`0 1 0 0`を加えた集合です。利用時は`--semantic-inputs tools/corpora/structure-branch-inputs-v1.txt --semantic-cases 17`を指定します。

```sh
cargo build --locked --example evaluation_witnesses
NIRVANA_Z3=target/verification-venv/bin/z3 target/debug/examples/evaluation_witnesses \
  target/structure-baseline/CASE/input.o \
  target/structure-baseline/CASE/semantics/native-inputs.txt \
  target/structure-witnesses/CASE 8 1000
```

[メモリ変換corpus](../tools/corpora/structure-memory-v1.json)は、定数Store・部分byte更新・保存値の再利用をGCC/ClangのO0/O1/O2で比較する開発用の追加profileです。`--cases tools/corpora/structure-memory-v1.json --optimization O0 --optimization O1 --optimization O2`で選び、上記17組の固定入力を使います。初回corpusのhold-outと分母を分けて集計します。

## 測定費用と対象範囲

`--measure-rss`はGNU timeでコマンドごとの最大RSS（KiB）とCPU時間を記録します。RSSはそのコマンドと待機した子のうち最大の単一プロセスの値で、同時実行プロセスの合計とは区別します。意味比較を省略した実行は`semantics: not_run`として残ります。演算・条件・効果と元ソースの値の対応を結ぶ指標はM0の継続対象です。
[対照テスト](../tools/tests/test_control_graph.py)は名前変更の距離0、goto削減に伴う条件複製の距離悪化、小グラフの全ての部分対応との比較、打切り結果の対応表を検査します。

## 比較と再解析

構造の比較は、計測段階の脱落を`structure_regressions`、計測を保ったまま距離が悪化した件数を`structure_distance_regressions`に分けます。M2の採用時には、意味・解析・値モデルの回帰と合わせて両方を確認します。

[報告の比較器](../tools/compare_structure_reports.py)は、corpus・binary・compiler・フラグ・観測契約を照合し、保存したdumpからの正規化、対応表の費用、具体実行の全ワードを再検査します。probeの生JSONもhashを保持し、観測profileと段階別の検査結果を再解析して照合します。このhashを持つ報告は`probe_metadata: replayed`、従来の報告は`legacy_unbound`として区別します。探索結果の最適性は記録したソルバの判定を使い、打切り区間が重なる結果は未判定として扱います。同じグラフ同士の比較では、打切り後も距離が等しいことを確認できます。失敗行も分母に保持します。

```sh
python3 tools/compare_structure_reports.py \
  target/structure-baseline/report.json target/structure-candidate/report.json \
  > target/structure-comparison.json
```

探索器を更新した場合は、[保存グラフの再解析](../tools/reanalyze_structure_report.py)で同じ入力を使えます。元の報告を保持したまま同じディレクトリへ別名で保存し、元報告のhash・新しい探索器のhash・新しい距離を記録します。native/Cのコマンド費用は元測定の値として保持します。

```sh
python3 tools/reanalyze_structure_report.py target/structure-baseline/report.json \
  --out target/structure-baseline/report-refined.json
```

