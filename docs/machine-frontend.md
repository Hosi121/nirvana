# CLIと対応範囲

Nirvanaは、指定した関数の機械語を[ELF reader](../src/binary/elf.rs)で切り出し、
[x86-64 decoder/lifter](../src/binary/x86/mod.rs)でIRへ変換します。
関数はシンボル名または入口アドレスで指定します。後続の処理は[設計](architecture.md)を参照してください。

## 入力

| 入力 | 入口と用途 |
| --- | --- |
| ELF64 little-endian x86-64（`ET_REL` / `ET_EXEC` / `ET_DYN`） | 単一関数は名前と正のサイズを持つ`STT_FUNC`を使用。既定は`fixture` |
| リンク済みELFの`module-*` | 既定の`main`、`--symbol NAME`、または`--entry ADDRESS`から複数関数を読み込む |
| `--raw`のbyte列 | `--base`がコード先頭、`--entry`が領域内の入口。ゲストメモリの配置は実行APIで指定 |

`module-*`の数値入口はリンク時の仮想アドレスです。PIEのbiasはローダが加算します。
通常ELFは固定アドレス、PIEは既定bias `0x10000`を使います。APIの`linked_elf::LinkedOptions`ではbiasとstack容量を指定できます。
strip入力には実行可能なファイル範囲と照合した`.eh_frame`のFDE範囲を使い、サイズ付き関数シンボルを優先します。
FDEは関数の一部の場合もあるため、合成名`sub_ADDRESS`を持つ連続コード領域として扱います。
`linked_elf::load_at`・`module_ir::lift_elf_at`は数値入口に対応し、範囲の根拠とFDE位置を`FunctionOrigin`に保持します。

リンク済み画像ではsegment・BSS・動的再配置・GOTを読み、PLTを実命令とimportから照合します。
`effects-*`は単一関数と`puts`、`module-*`は内部・間接CALL・RETとPOSIX importを扱います。
初期状態はロード直後のモデル画像です。疎なRAM、stream binding、TLS、外部効果の規則は[実行モデル](equivalence.md#複数関数とposix)にあります。

`module-*`は選択した入口から直接CALL/JMP/Jccでたどれるコード領域を先に読み込みます。関数catalogは最大4,096領域、実体化する領域は最大512、命令は合計65,536を上限とします。catalogが512領域、または領域サイズの合計が32KiBを超える入力では、出力範囲を入口から直接移転でたどれる領域に絞り、実体化した件数を標準エラーへ表示します。範囲外の関数は`Module::rejected_functions`に理由を保存し、そのPCへの動的移転は`UnknownTarget`で停止します。小さいcatalogでは追加の関数も保持し、間接CALLと途中PCからの再開へ使います。

`--follow-callbacks`を付けると、大きいcatalogでも直接移転で到達した命令のうち、RIP相対LEAで64 bitレジスタに入るアドレスが既知の関数先頭と一致した場合に、その本体を追加で試します。追加候補は一段だけで、16関数・合計32KiBおよび残り関数枠のいずれかを超えれば、候補全体を保留します。各関数の命令検査と全体予算も適用します。候補からのさらに先の呼出しは未対応のまま残り得ます。間接呼出し先は毎回レジスタやRAMから読み、追加候補のどれかだと仮定しません。外部関数の対応範囲は変わりません。

再配置可能ELFの`references`は、文字列と外部関数のアドレスをCFG上で追跡します。レジスタの書換え先は共通の実行IRから取得し、コピー・LEA・呼出し規約の規則と組み合わせます。[固定比較](../tools/corpora/reference-write-effects-v1.m5.json)では、同じ10個のELFで古い引数に基づく文字列ヒント8件を解消し、読取り専用・無関係な書込みを持つ2例のヒントを維持しました。

デコーダは入口から直接辺と継続先をたどり、命令先頭・範囲・必要byteを検査します。
表の初期値から追加命令を発見し、動的移転は現在のRAMから評価します。
`module-jumps`は候補・読取り位置・範囲のヒントと未知の残余を表示し、探索上限に達した分岐を`context_limited_branches`へ記録します。
下位8 bitの範囲検査は同じ値をゼロ拡張した添字にも使います。比較の範囲外へ進む直接分岐が別領域を指す場合、探索上限内で範囲が分かっていれば、表の途中で同じ行先が現れても走査を続けます。別領域の命令は所属先でデコードします。

## 命令

主な対応形式は次のとおりです。個々の形式は[decode.rs](../src/binary/x86/decode.rs)にあります。

| 命令群 | 対応形式 |
| --- | --- |
| 移動とアドレス | 8/16/32/64-bit MOV、MOVZX/MOVSX/MOVSXD、CBW/CWDE/CDQE、CWD/CDQ/CQO、LEA、XCHG |
| 整数演算 | 算術・bit演算・シフト・ROL/ROR、即値SHLD/SHRD、暗黙オペランドのMUL・IMUL、明示オペランドのIMUL |
| 条件と分岐 | 直接JMP/Jcc、SETcc、CMOVcc |
| スタックと境界 | 64-bit PUSH/POP/LEAVE、RET |
| byte/bit操作 | 32/64-bit BSWAP、16/32/64-bitレジスタのBT/BTS/BTR/BTC |
| bit数の計数 | 16/32/64-bit POPCNT・LZCNT・TZCNT、レジスタ・メモリsource |
| BMI2の整数演算 | 32/64-bit MULX・SHLX・SHRX・SARX・BZHI、レジスタ・メモリsource、64-bitアドレス |
| メモリのbyte順変換 | 16/32/64-bit MOVBE load/store |
| その他 | NOP、ENDBR64 |

部分レジスタとCF/ZF/SF/OF/PFをIRへ展開します。
条件式で使うフラグは、全到達経路で定義されたものを受理します。
LZCNT/TZCNTは対応するCPU featureのprofileを使い、ゼロ入力ではオペランドの語幅を返します。CFは入力のゼロ、ZFは結果のゼロを表します。[固定比較](../tools/corpora/zero-count-v1.m5.json)ではBMI1/LZCNTを有効にしたGCC/Clangの16構成をCへ通しています。
BMI2のMULXは積の両半分、SHLX/SHRX/SARXは語幅でmaskしたcount、BZHIはindexの下位8-bitを扱います。MULXと3種のshiftはflagを保持し、BZHIはCF/ZF/SF/OFを定義します。[固定比較](../tools/corpora/bmi2-v1.m5.json)では、GCC/Clang O0/O2のC生成が11/28→27/28構成となり、実CPUとの16,968件の比較も通りました。
即値SHLD/SHRDは、mask後のcountがオペランド幅以下の形式を扱います。
`module-*`ではNOTRACK付きの近距離間接CALL/JMPも扱います。CETの追跡状態は実行モデルの追加対象です。
`module-*`のTLS guard profileは、`FS:0x28`を64-bit MOV・ALU sourceとして読みます。
初期guardと通常RAMを介した書換えの規則は[実行モデル](equivalence.md)にあります。
`module-*`は8/16/32/64-bitのDIV/IDIVを、sourceのLoadとdivide error（#DE）を持つ命令として実行します。
商・剰余・部分レジスタと停止位置の規則は[実行モデル](equivalence.md)にあります。
`module-*`のUD2は、機械状態とfault PCを保持して`InvalidOpcode`（Cのstatus 11）で停止します。
`module-*`のSTOS・MOVSは8/16/32/64-bit、REP（F3）、CLD／STDを扱い、64-bitのアドレスとcountを使います。途中faultまでの書込みとcount・pointerの進捗を保持します。
単一関数の実行IR・C生成と`module-*`のlegacy SSE2はXMM0〜15を二つの64-bit値で表し、MOVAPS/UPS/DQA/DQU、PXOR/XORPS、PUNPCKL/HのBW・WD・DQ・QDQ、GPR/m32/m64とのMOVD/MOVQ、XMM間のMOVQ、m64からのMOVLPS/MOVHPS、レジスタ間のMOVHLPS/MOVLHPSを扱います。

PUNPCKは指定した半分の8/16/32/64-bit要素を交互に並べ、両出力を保存してからXMMを更新します。MOVD/MOVQのXMM宛先は上位bitを0にし、32-bit GPR宛先もゼロ拡張します。狭いメモリ転送は4/8 byteを非整列で検査し、packed unpackは16-byte幅と整列を検査します。

[PADDQ](https://cdrdv2-public.intel.com/858447/253667-088-sdm-vol-2b.pdf#page=209) はXMMとm128のどちらもソースに取れます。上下の64-bitを独立に加算し、桁あふれを切り捨て、フラグを保ちます。legacy SSE2のメモリ形式では、両方の書込みに先立って16 byte全体の範囲と16 byte整列を検査します。[LibYAMLと同じRIP相対命令](../tests/binary/x86_vector.rs)と、[異常停止時のPCとレジスタ](../tests/module/module_emit.rs)も検査します。

レジスタ形式のPSHUFDと即値PSRLQ/PSRLDQも扱います。シフト数がlane幅・vector幅以上なら結果は0です。単一関数では全幅とalignmentの`CheckMemory`を代入の先頭に置き、一つの機械語命令として実行します。moduleも同じ全幅の事前検査を使います。

個別のprefix・オペランド制限は[vector lifter](../src/binary/x86/vector.rs)にまとめています。命令の意味は[Intel SDM Vol.2B](https://cdrdv2-public.intel.com/858447/253667-088-sdm-vol-2b.pdf)を参照しています。
仕様は[Intel SDM Vol.1 §18.3.1](https://cdrdv2-public.intel.com/843827/253665-sdm-vol-1-dec-24.pdf)と、[命令リファレンス](https://cdrdv2-public.intel.com/782156/325383-sdm-vol-2abcd.pdf)を参照してください。
CMOVのメモリsourceは、条件の真偽にかかわらず読み込みます。
RETではRSPを進め、RAXを対象関数の返り値として実行を終えます。

拡張予定の範囲:

| 分野 | 今後の対象 |
| --- | --- |
| コード画像 | PE、関数境界の推定、汎用的なリンク・import解決 |
| 関数間制御 | 関数境界の推定、呼出し規約・プロトタイプの回復、追加の外部効果 |
| 命令と環境 | 追加のSIMD/FP・VEX/EVEX、BT系のmemory形式・LOCK、FS/GS base、追加のCPU例外 |

## CLI

```sh
cargo run -- FILE.o --symbol fixture --emit readable-c
cargo run -- FILE.bin --raw --base 0x1000 --entry 0x1000 --emit ir
cargo run -- STRIPPED_ELF --entry 0x401200 --emit module-readable-c
```

| オプション | 内容 |
| --- | --- |
| `--help` / `-h` | 引数一覧 |
| `--symbol NAME` | ELFの関数名。既定は`fixture` |
| `--raw` | コードのbyte列を入力 |
| `--base ADDRESS` | raw領域の先頭。既定は0 |
| `--entry ADDRESS` | raw領域の入口、または`module-*`でのリンク時の領域入口 |
| `--emit c` | 全レジスタ形式のC。既定の出力 |
| `--emit ssa-c` | 検査済みの局所値・φの辺上コピーと、全レジスタへの書込みを持つC |
| `--emit readable-c` | 値引数、局所変数、メモリviewを使うC |
| `--emit middle-ir` | 不変な値、既知Load、保存値のsnapshotとbit範囲、Store、SSA版、CFGを出力 |
| `--emit middle-c` | Middle IRの定数・保存値回復を既存のreadable Cと比較し、同じ引数で小さい出力を選択 |
| `--emit types` | SSA値の幅・使用制約と、フィールド・配列の候補をJSONで出力 |
| `--emit record-types` | フィールド配置・ポインタの型互換性から構造体候補をC11の宣言で出力 |
| `--emit references` | ELFの参照先・文字列候補・外部呼出しの引数レジスタをJSONで出力 |
| `--emit effects-c` / `effects-ir` | `puts`モデル付きの実行可能C／明示的なCALLを持つIR |
| `--emit effects-readable-c` | 命令ごとの予算・fault・CALLを保った構造化C |
| `--emit module-c` / `module-ir` | 複数関数の実行用C／CALL・動的RETを持つIR。既定の入口は`main` |
| `--follow-callbacks` | 大きいELFで直接参照される関数アドレスを追加候補にする（`module-*`のみ） |
| `--emit module-jumps` | 初期画像のジャンプテーブル候補、範囲のヒント、残る未知の分岐先をJSONで出力 |
| `--emit module-readable-c` | 名前付きC関数・構造化した制御・検査付きの途中再開を持つ複数関数C |
| `--emit module-locals-c` | 生存範囲を共有する局所変数・φコピー・途中再開用の値復元を加えた複数関数C |
| `--emit module-region-c` | 入口からのスカラー処理と対応するXMM操作を、出口PCとゲストRAMを観測する読解用のC関数として出力 |
| `--emit module-result-c` | 出口PC、RETに到達したか、到達時のRAXを返す読解用C |
| `--region-slot N` | 上記の読解用の二形式で、入口関数にある唯一の分岐表の0始まりの枠から開始 |
| `--emit module-values` | レジスタSSA・生存範囲・MemorySSAの世代とLoadへの書込み候補をJSONで出力 |
| `--run-effects RESULTS` | 指定したint返り値列でモデルを実行し、出力byte列を標準出力へ送る |
| `--emit ir` / `decoded` | IR／デコード済み命令のテキスト |
| `--emit cfg` / `structured-cfg` | 元CFG／対応検査済みASTのグラフをDOT出力 |
| `--run A,B,C,D` | fixture ABIで実行し、返り値と最終状態4要素を出力 |
| `--steps N` | runの元命令数の上限。既定は100000 |
| `--no-coalesce-locals` | readable-c/middle-cで局所値ごとに保存場所を確保 |
| `--verify-reduction PATH` | readable-cのIR還元を指定のZ3で検査 |
| `--recover-loops PATH` | readable-c/middle-cで指定のZ3によるループ復元を試す |

`module-c`はstandalone C11です。`cc -std=c11 -O2 server.c -o server`でコンパイルし、POSIX importをLinux x86-64 libcへ接続できます。
入口はRSP以外をゼロ初期化し、独自の入力には`Module::initial_registers`と`Program::run`を使います。
命令・import予算は`NV_INSTRUCTION_LIMIT`・`NV_IMPORT_LIMIT`で指定します。[HTTP fixture](../tests/fixtures/http-server/README.md)に全体の実行例があります。

`module-readable-c`は名前付き関数と構造AST、`module-locals-c`はさらに生存範囲で共有した`v_N`の局所変数を使います。
途中PCからの再入、成功したCALL/DIV/STOS/MOVS後の値復元、レジスタ形式への関数単位のfallbackは[設計](architecture.md#cの描画と途中再開)にあります。
変数数・復元数を標準エラーへ、fallback理由をCのコメントへ出力します。

`module-region-c`は、例えば `python3 tools/dev.py cargo run -- ./lua --symbol genlink --emit module-region-c` で利用できます。出力関数 `nirvana_readable` の引数は生成Cのコメントにある入口レジスタと、必要な場合は配置済みのゲストRAM・基点・サイズです。表の初期値と実行時の行先を区別します。実際に読み込んだ行先が候補に一致した場合だけ、その先の処理を本文へ取り込みます。

戻り値はゲストの**出口PC**です。RET、CALL、未対応の効果の手前ではその命令のPCを返し、領域を出る分岐や候補外の間接移転では行先を返します。`module-result-c` の `struct nirvana_result` は `pc` に加えて `returned` と、これが真のときだけ有効な `rax` を返します。動的な行先がたまたまRETの位置と一致しただけなら `returned` は偽です。全レジスタ、途中再開、実行予算を必要とする場合は既存のmodule実行経路を使います。通常の `readable-c` と同様に範囲外のメモリアクセスでCの支援関数はabortします。ゲストRAMは連続領域を使います。2,048命令を超える入口関数では、分岐の検査を含めて最大4,096地点まで[直線部分をまとめる処理](architecture.md#長い入口領域を一つの関数として読む)を試し、2,048地点に収まる場合に出力します。

関数が大きいときは `python3 tools/dev.py cargo run -- ./bzip2 --symbol BZ2_decompress --emit module-region-c --region-slot 0` のように、`module-jumps` で表示した初期画像の表の枠を指定できます。表の先頭からのバイト差を要素幅で割った値が枠番号です。候補が一意でない、指定した枠がない、初期RAMと候補が一致しない、行先が入口関数の外にある場合はエラーになります。

入力は**選択した行先PCに入った時点**の値です。分岐表を読む命令とそこまでの処理は実行しません。別の入口に出会うまで最初の分岐までの直線部分をまとめ、その後はその部分を通らずにほかの枠や関数入口から到達できる命令の直前で止めます。合流点は `shared continuation` として表示します。枠から読む場合はレジスタ間のXMM操作を扱い、メモリに触れるXMM命令の直前で止まります。残った間接移転は実行時の行先を返します。分岐表を書き換えたときにどの枠が実行されるかは、この出力からは判定できません。

strip入力の範囲読取りはCIE v1/v3、32-bitレコード長、絶対／PC相対の対応ポインタ表現を扱います。
範囲の重なり、実行可能なファイルbyteとの対応、逆参照と整数overflowを検査し、位置付きのエラーを返します。
CFIは領域発見のメタデータとして読み、命令の復号・フラグ・実行状態には既存の検査を適用します。
extended長、追加のCIE形式、`.eh_frame`内の動的再配置、section tableを持たないstrip入力の範囲発見は今後の対象です。
関数名や型、プロセス起動時の`main`の発見は、それぞれ独立した解析として扱います。

アドレスとrunの入力値は10進数または`0x`付き16進数です。
`--no-coalesce-locals`はreadable-c/middle-c、`--verify-reduction`はreadable-cの設定で、`--run`は実行用の別モードです。
本体は標準出力へ、還元の検査結果と入力エラーは標準エラーへ出力します。

`--recover-loops /path/to/z3`は選択済みの表示IRから反復を復元します。読込み・更新・書戻しのlane群を先に試し、該当群が無い場合は条件付き領域の繰り返しを候補にします。いずれも該当せず全体の構造化に失敗した場合は、重複した増分・終了条件を共通のloop latchへまとめます。
候補の形式に応じて反復完了または1反復の非循環性を確認し、領域同値・関数への適用条件・元の引数番号との対応を検査して、構造化の成功、本文長、局所変数数の順で候補を比較します。
未判定や品質での不採用は理由を標準エラーへ出し、従来のCを保持します。検査は最大5秒の反復完了と最大15秒の同値比較を基本とし、追加候補は共有期限内で試します。
`readable::loop_recovery`のAPIは基準C・候補C・採否と復元の証跡を保持します。生成Cの意味は再コンパイル比較で別に評価します。

`--run`は`0x1000`から64 KiBをゼロ初期化し、`0x2000`に入力状態を置きます。
RDI=`0x2000`、RSP=`0x10000`、その他のレジスタはゼロです。SSE経路のRSPはSysV入口の整列に合わせて`0xfff8`とします。
独自の引数・メモリ配置には[実行API](equivalence.md)へ初期状態を渡します。

## 生成C

メモリを使う`--emit c`の関数:

```c
uint64_t nirvana_fn(uint64_t *r, uint8_t *memory, uint64_t base, uint64_t size);
```

x86フロントエンドの`r`は整数経路で32要素、SSE経路で80要素です。RAX=`r[0]`、RSP=`r[4]`、RDI=`r[7]`、XMM0〜15は`r[32]`〜`r[63]`の二wordずつで、vector一時値は`r[64]`以降です。ライブラリ呼出しでは`Program::register_count()`に合わせて入力を用意します。
メモリ操作を持つ関数には、ゲストbyte配列とそのbase・sizeを渡します。それ以外の関数は`r`を受け取ります。

readable-cの`nirvana_readable`は、必要な入口レジスタを`uint64_t`の値引数として受け取ります。
対応は生成Cのコメントに記載します。メモリ操作を持つ関数には、同じ`memory, base, size`も渡します。
メモリhelperはアクセス範囲を検査し、無効なアクセスで`abort`します。
詳しい[実行モデル](equivalence.md)と[検証方法](verification.md)も参照してください。

## 型制約の確認

```sh
cc -O2 -c tests/fixtures/types/record-index.c -o /tmp/nirvana-record.o
cargo run -- /tmp/nirvana-record.o --emit types
```

`values`はSSA値の上位ビット境界と直接・伝播後の使用、`accesses`は幅・位置・参照形状を示します。
`layout_candidates`はこれらをまとめたフィールド・配列の候補です。重なるアクセスは`overlaps`に残します。
`maximum_bits`は値を格納できる上位ビット境界、`storage_bits_candidate`はその候補幅です。
元の型宣言やオブジェクト全体の大きさは、候補を評価する次の段階で扱います。

`record_shapes.constraints`の`kind: "memory"`は、完全な64-bit Storeからの読戻しに基づく型互換性です。`site`は書込み位置、`to`はLoad結果のSSA値IDを示します。
`record_shapes.memory_flow`は検査した直接64-bit Load数（`considered_loads`）と、全経路の書込み元を確認できた数（`complete_loads`）を表示します。後者にはRHSから型関係を取り出せないStoreも含みます。
解析上限では`status: "unavailable"`と理由を残し、copy・φ・stackから得た候補を出力します。[record-memory.c](../tests/fixtures/types/record-memory.c)が最適化後の読戻しの例です。

## 文字列と呼出し参照

```sh
cc -O2 -c tests/fixtures/references/hello.c -o /tmp/nirvana-hello.o
cargo run -- /tmp/nirvana-hello.o --emit references
```

この例では、再配置から`puts`と文字列のアドレスを解決し、
`calls[].source_hint`に`puts("Hello, world!")`を表示します。
参照先はセクション番号とオフセット、外部シンボルは名前とaddendで保持します。
文字列アドレスのPC相対・絶対32/64bit参照、GOT経由の呼出し、末尾JMPによる呼出しを扱います。

`literals`は読取り専用セクションのNUL終端ファイルbyte列です。
`references`には元の再配置・命令位置・解決先、`calls`にはSysV ABIの引数候補レジスタを記録します。
分岐・ループの全流入が同じ参照先を持つ場合に引数を特定し、CALL後はABIの破壊レジスタを更新します。
`source_hint`はこの静的な対応の表示で、外部呼出しの効果は`call_effects: "opaque"`として保持します。
`effects-ir`・`effects-c`では、この参照先の照合を実行モデルへ接続します。

## putsモデルの実行とC出力

```sh
cc -O2 -c tests/fixtures/references/hello.c -o /tmp/nirvana-hello.o
cargo run -- /tmp/nirvana-hello.o --run-effects 7
cargo run -- /tmp/nirvana-hello.o --emit effects-c > /tmp/nirvana-hello.c
cc -std=c11 -Wall -Wextra -Werror -pedantic -O2 -c /tmp/nirvana-hello.c
```

`--run-effects 7`は`Hello, world!`と改行を出力し、返り値7を標準エラーへ報告します。
`effects-readable-c`は制御構造とともに、RIP相対アドレスなどから得た初期文字列をコメントへ表示します。
CALLは呼出し時のゲストRAMを読み、文字列の書換えを反映します。
複数の呼出しには`--run-effects 3,7`のように結果入力を列挙します。
このCLIは全文出力、指定int値を下位32bitに持つRAX、他の破壊値0を入力とします。
GPレジスタの初期値は0、RSPは配置したstackの入口です。
詳細な結果入力と予算には[実行API](equivalence.md#putsの外部効果)を使います。

生成Cは`nirvana_effect_init(r, memory)`で再配置済みの初期imageとレジスタを用意し、
`nirvana_effect_run(r, memory, base, size, &effects)`で実行します。
`struct nirvana_effects`に結果入力列、独立した出力bufferと容量、各予算を渡します。
終了status・返り値・出力長・消費数・faultは同じ構造体へ返します。
レジスタ、ゲストRAM、出力buffer、結果入力列には、それぞれ独立したホスト領域を用意します。

オブジェクトの配置先は`loader::LoadOptions`で指定できます。alignment・BSS・RELA・GOTと呼出し証拠を照合し、実行時にもGOTの値を検査します。
RAM容量と動的移転の規則は[実行モデル](equivalence.md)を参照してください。
