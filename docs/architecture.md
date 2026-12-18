# 設計

Nirvanaは機械語を実行可能IRへ変換し、制御構造と値の流れからCを生成します。
命令の意味と観測項目は[実行モデル](equivalence.md)、入力形式は[CLI](machine-frontend.md)、検査の実行方法は[検証ガイド](verification.md)にまとめています。
以下は現在の実装です。長い関数の分岐と値の復元を統合する方針は[ソース復元の設計案](source-recovery.md)にまとめています。

## 処理の流れ

```text
ELF / raw bytes
  → binary: 配置・再配置・命令デコード・IRへの変換
  → model: 命令位置、順序付き代入、CALL/RET、ゲスト状態
      ├─ 実行・状態観測・解析レポート
      └─ control_flow / dataflow: 制御構造・SSA・値とメモリの対応
           → transform: 還元・式選択・表示用IR
           → 対応検査
           → codegen: 変数計画・構造化C・再入用dispatch
```

単一関数、外部効果付き単一関数、複数関数は、それぞれの状態モデルに対応する生成経路を持ちます。
各経路は実行時のアドレスとゲストRAMを使い、外部効果や途中停止を観測できる状態を保ちます。

## 抽象化の段階と保証

実行IRが機械語の動作を表す正本です。SSAとMemorySSAはその上の解析表現、Semantic IRは検査付きの意味回復計画、Structured ASTは制御構造の表現です。解析結果を対象の入力IRと命令位置へ結び、変換後は影響する解析を再構築します。

| 表現 | 担当する抽象化 | 次へ渡す契約と現在の検査 |
| --- | --- | --- |
| Executable IR | [単一関数](../src/model/ir.rs)・[module](../src/model/module_ir.rs)のbit演算、順序付き効果、PCとゲスト状態 | 幅・flag・Load/Store・CALL/RET・最初のfaultを明示する。native/oracle比較で命令意味を検査し、moduleでは予算と途中再開も照合する |
| Register SSA | [定義・使用・φ](../src/dataflow/ssa.rs)による値の識別 | 各readを元IRの定義へ結び、仮想入口と全先行辺を保持する。[独立検査](../src/dataflow/ssa/verify.rs)を通した値IDを変換の根拠にする |
| Middle IR | [不変な値ID・保存場所・評価領域・CFG](../src/model/middle_ir.rs) | 単一関数の実行IRを持ち上げ、元の式・命令・SSA対応を再構成して照合する。Loadの順序とlazyな枝、Store先の先行検査、guest命令のPC・予算を保持する |
| MemorySSA | [メモリ世代とbyteごとの到達書込み候補](../src/dataflow/memory_ssa.rs) | may-alias・初期メモリ・未知CALLの寄与を保持する。[独立検査](../src/dataflow/memory_ssa/verify.rs)で元IRのread/commit順序・全流入辺・仮想入口・opaque効果と、候補集合の被覆を照合する。[byte tagの独立実行比較](../tests/dataflow/memory_ssa.rs)も併用する |
| Semantic IR | [保存時点と値IDに結び付けた意味付き演算](../src/model/semantic_ir.rs) | block内の商・剰余・ビット数計算を回復する。入力の保存時点、置換箇所、元の効果と制御を照合して実行IRへ下ろす。検査済みの`Lowering`に実入力・計画・出力を結び、入力の全状態と追加レジスタの射影を観測できる。関数全体の型付きIRは到達目標 |
| Structured AST | [Step・If・Loop・脱出](../src/control_flow/structure.rs)による制御の構成 | [ASTをグラフへ戻す検査](../src/control_flow/structure_verify.rs)で元PC、代入、条件、移転先を照合する。条件の集約・移動には追加の意味検査を結ぶ |
| C continuation graph | [保存先確定後のC断片と継続先](../src/codegen/readable/continuations.rs) | 閉じた非循環領域で、順序付きC断片と返り値の対応を検査する。同一の継続先を持つ純粋な条件を除き、重複した終了処理を共有する |
| C | 保存先・宣言・型表記と再コンパイル可能な出力 | 単一関数は返り値・RAM・最初のfault、moduleはレジスタ・PC・予算・外部効果も比較する。現在は個別の対応検査と再コンパイル実行比較を組み合わせる |

元変数の同定、非aliasの証明、Cの型や所有権の確定は、それぞれ追加の回復主張です。値ID・メモリ世代・viewの名前から得られる事実と、[実行契約](equivalence.md)を保つ根拠を分けて記録します。

情報が失われた名前・元変数の分割・構造体境界は、根拠付きの推定として回復する領域です。将来LLMを用いる場合も候補を提案する部品へ置き、値・効果の変換は対応するIRの検査を通します。表示上の推定と、意味を保存する根拠を区別して評価します。

`ReadableC.semantic_lowering`は、採用した意味IRの段階を`Arc`で共有します。複数の配置候補で同じ入力・計画・下ろしたIRを参照し、表示用DCEの前の状態を保持します。評価器は生成C本文との一致を確認してから、この段階の入力と出力を照合します。入力は前段の表示IRのレジスタ空間で、機械レジスタとの対応・元変数の同定はそれぞれの契約へ結びます。

[小さい定数集合の表示](../src/codegen/readable/idioms.rs)は、2〜3個のbitが立つ定数bitmapのbit testを、selectorと各値の一致へ戻します。selectorをレジスタに絞り、shift回数の下位6bitと式の効果を維持します。検査済みの上限が63以下ならmaskを省略し、比較結果には周囲の算術に応じたCの整数昇格を適用します。[固定比較](../tools/corpora/sparse-membership-v1.m4.json)では、表示の変化と選択IR・保存先の一致を分けて評価します。

compiler-awareなCFG回復は、実行IRと解析表現を使って辺・領域の候補を作ります。[反復の式パターン](../src/dataflow/lane_patterns.rs)は、元SSAの値とload位置を保持し、反復間で変化する位置と不変な演算を候補として示します。[出口別の観測](../src/verification/block_verify/region/extraction/live_out.rs)は、継続先で必要な値を元IRへ結び付けます。制御の変換は領域検証を通し、影響するSSA・MemorySSAを更新して構造化へ渡します。[ロードマップのM2](x86-64-roadmap.md#段階と到達基準)で扱い、元ソースへの構造的な近さはM0の評価で測ります。

[反復復元](../src/transform/rolled_loop.rs)は、候補と受理を `Proposal → VerificationProblem → VerifiedRoll` に分けます。Proposalは元Program・SSAの値・自然ループの境界を保持し、1反復分から候補CFGを組みます。VerificationProblemは終了タグ・継続先の必要値・完了と比較のSMT式を公開します。VerifiedRollは反復打切りへの到達不能に加え、全分割のUNSATまたは[区間合成の証明](../src/verification/block_verify/region/composition.rs)を保持します。対象契約は全RAM・終了先・正常時の必要値・最初のfaultです。元の実行IRとPC・trace・命令予算は、それぞれの契約を保持します。

[条件付き領域の復元](../src/transform/guarded_regions.rs)は、4〜8個の連続したguardから共通の反復を提案します。定数・アフィン式・bit位置の共通化には一時的なblock表現を使い、受理の比較には元の命令列を保持します。有限展開の完了と区間合成に加え、領域外の命令、単一入口、継続先で必要な値を関数全体で検査し、元の引数番号へ戻します。`--recover-loops`は従来のlane群が無い場合にこの経路を試し、[固定評価](../tools/corpora/guarded-regions-v1.m2.json)で構造距離・条件の規模・局所変数数を比較します。

[共通末尾の復元](../src/transform/loop_latches.rs)は、同じ増分と終了条件を持つ複数のloop latchを共有する候補を作ります。[DAG置換](../src/transform/region_rewrite.rs)でheaderへ戻るまでの1反復と終了先を切り出し、区間合成に加えて領域外の命令・単一入口・継続先の必要値を検査します。既存のループを境界で切るため、切り出した領域の非循環性を確認します。新しい循環を導入する復元では、有限展開の完了を別に検査します。

区間合成は、元の問い合わせを複数の入口・出口へ分けます。各区間で次の出口と共有値を照合し、両側の事後条件で次の入口の式を検査します。SSAから推測した式と受理根拠を分け、入口が満たす関係を前区間から接続します。局所反例は局所の検査結果として保持し、変換全体の反例には元の循環CFGでの再生を使います。[固定評価](../tools/corpora/compositional-roll-v1.m2.json)に、証明経路・生成C比較・構造指標を結んでいます。

[入口条件の証跡](../src/verification/block_verify/region/invariants.rs)は、元の関数入口と戻り辺から成立を検査し、対象Programとheaderへ結び付けます。解析が出す上限のヒント、帰納検査を通した入口条件、領域の同値性、関数全体への適用を別の型で保持します。[復元経路](../src/transform/loop_recovery.rs)はこの順で検査し、追加候補が成立しない場合も先に検証した結果を保持します。
入口条件のSMTは、Z3の`ctx-solver-simplify`で経路条件を使って式を整理してから判定します。元の制約とモデルの復元を保ち、初回到達と戻り辺の検査で時間上限を共有します。

[経路条件の回復](../src/dataflow/predicates.rs)は、閉じたDAGのSSA値を使い、各block入口のゼロ・非ゼロの事実を求めます。別の検査器が元CFGの全流入辺から主張を確認し、純粋な条件分岐・代入・returnの変更を検査します。Loadは定義ごとに独立な値とし、メモリ効果・命令位置・予算を保ちます。契約は関数入口からの実行とそのprefixです。Middle IRの`recover_predicates()`は変更後のCFGからSSAと値IDを再構築し、readable Cは同じ引数契約で従来の出力と比較して候補を選びます。
Loadは出現ごとに独立な結果値を持ち、正常に評価を終えた結果へ純粋なbit演算の恒等式を適用します。これにより、`KnownLoad`の戻し変換である`(read & 0) | known`からも条件へ定数性を伝えます。メモリを含む代入・条件・returnの式は元の位置に保持し、読込み順序・lazyな枝・最初のfaultを実行比較とSMTで検査します。

Middle IRはM1の段階間契約を実装する最初の共通表現です。保存場所IDと値IDを分け、各read/writeにレジスタSSAの版を対応付けます。値は64-bit bit列として計算し、Loadと抽出には幅を保持します。条件付きの式は子の評価領域を持ち、Storeはアドレスと右辺の領域を分けます。同じ領域の純粋な計算と同じSSA版の読取りを共有し、Loadは個別に保持します。戻し変換は式を再構成し、Loadの脱落・複製・順序変更を検査します。

複数wordを扱うメモリ操作は、`CheckMemory`で範囲と整列条件を先に検査し、成功したアドレスを後続の操作へ渡せます。値の幅と検査するバイト数を分け、faultの幅には`AccessSize`を使います。Middle IRとCの評価計画でも順序付きの検査として保持します。MemorySSAは実際のデータ読込み・書込みを追い、検査のfaultと順序は実行IRの効果として扱います。

直接実行器とLow IRへの戻し変換を、全レジスタ・RAM・最初のfault・PC・命令予算で比較します。`--emit middle-ir`は値と領域・SSA版・CFGを表示し、`--emit middle-c`は検査済みの再構成を既存C backendへ渡します。型・元変数の回復とmoduleの外部効果は、この単一関数の契約から段階的に広げます。

[Middle IRのメモリ情報](../src/model/middle_ir/memory.rs)は、一つの不変な関数に結び付く解析viewです。各Loadを元の式のpath・幅・位置でMemorySSAへ対応付け、到達するStoreをMIRの右辺値IDへ結びます。到達不能・照会の未判定・書込み候補を区別し、全候補のbyte値が一致したLoadには定数値を示します。Storeの世代は右辺評価後のcommitに対応し、右辺のLoadはその前の世代を参照します。

[意味付き結果の由来](../src/model/middle_ir/result_origins.rs)は、同じMIRを借用し、商・剰余・ビット数の値IDと代入位置、右辺の使われ方を示します。直接の結果、式の途中値、lazyな枝を区別し、レジスタ・メモリ・制御への出力を対応付けます。等しい計算を別の代入で行った場合と、後続の再読込みはそれぞれ独立した定義として保持します。

[退避先の用途](../src/dataflow/stored_roles.rs)は、この由来をSSAのcopy・phiとスタック相対位置へ結び、命名用の候補を作ります。演算に由来する候補を起点に、確定済みの用途から次の退避先へ段階的に伝えます。ビット数の候補は0〜64の定数書込みと併用でき、ゼロ時の分岐や初期化を扱えます。段階番号は解析の依存順を示します。領域が明示的に別用途へ上書きされた場合や部分的に重なる場合は候補を取り消します。未知の別名書込みを受ける読込みは広い値域を保ち、用途の候補と数値・所有権の根拠を分けて扱います。
[固定比較](../tools/corpora/stored-purpose-transfers-v1.m3-m4.json)は、定数分岐と複数の退避を持つ実バイナリの命名、別名書込み後の広い値域、型付きC構文木と保存先の一致を確認しています。

世代グラフの検査器は元IRの式を別にたどり、Loadのpath・幅・SSA結果とStoreの確定位置を照合します。各blockのφは実CFGの全先行辺と、入口blockの仮想初期辺へ結びます。メモリ世代IDとblockの保存順は任意で、定義とaccessを一度ずつ対応付けます。記号アドレスの恒等式は既存のアドレス解析を共有します。資源上限は未判定として返し、`graph_evidence`は世代グラフを検査した範囲を示します。

候補の被覆は、Loadごとにメモリ世代・記号アドレス・未確定byteの状態集合を証跡として保持します。検査器は入口状態と各状態の先行辺を照合し、確実に重なるStoreだけが古い寄与を消すこと、残る全候補とStore内のbyte位置が含まれることを確認します。φではアドレスを各流入辺へ同時置換し、ループで広がるアドレスは未知状態へ拡大します。探索の発見順を再現する代わりに、有限な状態集合が必要な先行状態を覆うことを検査します。`validate()`と`query_evidence`はこの範囲を示し、照会・証跡・検査の上限到達は候補集合全体を未判定として残します。

[アドレスの同一視の検査](../src/dataflow/address_identity/verify.rs)は、copy・φでまとめた各classを元のSSAへ結びます。代表値からたどる根拠を起点に、他の値が実際のcopyまたは全流入辺を持つφで導けることと、根拠へ到達できることを検査します。条件ごとに値が異なるφも、後続copyの起点として使えます。代表値の利用可能性はCFGと命令順で別に確認し、ループの過去の値や未定義の値への置換を拒否します。検査は十分条件であり、affine式の計算とbit幅の根拠は既存の解析へ結びます。

[メモリ値の回復](../src/model/middle_ir/recover_memory.rs)は、その根拠から`KnownLoad`を作ります。検査器は元のMIRとの対応と全候補のbyte値を再計算します。既知値の根拠には元のLoadを使い、回復結果の循環した自己参照を防ぎます。実行と戻し変換は元のchecked readを保持します。`middle-ir`は回復後の値を表示し、`middle-c`は同じ引数契約で既存の出力と比較して、局所変数数・関数長の順で小さい出力を選びます。この定数回復は単一関数のscalar値を対象とし、MemorySSA自体の検証境界は表の通りです。

[保存値の同一性](../src/model/middle_ir/saved_values.rs)は、既存の`MemoryValuePlan`で検査したsnapshotとbit範囲を`ReadSaved`へ結びます。同じ保存値を読む値は、コピー・部分抽出・等しいφ入力を通して同じsnapshotを参照します。通常の実行と`lower()`は元のレジスタ範囲を保ち、`lower_saved_values()`は検査済みの保存用レジスタを追加します。後者の比較は`SavedLowering::project_report()`で内部レジスタを除き、元の全レジスタ・RAM・fault・PC・予算を照合します。`middle-ir`はこれらの同一性を表示し、`middle-c`は保存値を展開した候補も既存出力と比較します。

[snapshotの統合](../src/dataflow/memory_values/roots.rs)は、直接検査済みの計画を根拠に使います。提案はsliceを合成し、検査器はbitごとの対応と統合後の保存先の初期化を再検査します。根拠は一段に制限し、統合後も元のLoad/Storeとguest命令境界を保持します。

M0の段階形式v3は、元のLow IRからメモリ定数回復と保存値回復をそれぞれ構築し、直接MIR実行・戻し変換を同じ入力とprefix予算で照合します。保存値用の追加レジスタだけを射影し、元の全状態をJSON Linesへ保持します。この検査は各回復APIの契約を対象とし、readable Cが選んだ表示候補の検査はnative/IR/Cの比較へ結びます。

### C保存先確定後の継続処理

用途を示す名前は、保存先の確定後に`value_role::infer_names`で選びます。ビット数の結果は`bit_count`とし、保存先を共有する全定義と最初の読取りを確認します。割当てやcopyの候補は従来の役割推論を使い、名前の推論と分けています。[固定比較](../tools/corpora/count-result-names-v1.m4.json)では、型・式・制御・変数数を保って6構成を命名しました。
意味付き演算の結果と、その退避先からの再読込みは別の値として扱います。入口引数がスタックと別名関係を持つ場合、再読込みは演算結果の値域を外れます。[寿命分離の試行](../tools/corpora/count-lifetimes-v1.m3.json)は、この境界と次の回復候補を記録しています。
退避先の用途に基づく追加の命名は、C候補の選択後に行います。同じ用途が全定義でそろう保存先へ名前を付け、既存の役割・用途の衝突・入口の未定義値を優先します。字句上の参照を追って局所名だけを変更し、文字列・コメント・メンバー名を保持します。候補の比較には命名前のcostを使い、保存幅とレジスタの共有先は選択済みの結果を引き継ぎます。[固定比較](../tools/corpora/stored-purpose-names-v1.m3-m4.json)は、型付きの正規化C構文木とIR・保存先の一致を確認しています。
最終的なunsigned保存幅に収まる下位wordの抽出は、描画時に省略します。signed・アドレス用の型と読込み位置を区別し、親の算術・シフトに必要な64-bitへの昇格を保持します。[固定比較](../tools/corpora/c-storage-projections-v1.m4.json)は、Cの保存先の検査結果を保ったまま余分なmaskを除いています。

保存先の候補には、既存のspill/reload系譜を優先した割当てと、算術更新の入力・結果を寄せる割当てを用意します。後者も[干渉の独立検査](../src/dataflow/allocation_verify.rs)を通し、幅と旧値の生存範囲を保持します。閉じた非循環領域で、それぞれの保存先から終了処理の共有を試し、同じ引数契約の出力を比較します。`LocalPlanStats.update_hint_pairs`は選択した候補が考慮した更新の組数で、元変数の同定とは別の情報です。

`c-fragment-continuation-v2`は、Cの保存先・幅・メモリviewが確定した後の小さい制御表現です。[提案器](../src/codegen/readable/continuations/propose.rs)が枝ごとの処理に続く共通末尾を探し、[独立検査器](../src/codegen/readable/continuations/verify.rs)が変換前後のASTから`Step / Branch / Return / End`の継続グラフを組み立てます。C断片と順序を照合し、両枝が同じ継続へ届く純粋で全域な条件を除いた根が一致する候補を採用します。v1の条件削除に加え、枝ごとの異なる前処理と条件を保持したまま末尾を共有します。元からreturnが一箇所へ合流する形も対象です。メモリ条件は評価を保持し、循環や非局所脱出は既存の描画経路を使います。検査には命令数・深さ・作業量・断片長の上限があります。

`c-fragment-continuation-v3`は、単一関数Cのflat RWメモリで、先行読込みにより成功が保証される書込みの並べ替えを加えます。[範囲の収集と提案](../src/codegen/readable/continuations/order.rs)は、分岐前に必ず実行する直接Loadと、同じ不変な入力view・offset・実アクセス幅を対応付けます。同じ入力ベースに属する非重複範囲への隣接Storeで、右辺とアドレスが純粋なものを対象にします。検査器は元の読込みprefixが残ることを確認し、継続グラフへ別の方法で書込みを挿入して、byte集合の非重複を照合します。viewのfieldサイズは観測範囲であり、成功の根拠には実際のLoad幅を使います。従来の順序を保つ候補とも比較し、同じ引数契約で局所変数数・関数長の順に小さい出力を選びます。

`c-fragment-continuation-v4`は、[C断片の効果](../src/codegen/readable/continuations/effects.rs)として実際のC変数名のread/writeを加えます。定数・現在の局所値・加算とbit演算からなる全域な更新を、書込みの値が読む変数と独立な場合にStoreの前へ動かします。保存先の共有後に判定するため、異なる仮想レジスタが同じC変数へ割り当てられる場合も依存を保持します。入力viewは入口で捕捉した不変なアドレスに限定し、Load・文脈依存の剰余復元・アドレスの更新は境界として扱います。提案の隣接交換と検査器のグラフ挿入を別に行い、v2/v3の候補も同じ費用で比較します。

PCごとのメモリviewを使う既存printerが生成した断片を固定して比較するため、実装の信頼境界にはprinter・型/保存先の割当て・宣言計画を含みます。検査時は局所変数を関数scopeへ置き、採用後に宣言位置を計画し直します。元PCは由来として残し、観測は返り値・全RAM・最初のfaultと停止性です。MIRのPC・trace・命令予算の検査は元のIRで継続します。生成CはM0の同じ入力でO0/O2・UBSan実行を比較します。

### 次の上層IRの設計境界

次の設計候補は、block引数を持つSSA値・順序付きメモリ効果・継続先を中心にした表現です。CFGの領域変換を済ませてから、φコピーとCの保存先を割り当てます。元PCは由来として保持し、メモリ参照には不変なアドレス値と幅を結びます。これにより、制御を変更した後の描画で元PCの解析結果を再利用する依存を解消します。

単一関数の縮約は[観測契約](../src/model/observe.rs)の`return-memory-v1`で返り値・全RAM・最初のfaultを比較し、停止性を保つ根拠へ結びます。予算切れは未判定です。moduleの実行では全レジスタ・PC・予算・外部効果・再開も観測します。[Luaの分岐表と書込み先](x86-64-roadmap.md#最初の比較)では、入口から領域出口までの観測を既存の単一関数IRに写しました。C断片の重複cleanupは、領域の入出力を単一関数にも適用する際の回帰例として残します。

## ソースの配置

| ディレクトリ | 責務と入口 |
| --- | --- |
| [binary](../src/binary/mod.rs) | ELF・再配置・範囲発見、x86デコーダ/lifter、ジャンプテーブル候補 |
| [model](../src/model/mod.rs) | IRの構造と実行器、checked memory、外部効果、状態観測 |
| [control_flow](../src/control_flow/mod.rs) | CFG、支配関係、自然ループ、構造ASTと対応検査 |
| [dataflow](../src/dataflow/mod.rs) | SSA、生存範囲、アドレスの恒等関係、MemorySSA、型候補、変数割当て |
| [transform](../src/transform/mod.rs) | IR還元、算術の復元、不要代入除去、評価順・ループの表示変換 |
| [codegen](../src/codegen/mod.rs) | Cの式・宣言・描画、複数関数のoutline・局所変数・dispatch |
| [verification](../src/verification/mod.rs) | 純粋式・ブロック・閉じたDAG領域のSMTエンコードと反例の再実行 |

公開APIはこの配置で参照できます。従来の`nirvana::ir`や`nirvana::memory_ssa`などのパスも、[lib.rs](../src/lib.rs)の再公開で維持しています。
解析固有の検査器は、候補を作る解析と同じディレクトリに置きます。`verification`はSMTによる検査を担当します。

## 機械語から実行IRへ

moduleの`Function`は、シンボルまたはFDEで範囲を検査した物理コード領域です。論理的なソース関数の所属とは区別します。別領域へのJccは`ConditionalTransfer`、JMPは戻り先を積まない`Transfer`で表し、必要な領域を先に実体化します。領域の途中へ戻る辺は、デコード済みの命令境界と照合します。

領域内のSSA・構造ASTは条件分岐のfalse側の継続を扱い、taken側は全レジスタとRAMを保持してmoduleのPCディスパッチへ渡します。この境界にCALLのclobberを加えず、移転先では元PCから局所変数を復元します。離れた領域を一つのソース関数へ所属付け、単一の構造へまとめる処理は次の回復段階です。

[elf](../src/binary/elf.rs)は元のセクション座標と再配置を保持し、[object_refs](../src/binary/object_refs.rs)が実opcodeのフィールドと照合して文字列・呼出し参照を導きます。
[loader](../src/binary/loader.rs)はオブジェクトの割当てセクションを、[linked_elf](../src/binary/linked_elf.rs)は実行ファイルのsegment・GOT・動的再配置をゲスト画像へ配置します。
strip入力の数値入口は、[eh_frame](../src/binary/eh_frame.rs)のFDE範囲を実行可能なファイル範囲と照合して読み込みます。
疎な画像は[共通の範囲表](../src/model/memory.rs)で元アドレス・権限とpacked backingを対応付けます。

[x86](../src/binary/x86/mod.rs)は直接辺から命令を発見し、部分レジスタ・フラグ・評価順を実行IRへ展開します。
符号付き上位積と算術右シフトは`SMulHigh`・`AShr`として保持し、レジスタのbit列に対する演算として解釈します。これにより、後段はu64の補正式を再認識せず演算の関係を追えます。
符号拡張は`UnaryOp::SignExtend(Width)`で入力幅を保持します。SSA・値グラフ・メモリの参照位置もこの単項演算を通じて追跡し、Cへはunsignedだけで計算するhelperとして下ろします。
`UnaryOp::Extract { start, width }`はbitの抽出位置と幅を保持します。AL・AX・EAXと上位8-bitレジスタの読み取り、演算結果の切詰めに使い、幅推論・既知bit解析・SMT・C出力で同じゼロ拡張の意味を追います。抽出・mask・符号拡張を合成する局所還元は、operandを一度評価する順序とfaultを保ちます。除算・剰余・rotateの認識器も幅付き抽出を扱います。Load幅・定数mask・既存の射影から結果が既に範囲内と分かる場合は、その値を直接使います。
`UnaryOp::PopulationCount`は64-bitのbit列に立つbitの数を表し、Cへは`nirvana_popcount64`として下ろします。POPCNTの16/32-bit入力は先に射影し、幅・既知bit解析は結果の0〜64を追います。数値上限には入力上限のbit長を使い、C表示ではfaultを持つoperandと、結果64をシフト回数に使う際のmaskを保持します。
`CountLeadingZeros(Width)`と`CountTrailingZeros(Width)`は、下位wordの端から続くゼロを数えます。ゼロ入力の結果にも語幅を使い、既知bit・保存幅・SMT・C helperへその幅を渡します。[LZCNT/TZCNTの比較](../tools/corpora/zero-count-v1.m5.json)では、sourceの読取りを先に終え、部分レジスタと定義済みflagの更新を実CPUへ照合しています。
Semantic IRの[ビット数回復](../src/model/semantic_ir/population.rs)は、不変な値ID上で2・4・8-bitごとの部分和と最後の乗算・シフトを照合します。32-bitでは乗算結果をシフト前に切り詰める条件を確認し、最初のシフト前に利用できる入力を保存します。[固定比較](../tools/corpora/software-population-v1.m3-m4.json)に、式の縮小と入力保存による局所変数の増加を併記しています。
`BinaryOp::Insert { start, width }`は左の値の指定bit範囲を右の下位bitで更新します。8/16-bitの部分レジスタ書込みに使い、上位bitの保持を演算の意味に含めます。値グラフは演算の位置・幅もキーに含め、既知bit解析と幅推論は更新部分と保持部分を追います。
32/64bitの可変シフトは、masked countが0なら以前のCFを保ち、それ以外ではCFを定義します。リフターは入力CFの利用可能性を保持し、全countで安全に読める場合を受理します。[固定比較](../tools/corpora/x86-shift-carry-v1.m1.json)では、GCC/Clang O2/O3の追加4構成でC生成と実行比較が通り、初回24構成のC・IR・構造を維持しました。
証明済みの商・剰余は`UDiv`・`URem`・`SDiv`・`SRem`へ下ろし、後続の幅推論と割当てでも演算の意味を保持します。これらの全域bit-vector演算は[SMT-LIBの定義](https://smt-lib.org/logics-all.shtml#QF_BV)に従い、Cではunsigned演算と明示した境界処理で実装します。
[word_signed_division](../src/transform/word_signed_division.rs)は8/16/32-bitへの射影と符号付き積を区別し、定数除算・剰余を復元します。数値証明を64-bit版と共有し、右シフトには符号拡張と観測幅の条件を確認します。生成する結果は上位bitがゼロのwordで、後続の符号拡張も保持します。
[jump_tables](../src/binary/jump_tables.rs)は先行CFGの経路文脈、copy、stack退避、比較とmaskから表候補を求め、追加デコードと交互に進めます。
候補には読取り位置・範囲の根拠・未探索の残余を保持します。実行時の間接移転は現在のRAMからtargetを評価し、発見済みPCへdispatchします。

[effects](../src/model/effects.rs)は`puts`の外部結果入力を、[module_ir](../src/model/module_ir.rs)は複数関数とimportを扱います。
CALLの戻り先Store、PLT targetのLoad、RET、DIV/IDIV、STOS・MOVSの部分進捗を明示し、faultと命令予算を同じ順序で処理します。
POSIXアダプタはゲスト構造体とホストABIを変換します。TLS guardとstream handleの規則は実行モデルにあります。

[module解析の対応検査](../src/dataflow/module_values/memory_verify.rs)は、元の命令と解析用イベントの代入・読取り・継続先を照合します。CALLのopaque効果、PLT読取り前のstack効果、DIVとREPの未知レジスタ出力を対応付け、入口から到達する効果がMemorySSAへ残ることを確認します。`FunctionValues.memory_projection()`とJSONの`memory_projection`は、その命令・代入・opaque出力・効果の件数を示します。閉じた呼出しのレジスタ効果は`call_footprint`の契約を使い、faultとREPの部分進捗はmodule実行の比較で扱います。

[領域検証](../src/verification/block_verify/region.rs)は、閉じたDAGで分岐を跨ぐIR変換を比較します。共有する入口レジスタと正常終了時の必要値を明示し、返り値・全RAM・最初のfaultを照合します。内部の命令位置・trace・予算停止は実行用の対応検査で扱います。循環をDAGへ展開する際は、展開の完了条件を別に検査し、元Programに結び付いた入口の事実を使います。 [領域の切り出し](../src/verification/block_verify/region/extraction.rs)は、元Program・入口・継続先を保持し、命令と効果の投影を元CFGから検査します。入口のbit上限は同じProgramへ再検証し、実際の関数返り値は継続先タグと別のレジスタへ保存します。 循環候補は検査済みの1反復を接続し、最後の打切り印の到達不能をSMTで確認してから、完了した領域として比較できます。 初期化や入口分岐による関係は`Prefixed`で元のprefixを保持し、反復への到達状態をその実行から求めます。 [番号の投影](../src/verification/block_verify/region/registers.rs)で、疎なレジスタ空間を検査器の上限内へ写します。比較する二つのIRには、共有入力と終了値を含む同じ対応表を使います。 [保存先IR](../src/transform/allocated_storage.rs)は、独立検査した色分けを実際のレジスタbankへ下ろし、下ろした命令を元IRへ照合します。返り値・全RAM・fault・PC・trace・命令予算を保存する契約で、元の全レジスタの最終値は元IR側の観測として扱います。保存幅や生成Cは、このu64保存先対応から先の検査対象です。

元関数の走査は1024命令、比較するDAGは128命令・128レジスタを上限とします。大きい関数から小さい領域を切り出し、未到達部分も含めた式の深さと作業量を検査します。

[適用経路](../src/transform/loop_recovery.rs)は、検査済み保存先・疎な番号の投影・領域証明・関数への適用条件・元の番号空間への復元を保持します。
関数への適用では単一入口、領域外の命令、両側の継続先の必要値を確認し、追加の私有保存先を元の引数番号から分離します。
`readable::loop_recovery::Emission`は基準Cと候補を保持し、M0で採否・費用・実行比較へ結びます。

## CFGの構造化

[cfg](../src/control_flow/cfg.rs)・支配/後支配解析・自然ループ解析から、`If`・`Loop`・脱出を持つ[Node](../src/control_flow/structure.rs)を組み立てます。
[structure_verify](../src/control_flow/structure_verify.rs)はNodeを独立にグラフへ戻し、命令・逐次代入・条件・移転先を元IRと照合します。
複数ループを跨ぐ転送には、対象ループのcontinue/breakラベルを割り当てます。

複数入口の循環には、[短い入口の制限付き複製](../src/control_flow/structure/split.rs)を試します。
候補PCを元PCへ対応付けて全体を照合し、コピー数とStep数の上限を検査します。
構造化の採用条件が揃わない領域は、元の制御をgotoで描画します。

core・effects・moduleは、分岐ごとの合流点・ループ出口と、複数入口で共有するコピー領域を候補に加えます。配置は可約な候補ごとに最大8通り、入口複製は全段で16提案・元Stepの追加8個を上限とし、最後に元PCと元IRの対応を検査します。`split_sites()`はコピー領域単位の費用、`split_redirects()`はその領域へ入る全ての辺の元PCとstageを示します。

単一関数のreadableは、実行用の復元方針から独立して候補を選びます。拡張した復元の適用はM0のソース品質ゲートで判断し、現在は従来の候補族を各表示変換で使います。[配置回復の比較](../tools/corpora/structure-placement-v1.m2.json)に採用範囲と見送った出力を記録しています。

単一関数で全体のAST回復が上限に達した場合は、[部分ループ配置](../src/codegen/goto_layout/loops.rs)が、元のブロックを一度ずつ残して自然ループをCのスコープへまとめます。[検査器](../src/codegen/goto_layout/loops/check.rs)は配置列を木へ読み直し、単一入口・循環性と各fallthrough / continue / break / gotoの行き先を照合します。コピーを加えず、goto辺が減る候補を選びます。観測契約は単一関数Cの返り値・RAM・最初のfaultで、命令予算と途中再開は実行用IRの契約で扱います。

## 値・メモリ・型の解析

[ssa](../src/dataflow/ssa.rs)は逐次read/定義に値IDを付け、φの全先行辺と任意の初期値を持つ仮想入口を表します。
独立した[SSA検査器](../src/dataflow/ssa/verify.rs)が元IRとの対応を確認します。
[value_liveness](../src/dataflow/value_liveness.rs)はφ入力を辺ごとに扱い、ループの固定点まで使用を伝播します。
[ssa_locals](../src/dataflow/ssa_locals.rs)・[ssa_storage](../src/dataflow/ssa_storage.rs)は干渉を守って保存先をまとめます。
[parallel_copy](../src/dataflow/parallel_copy.rs)はφの同時代入を逐次化し、記号による検査で循環と他の保存先の保持を確認します。
[ssa_destroy](../src/dataflow/ssa_destroy.rs)が実行可能IRへの配置を、[emit/ssa](../src/codegen/emit/ssa.rs)がCの宣言と保存先名の描画を担当します。

[KnownBits](../src/dataflow/known_bits.rs)は、SSA値のzero/one maskから定数部分式と恒等演算を回復します。[数値検査器](../src/dataflow/known_bits/check.rs)は別の演算核で事実と実際の提案を検査し、Return・分岐条件・Storeアドレス内の置換にも適用します。加減算には下位prefixの極値からcarry/borrowを求め、推論側と同じ精度・作業量の判定を保ちます。元SSAの対応、式の走査・純粋性の照合、MemorySSAからのbyte再構成は共通の信頼境界です。[固定比較](../tools/corpora/ir-known-bits-v1.m1.json)に、数値検査の範囲と生成C・IRを維持した結果を記録しています。

アドレスの正確な恒等関係は[address_identity](../src/dataflow/address_identity.rs)が担当します。
`offset + Σ(coefficient × SSA値) mod 2^64`を、型やオブジェクト形状の仮説から独立して扱います。
[modular_verify](../src/dataflow/address_identity/modular_verify.rs)は元SSAから記号式を作り、ゼロと各source atomの単位入力で係数・offsetを照合します。相殺したatom、Loadとopaque出力、アクセス位置・幅・順序も検査対象です。MemorySSAの全64-bitアフィン等式をこの検査へ通し、`address_verification`へ件数を残します。φ入力の検査だけが予算に達した場合は、アクセスと世代グラフの証跡を保持して問い合わせを未判定にします。
[type_infer](../src/dataflow/type_infer.rs)はこの参照情報と値の幅・使用制約からフィールドや配列の候補を組み、[record_shapes](../src/dataflow/record_shapes.rs)が構造体候補をまとめます。
[bounds_verify](../src/dataflow/type_infer/bounds_verify.rs)は元の式をu128の数値上限で評価し、任意の初期値・全φ入力・逐次代入に対するunsigned幅の不変条件を検査します。OR・XOR・Insertには可能bitのhullを使い、型報告の`bounds_verification`へ根拠の件数を残します。フィールド配置の候補と、狭い値域を使うアドレス整理は、それぞれ追加の解釈を含みます。
構造体の互換性は、copy・φ・stackに加え、MemorySSAで全8 byteの書込み元を確認できたStore→Loadにも伝播します。辺上のアドレス変換を使い、初期メモリ・部分上書き・may-aliasを含むLoadは元の候補を保ちます。
追加解析の上限では、追加した辺とnull候補を破棄して従来の候補を構成し、理由をレポートへ残します。

[memory_ssa](../src/dataflow/memory_ssa.rs)はStoreごとのメモリ世代とφを作り、Loadへの書込み候補をbyte mask付きで求めます。
確実なStoreで埋まったbyteだけ遡及を止め、may-alias・未知の効果では前の候補も残します。分岐ごとの未解決byteを個別に追跡します。
先行辺ではφ入力を同時置換し、ループで成長するアドレス式や予算到達では未知へ広げます。
別々の入力pointerとstackの間にもmay-aliasを保ちます。対象は関数入口から正常に継続した経路です。
解析グラフの構築と書込み元の照会は個別の予算を持ち、未判定の理由をレポートへ残します。

[module_values](../src/dataflow/module_values.rs)はCALL・DIV・STOS・MOVSを順序付きイベントに写します。
[call_footprint](../src/dataflow/call_footprint.rs)の閉じた正常復帰要約を使える場合は保存レジスタの値IDを継続し、未知の結果には新しいIDを付けます。
要約は[独立検査器](../src/dataflow/call_footprint/verify.rs)が元の命令からたどり、読取り・書換え・直接calleeの集合、通常callの復帰先、末尾callとRETのRSP、戻り先RAMを守るStoreを照合します。再帰は有限回で正常復帰した実行についてcallee間の集合方程式を検査します。`module_values::Analysis::call_summaries()`は検査済み要約を共有参照で返し、`call_verification()`とJSONの`call_verification`は検査対象の件数を示します。

スタックの関係は、元命令から作る保守的な投影に対して`StackAnalysis`が候補を求めます。[スタック検査器](../src/dataflow/stack/verify.rs)は元IRの入口・全後続辺・代入順と照合し、入口RSPに対する係数とoffsetを別の制限付きアフィン計算で検査します。未知へ弱めた不変条件も受理し、戻り辺とアクセスの幅・重複を保持します。`CheckedStack`は検査したsourceと候補を借用し、呼出し検査器の問い合わせとJSONの`stack_verification`をこの検査へ結びます。
レジスタの保存とRAMの保存は個別に判断します。CALLと未知のメモリ効果はMemorySSAの境界になります。
DIV/IDIVを含むcalleeも、正常復帰とreturn slotの保護を確認してレジスタ要約を作ります。商・剰余の結果は未知とし、書き換えられないレジスタの値IDを継続します。

## 表示用IRと局所変数

[reduce](../src/transform/reduce.rs)は補助値を整理し、[web](../src/dataflow/web.rs)はレジスタ定義を使用とのつながりで分割します。
候補ごとの検査を経て、load-mask、SSA定数伝播、算術式選択、純粋な不要代入除去を表示IRへ適用します。
[known_bits](../src/dataflow/known_bits.rs)は既知の0/1を別maskで持ち、φでは両経路に共通するbitを残します。定数伝播と[SSA fact基盤](../src/dataflow/ssa_facts.rs)を共有し、解いた固定点を閉じた不変条件として再検査します。表示IRへは、検査済みの定数部分式と、AND/OR・抽出・符号拡張の恒等変換を採用します。[対応検査](../src/dataflow/ssa_facts/identities.rs)は元SSAのreadをたどり、残すoperandを照合します。算術operandの除去には純粋性を要求します。Selectは元SSAから純粋な条件が一定と確認できた場合に選択枝へまとめ、入れ子も元の評価経路に沿って純粋性を判定します。評価されるLoadは位置と順序を保持し、生存範囲・保存先は整理後のIRから求めます。[固定比較](../tools/corpora/lazy-select-v1.m3-m4.json)に受理条件と実行比較を記録しています。
[メモリ入力](../src/dataflow/ssa_facts/memory.rs)はMemorySSAのbyte対応表を使い、StoreのSSA入力からLoad結果へ依存辺を加えます。幅の違う書込みもbyteごとに組み立て、φでは書込み元byteの候補を合流します。曖昧なアドレスのStoreにも、その値のbyteだけが届くという範囲を使います。初期メモリ・opaque効果が届くbyteは未知とし、Load自体を元の位置に保って固定点を検査します。
[memory_values](../src/dataflow/memory_values.rs)は、書込み候補が同じ保存値の連続bit範囲を指すLoadの利用先を、その値のスナップショットへ結びます。SSA値の全bitを一度保存し、幅・位置の違うLoadや分割Storeの射影で共有します。シフト・mask・Extract・Insertの定義を遡り、別レジスタ経由のbyteも元のwordへ結びます。純粋なStore右辺は、そのStoreが成功した直後の値も保持できます。循環成分に属さない到達可能ブロックで確保し、ループ終了後の定義も扱います。

[不変値の解析](../src/dataflow/memory_values/stability.rs)は、一度だけ定義される値を起点に、純粋な計算のSSA入力を伝播します。反復中も入力が同じ値なら、循環内での捕捉にも使います。循環内のφとLoadを境界とし、Storeでは右辺とアドレスの入力を分けて検査します。初期値の捕捉は一度通る入口に置きます。

[対応検査](../src/dataflow/memory_values/verify.rs)は実際の候補と初期化状態を照合します。候補側の窓をたどる処理とは別に、検査側はSSA定義とStoreの全bitの出所を評価し、未知のbitをSSA結果・Storeごとに区別します。同じSSA IDでも反復で変わるbitは未知として保持し、不変な結果のbitだけを共有します。C出力は元の候補、SSA値だけを使う復元、保存式も使う復元、不変値を使う循環内の復元を生成し、局所変数数、関数本体長、全体長の順で選びます。

再帰的な出所検査では、64 bitの出所表をヒープ上で共有し、サンプル固有のbitを付けるときに複製します。式の深さ上限を維持しながら、解析の呼出しスタックを小さく保ちます。

[保存値の同値伝播](../src/dataflow/memory_values/value_facts.rs)は、保存元のwordと検査済みLoadの結果を`(保存値, bit開始位置, 幅)`へ結び、copy・bit抽出・φへ伝播します。抽出の合成では入力のゼロ拡張も保ち、合流では全入力の射影を照合します。固定点の計算中に使う未評価状態は、公開時には未知へ変換します。独立した検査が元SSAの全入力・仮想入口・戻り辺を照合し、捕捉した保存先の利用可能性は候補SSAの初期化検査で確認します。

表示用の保存値復元は、検査済み変換を最大3段階まで合成します。各段階でSSA・MemorySSAを作り直し、合流した値を再保存した後の読込みにも元のwordとの対応を伝えます。各段階のCと従来の候補を同じ評価基準で比較し、局所変数数・関数本体長・全体長の順に選びます。`memory_value_rounds`は段階ごとの証拠を、`memory_values`は最初の段階の証拠を保持します。

既定の出力では、最初の局所値還元より前にも保存値復元を一度適用した候補を比較します。入力引数の対応を維持し、代入を大きな式へ畳み込む前に保存値を結ぶ順序も選べます。`pre_reduction_memory_rounds`が還元前の段階数を示し、還元統計と構造の証拠はその後の入力に対応します。検査付き還元APIは、渡された入力そのものに対するブロック検査の証拠を返します。
[arithmetic_graph](../src/transform/arithmetic_graph.rs)と[expression_ir](../src/model/expression_ir.rs)は、分子・上位乗算・商・剰余を値IDと定義位置で結び、算術の証拠を照合します。
[signed_division_expr](../src/transform/signed_division_expr.rs)は純粋な64-bit式の符号付き商・剰余を、正数・負数それぞれの誤差境界から復元します。C helperはunsignedの絶対値とbit列を使い、最小負数の入力も扱います。
[semantic_ir](../src/model/semantic_ir.rs)はblock内の不変な値IDを使い、別々に保存された上位積・符号補正・商・剰余を結びます。分子を一度保存し、代入・メモリアドレス・分岐・返り値の部分式を、利用可能な意味付きの値へ置き換えます。独立した対応検査が、保存時点、元レジスタへの書込み、Load/Storeの順序、制御辺を照合します。

共有する下位bitの射影も、元の読込み後に純粋な値として保存します。シフト回数の暗黙の下位6bitを解析用に明示し、認識済みのrotateを保って利用先を結びます。C表示では最終IRの検査済みbit情報を使い、常に63以下の回数変数から余分なmaskを省きます。[固定比較](../tools/corpora/shared-projections-v1.m3-m4.json)に、実際のCと保存幅、全状態の観測を記録しています。
[word用の認識器](../src/transform/word_signed_division/matcher.rs)は式と値グラフで共通です。[source adapter](../src/transform/word_signed_division/source.rs)が参照と値IDを型で分け、Loadの結果は不変な値として扱います。上位bitを失った分子も、必要なwordの一致と保存時点での利用可能性を確認して確保します。
意味演算は、入力の語幅と結果の拡張を区別します。`SignedDivide(width)`と`SignedRemainder(width)`は下位word、`SignedDivideExtended(width)`と`SignedRemainderExtended(width)`はその符号拡張を表します。後者も元レジスタのword値を保持したまま実行IRへ下ろします。絶対値が2以上の認証済み除数では商・剰余がsigned word内に収まるため、Cでは範囲内の変換helperと通常の`/`・`%`を使えます。整数昇格と結果のunsigned変換を明示し、元の全状態比較とCの未定義動作検査を別々に通します。
Loadのスナップショット、保存位置、全命令の代入順も採用条件です。

[LocalPlan](../src/codegen/readable/locals.rs)は表示IRの幅・生存範囲・copy関係・値の系譜から名前と保存場所を決めます。

[ValueWidths](../src/dataflow/value_width.rs)は、入口から実行されるread/writeの値がunsignedの保存幅に収まる候補を求めます。[独立した検査器](../src/dataflow/value_width/verify.rs)がu128の数値上限で逐次代入と全後続辺を照合し、入口の任意u64値・戻り辺・Select両腕・メモリアドレスも検査します。検査を通した幅だけをCの保存先と表示変換へ渡し、未判定ではU64を使います。`storage-widths.json`に幅・block入口の不変条件・検査件数を保存します。この契約は入口からの値の使用を対象とし、未使用の初期レジスタや任意PCからの再開は別の実行契約で扱います。

[SignedWidths](../src/dataflow/signed_width.rs)は、全64-bit値が指定幅の符号拡張と一致するという保存範囲をSSA固定点で求めます。[独立検査器](../src/dataflow/signed_width/verify.rs)は、元IRと対応を確認したSSAから、任意の初期値・全phi入力・逐次式・read/writeを再検査します。演算には推論器と独立なi128区間と定数計算を使います。検査済みのSSA・事実・幅を保持し、未判定では理由とU64の保存幅を返します。

Cの保存先は、共有する全値が範囲内に収まり、アドレス用の保存先から分離できる場合に`int8_t/16_t/32_t`を選びます。`LocalValue.signed_width`がこの表現を示し、通常のIR演算で読むたびにu64へ戻します。opt-inの証跡は、この判断に使った最終displayの`Arc<Program>`と同じsigned事実を保持します。unsigned証跡にもそれぞれの解析位置があり、M0は実入力を個別に結びます。[固定比較](../tools/corpora/ir-signed-storage-v1.m1.json)に、既存推論とC本文を保った検査結果を記録しています。Cの整数昇格・代入変換・Load順序と、元ソース型の対応は、それぞれの契約とM3で評価します。
[allocation_verify](../src/dataflow/allocation_verify.rs)は各readの値を、[DeclarationPlan](../src/codegen/readable/declarations.rs)は宣言・初期化の位置を照合します。
[stack_values](../src/dataflow/stack_values.rs)は部分Storeとaliasを含む到達書込み、[stack_role](../src/dataflow/stack_role.rs)はspill/reloadの系譜を供給します。
メモリviewは同じゲストRAMへの表示名として使い、互いのaliasを許します。

## Cの描画と途中再開

[readable](../src/codegen/readable.rs)は公開出力型を持ち、[pipeline](../src/codegen/readable/pipeline.rs)が変換と計画を組み立て、[printer](../src/codegen/readable/printer.rs)が描画します。
共通の[sequence](../src/transform/sequence.rs)が式の規模・評価順の前提を確認し、複数Loadやlazy Selectは順序付きの処理へ展開します。
語幅内の式の整理は、意味演算・rotate・文脈付き剰余を認識した後に行います。[word_arithmetic](../src/transform/simplify.rs)はこれらとLoadを境界にし、外側のmask・抽出・符号拡張が観測する下位bitを保って、加減乗算・bit演算の内側の射影を整理します。C型による切詰めへ移す前に係数をまとめるため、たとえば32-bitの`(x * 8 - x)`を`x * 7`へ戻せます。早いreductionに同じ規則を適用すると除算・rotateの認識形を失ったため、元の解析入力を保つ描画段階へ配置しています。
ループ更新・共有末尾・有限/affine領域の表示も、元の制御と値の対応を検査して採用します。

[読込み後の計算の集約](../src/transform/load_consumer.rs)は、単一使用の私有値について`T = load(A); D = f(T)`を元のLoad位置で`T = f(load(A)); D = T`へ写します。定数だけのv1に加え、v2は同じblock内でLoadから使用まで再定義されない入力レジスタを扱います。候補側の前向き走査と、検査側の独立した後向き走査で代入順を確認し、各foldの入力集合を保持します。`f`は一個の捕捉値に対する厳密評価の整数演算です。`Lowering`が元IR・変換後IR・引数・対応検査を保持し、制御復元は元IR、Cの割当ては変換後IRを使います。最終表示へのDCEも照合し、返り値・全RAM・最初のfaultを保ちます。中間状態では、内容が変わる私有値だけを比較範囲から射影します。

v3の`lower_memory_values`は、メモリを読む元の式`g`を丸ごと捕捉し、`T = g; D = f(T, X)`を`T = f(g, X); D = T`へ写します。`g`の内部にある複数のLoad、アドレスのLoad、lazyな分岐をそのまま保ち、外側の`f`には厳密評価の整数演算と不変な入力だけを置きます。[候補生成](../src/transform/load_consumer/propose.rs)と[対応検査](../src/transform/load_consumer/verify.rs)を分離し、検査器は外側の演算をたどる前に元の`g`全体との一致を確認します。各foldにproducerの形状を記録し、直接Loadだけの結果は従来のv1/v2へ分類します。

複数関数では[module_outline](../src/codegen/module_outline.rs)が全Stepからの再入を検査し、[module_readable](../src/codegen/module_readable.rs)が名前付き関数を描画します。
間接移転の局所化は[module_tail_dispatch](../src/codegen/module_tail_dispatch.rs)・[module_switch_keys](../src/codegen/module_switch_keys.rs)が計画し、保存したkeyと実targetを照合して局所ラベルを選びます。
残るtargetはdispatcherへ渡します。通常CALLはCの呼出しを使い、深い再帰や想定外の戻り先ではゲストPCから再開します。

[module_local_plan](../src/dataflow/module_local_plan.rs)は局所値と元の代入を照合し、各レジスタ書込みをゲスト状態へ反映します。
途中PCと成功したCALL/DIV/STOS/MOVSの後には、生存値を実レジスタから復元します。
検査や資源上限に達した関数はレジスタ形式を使い、理由を出力へ記録します。

## 分岐表から書込み先を復元する

[入口領域の投影](../src/codegen/module_region.rs)は、選択した物理領域のスカラー命令と分岐表を使い、出口PCとゲストRAMを観測するProgramを作ります。元命令のPCを維持し、領域末尾以降に検査用の分岐を追加します。追加した位置はゲストPCや実行予算の観測に使いません。直接の条件移転で領域を離れる場合は行先を返します。RETやCALLなどの直前で止まる場合は、その命令のPCを返します。

間接移転は元のtarget式を一度だけ新しいレジスタに保存します。既知の領域内行先ごとに等値検査を置き、一致した場合だけ対応する命令へ進みます。残余は保存した実targetを返します。組み立て時に保存式、比較式、各行先、最後の残余を検査します。このため、キーを保存して実行時の行先を別に照合する再開可能な経路と異なり、表のキーは表示用の情報だけに使えます。入口以外から再開する契約には使えません。

このProgramをSSAと構造化の共通入力にし、既存の式還元・C保存先割当てを使います。[switch表示](../src/codegen/readable/dispatch.rs)は、同じレジスタを異なる定数と比較する3件以上の連鎖を扱います。比較間に代入がある場合や、switchを挿入するとbreakの行先が変わる場合は適用しません。最後の不一致でreturnする形は、その後の処理を一致側だけに置きます。既存の単一関数出力にはこの描画規則を適用しません。

### ループで繰り返す部分と出口

[`module-region-c` のループ出口](../src/codegen/readable/loop_exits.rs)では、先頭の検査が選ぶ終了経路や最後の反復分岐に続く終了経路を、ループの外に出します。内側のループを抜けた先で外側を繰り返すときは、移動した経路の `continue` の深さを1段戻します。もともと同じループを抜ける別の `break` がある場合は、終了処理がその経路にも加わるおそれがあるため変換しません。

空の命令を除いた表示用の木を変換の前後でそれぞれ [FlowGraph](../src/control_flow/structure_verify.rs) に戻し、入口から分岐の両側を同時にたどります。ループ先頭、命令の位置と代入列、値を捨てる評価、分岐式、戻り値が一対一に対応し、すべての辺が対応する場合だけ採用します。上限はグラフ4,096節点、木の深さ64、探索65,536回です。対応を確認できない場合は元の木を使います。変数の割当てと宣言はこの判定後に決めます。RETの区別が必要な `module-result-c` には適用しません。

### 状態表の先から始める場合

[`--region-slot`](../src/codegen/module_region/slot.rs) は入口関数に表が一つだけある場合に使います。枠のアドレスを検査付きの乗算・加算で求め、各候補を初期RAMからリトルエンディアンで読み直します。幅、符号拡張、バイアスを適用したPCが一致し、指定したPCが入口関数の中にあるとき、その命令を新しい入口にします。同じPCを指す複数の枠は入口を共有します。実行時の移転やキーの値は仮定しません。

1. 選んだPCから次の分岐まで、直進と直接ジャンプの列を入口に含めます。他の入口、領域の境界、訪問済みの命令で止めます。これにより、再開用のロードの直後に通常経路が合流する例でも、その値を使う最初の分岐まで進めます。
2. その列を通らずに、関数入口と他の枠から既知の辺で届く命令を印付けします。CALLなどの後続にも進みます。選んだ入口からは、その印の手前で終了します。RETなら通常のRET境界です。
3. 残った間接移転は実行時の式を評価してその行先を返します。開始位置と合流位置を選ぶための探索なので、未知の辺が印のない位置に届かないという仮定は不要です。選んだ領域に従来の2,048命令の上限を適用します。

枠から読むときは、メモリアクセスを伴わず、代入先がすべてレジスタであるXMM命令も実行モデルと同じ順序のIRに展開します。XMMの下位・上位64 bitはそれぞれ `32 + 2*i` 番とその次のレジスタです。例えば `movd eax,xmm0` の入力は32番の下位32 bitです。全幅の範囲検査やアラインメントの検査が必要なベクトル命令は、従来通り命令の手前で止めます。

### 領域の終了位置と戻り値

`module-result-c` は `module-region-c` と同じ境界で止まり、Cの `struct nirvana_result` を返します。フィールド `pc` は両モードで同じ意味です。RETに到達した場合だけ `returned` が1になり、`rax` にRET直前の64 bit値が入ります。間接移転の残余がRETの番地と数値上等しくても、RETに到達した扱いにはしません。RETのスタック読込み、途中再開、レジスタ全体の書戻しを含む評価には従来のmodule実行経路を使います。

RETをRAXの読出しとして投影してから値を還元します。コンパクトな構造木では空のステップが消え、同じ式を返す出口を共有できるので、終了位置の区別には使いません。代わりに、投影時と表示時で入口と各命令の位置・幅・制御辺を照合し、元PCが残る[基本ブロックと自然ループの配置](../src/codegen/readable/gotos.rs)を使います。

- [1 byte条件の表示](../src/codegen/readable/byte_guard.rs)では、符号なし8 bit局所変数一つに依存する副作用のない条件を対象とし、256値をIRで評価します。真の集合が円環上で連続する一区間のときだけ比較式にします。メモリ読込み・検査、別の変数、複数の区間があれば区間の推定を止めます。下位バイトと英数字の等値比較は、整数レジスタの下位8 bit、または32 bit以上の符号なし値を下位5 bitの回数だけ右シフトした結果の下位8 bitに限って文字を表示します。
- [符号付き比較](../src/codegen/readable/signed_guard.rs)は、同じ幅の減算、符号ビット、減算時のオーバーフロー、必要なら等値検査を照合します。即値との比較、レジスタ同士の比較、ゼロ判定、条件の反転を扱います。下位語への切詰めは減算の内側で省けます。等値検査や符号を取り出すシフトでは、明示的な切詰めか最終的な符号なし保存幅で上位ビットが0だと確認できる場合に限ります。引数の範囲、フラグの以前の書込み、同じCの名前に割り当てた異なる値の一致を仮定しません。
- [状態遷移の役割名](../src/codegen/readable/late_names/transitions.rs)は、ループ外の定数初期化とループ内の一つの表引きが同じ保存先に書き込み、行添字にもその保存先を使う場合に付けます。列の定義は同じループ内の行幅未満の定数に限り、2種類以上を要求します。`state` と `token` は役割の推定です。表の値や元の変数名は仮定しません。

### 再開可能なCでの部分的なループ復元

[関数全体の構造化](../src/codegen/module_outline.rs)が成立しない場合も、[部分的な配置](../src/codegen/module_readable/partial.rs)で基本ブロック内の命令を順に並べます。複数入口の分割が元の関数規模によって禁止されている場合、複製の上限だけを増やす再試行を省きます。全体の構造化を断念した理由は従来通り `goto fallback` に残します。

- 1,024ブロック以内で[自然ループ](../src/codegen/goto_layout/loops.rs)を小さい順に調べ、互いに重ならない最大64個を選びます。ループ本体の途中に外から直接入る辺があれば、その候補を除外します。通常の入口から到達しないブロックも流入元に含めます。
- 途中から再開できるよう、空のジャンプ命令も残し、元のPCごとに命令を一度だけ配置します。[検査器](../src/codegen/goto_layout/loops/check.rs)がスコープを木に戻し、全ブロックの被覆、ループ内での往復、各辺の行先を確認します。確認できない場合や規模を超えた場合は、元の番地順に置きます。
- 次に実行する位置が一致する辺は順に進み、ループ先頭や直後への移転は `continue` や `break` で表します。それ以外の辺は明示します。分岐の両側が同じ行先でも条件式を一度評価します。ジャンプ先の命令ラベル、命令予算の検査、関数末尾の再開表は残します。

[前方の短い条件分岐](../src/codegen/module_readable/partial/arms.rs)では、一方の行先が直後、もう一方が先の基本ブロックであることを検査します。間の最大12ブロック・64命令を移動せず `if` の本体にできます。ループ境界をまたぐ場合、別のブロックから途中への直接辺がある場合、条件式にメモリを使う場合、分岐元がレジスタだけで実行する領域の場合は対象外です。入れ子は3段までで、内側の終了位置が外側を越えないことも確認します。直接再開は各命令のラベルから行い、飛ばした条件を評価しません。

### 比較式と命令途中からの再開

部分的に構造化した関数では、基本ブロックの末尾で連続する比較と条件分岐を調べます。[x86の照合](../src/binary/x86/lift/comparison.rs)は汎用レジスタと即値の CMP、および同じレジスタ同士の TEST を対象とします。元のリフタで代入列を作り直し、一時レジスタも含めた全代入と分岐条件を照合します。メモリの再読込みが必要な式、途中に別の命令がある組、符号付き64 bit比較などは元のままです。

[生成器](../src/codegen/module_readable/comparison.rs)は比較命令の予算検査後、局所変数の再利用で入力が消える前に比較結果を `nv_pending` に保存します。ループ脱出などで分岐の向きが反転した場合は演算子も反転します。フラグと一時レジスタは演算と幅ごとに共通化した元の代入列で更新し、分岐命令が必要とする局所変数を再開時と同じ対応から補います。

比較と分岐は別々に停止できます。通常経路では比較結果を `if (nv_pending)` で使います。途中で停止すると、この値はホストの関数フレームとともに失われます。比較より後の命令から再開する場合は、再開表で元のフラグ式を評価して値を復元します。フラグが0と1以外の値でも元のビット演算を維持します。ジャンプ表から再開表を通らずに入れる命令がある場合、そこより前の比較結果は使いません。

メモリ上の演算結果を調べるゼロ判定では、分岐から同じ基本ブロックを最大9命令さかのぼり、最後にZFを更新した命令を選びます。間に入れるのはZFを変更しない直進命令だけです。書込みの値がその幅に収まり、同じ定義をゼロと比較した結果がZFに残ることを条件に、更新した値を `updated_word` として受け取ります。途中の命令が同じメモリを書き換えても再読込みはしません。シフト量が0のときに以前のZFを保つ演算はこの対象から外します。

### 再開できる命令を短く表示する

[直進命令の描画](../src/codegen/module_readable/straight.rs)は、関数全体を構造化できなかった場合に使います。選択キーの保存、局所変数の辺コピー、分岐が必要な箇所は元の描画に戻します。短縮できた命令でも、実行予算を消費してから元の代入を順に実行します。

命令ラベル上の `nv_begin_step` はPCを設定して命令予算を確認します。予算切れの場合はホスト側の呼出しの深さを一つ戻し、その関数から直ちに戻ります。各命令のアドレスと、次回の再開に必要なレジスタとメモリは保持します。

- レジスタへの読込みは、元の代入が1回の読込みとその値の転送なら、読込みと正本への書き戻しを一つの式にできます。書込みの前に一時レジスタに残す値は、書込み検査を実行する関数に引数として渡すときに代入します。アドレスがこの代入に依存せず、計算自体が障害を起こさない場合に限ります。
- [算術演算](../src/codegen/module_readable/arithmetic.rs)では、再デコードした命令を実行IRと照合します。副作用のない入力だけを引数にし、演算と幅が同じでも、残る代入列と返す式が一致しない場合は支援関数を共有しません。メモリ上の演算はアドレスの保存、読込み、結果の計算、書込み、フラグの更新の順を保ちます。読込みと書込みのどちらで失敗したかによって残る一時レジスタの値も変わります。
- [次の命令の入口](../src/codegen/module_readable/operands.rs)で必要な局所変数を、直接再開時と同じ対応から補います。変更のないレジスタに同じ変数が対応する場合と、代入で書き戻した場合は再読込みを省きます。

### 入力を補充するループの変数名

[入力補充の解析](../src/codegen/module_readable/refill.rs)では、部分的に復元したループについて、先頭の32 bit比較から残量のゼロ判定を経て先頭へ戻る経路を調べます。更新ブロックは32命令までです。ELFの命令を再デコードして実行IRの代入と制御に一致することを確認し、レジスタを通じて次の値が同じ経路で書き戻されるか追います。

- ポインタから読んだ1 byteと、8 bit左シフトしたバッファの論理和
- 1進めたポインタと、1減らした入力残量
- 8増やしたビット数

バッファとビット数、ポインタと入力残量は、それぞれ同じベースレジスタからの固定変位を要求します。既知の書込み範囲が重なる場合やベースが途中で書き換わる場合は名前を付けません。ビット数の読込みはループ外の直前2ブロックまで遡り、途中で値を上書きしない経路を一つ示します。入力残量は判定の直前に読んだ値です。

名前は推定です。別の入口や途中再開でも同じメモリから来たとは限りません。比較する場所に `buffered_bits` と `input_remaining` を宣言し、根拠にしたフィールドの位置と読込み・書込みのPCを添えます。元の値を使い、メモリの再読込みや別のポインタとの非重複を仮定する最適化は行いません。

更新に使う値は定義元のPCとレジスタを鍵にし、[SSAの局所変数割当て](../src/dataflow/module_values/local_names.rs)で他の値から分けます。対象は `input_cursor`、`input_byte`、`next_cursor`、`remaining_bytes`、`bit_buffer`、`shifted_buffer`、`refilled_buffer`、`new_bit_count` です。初期値、合流点、同じレジスタの別の定義はこれらの名前を引き継ぎません。異なるループでも同じ役割を一つの局所変数に置けるか検査します。生存範囲が重なる場合は別々の変数を使い、こちらも検査を通らなければ元の割当てに戻します。分岐の両辺で検査済みのコピー列が順序まで一致すれば、条件を読み直さずにその列を一度実行します。

### 戻り値と共通の書き戻し

[共通の保存処理の検出](../src/codegen/module_readable/writeback.rs)では、部分的に構造化した関数のうち、複数の辺が合流する最大96命令の基本ブロックを調べます。次の条件を満たした経路だけに名前を付けます。

- 少なくとも2回の書込みが、途中で変化しない同一の汎用レジスタからの固定変位にある。スタックポインタを除き、全書込みの範囲が隙間や重なりなく連続している。ベクトル命令は元の命令を再デコードし、実行IRと全効果が一致した時だけ元の幅で1回と数える。
- 保存処理からアドレス順に進んで、同じブロックか続く2ブロック以内で `RET` に達する。途中で `RAX` に書き込まない。別の辺へ出る場合やメモリ障害が発生した場合の戻り値は推定しない。
- 異なる値を設定する入口が2本以上ある。合流前の基本ブロックを末尾から最大32命令まで調べ、`RAX` の最後の定義が `EAX` への即値代入か自己XORであることを命令と実行IRの両方で確認する。途中に呼出しなどの未解析の効果があれば探索を打ち切る。条件分岐の成立時だけ合流する場合は分岐PCも示す。

`result_i32` は32 bitの符号付き解釈です。生成Cには元のビット列も残します。元関数の戻り型やエラーの種類は断定しません。名前は値を設定する命令に付きます。途中のジャンプから再開する場合は、保存していたレジスタをそのまま使います。範囲を確認するための並べ替えは解析中の一覧に限ります。ラベルと注記以外の実行コード、書込み順、ベクトル命令の範囲検査、各命令の予算検査は変更しません。

### 再開可能なCでの部分的な局所変数復元

間接分岐からしか入れない命令は、直接辺のSSAには現れません。`module-locals-c` の部分的な配置では直接到達する範囲の局所変数を維持し、残りの命令は正本のレジスタを読み書きします。全命令がどちらか一方だけに属することを再開表と照合します。レジスタ側から局所変数側へ戻る単一後続の辺で、そのまま次の命令へ進める場合は、合流先ラベルの直前で再開表と同じ生存値を再構築します。それ以外の合流や局所変数側への検査済み間接移転は、PCを設定して `nv_resume` で再構築します。再開表を持たない公開API `module_local_plan::recover` は引き続き全命令の被覆を要求します。

[局所変数の割当て](../src/dataflow/ssa_locals.rs)では、同時に生きている値の組をブロック入口と各定義の直後だけ記録します。定義のない区間では生存集合は前へ実行するにつれて縮小します。使われない書込みも衝突検査に含めます。独立した検査器は全ての命令点の前後、辺、同時書込みを引き続き検査します。

[モジュールの値解析](../src/dataflow/module_values.rs)で生存集合の要素数が上限を超えたとき、再開可能なCに限って同じ上限でもう一度解析します。各代入の成功時にレジスタへ値を書き戻しているため、呼び出しや関数終了のためだけのレジスタ読み取りを省けます。実際の条件式、行先、呼び出し後の未知の書込み、除算・文字列命令の入出力は保持します。再試行時は同じレジスタに由来するφとその入力だけをまとめ、通常の検査器を通します。公開の `module-values` では省略しません。

[局所変数の実行計画](../src/dataflow/module_local_plan.rs)は、C生成時にフラグと命令内部の一時値を正本のレジスタに置きます。検査の対象は全ての必要な生存値です。局所変数へ移す値を `resume_bindings`、そのまま読める値を `canonical_resume_bindings` として数えます。後者のためのφコピーや呼出し後の再読込みは生成しません。公開の検査用計画は従来の割当てを保持します。

[再開表の代入](../src/codegen/module_readable/resume.rs)が16,384件を超えると、同じ局所変数への同じレジスタからの読込みを最大160変数まで表の直前で共通化します。別のレジスタを使うPCでは分岐先で上書きします。どのPCでも必要な値が元の再開表と一致し、不要な読込みはゲストのRAMやレジスタを書き換えません。
