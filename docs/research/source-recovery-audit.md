# 長い関数から何を読み取れるか

2026-12-16、Nirvana `58cde9a`。開発集合で「入口から処理の分岐とデータ更新を追えるか」を調べた。優先順位は[ロードマップ](../x86-64-roadmap.md)で管理する。

**最大の設計上の問題は、複雑な入力を扱える経路と、値を整理して人に見せる経路が分かれていることだ。** さらに、分岐表で発見した辺を構造化と変数復元が共有していない。Luaでは同じC本文に「この命令に戻れないので構造化を断念した」という診断と、その命令へ直接進む `case` が共存する。

## どこで読めなくなるか

[SQLiteとLuaの全件表](../../tools/corpora/large-programs-v1.observations.tsv)を機械語サイズで再集計した。**ここだけは過去の単一関数測定**（`448fa3a`、GCC 13.3 O2、各生成3秒）。領域サイズは複雑さの近似にすぎず、cold分割も別に数える。

| 機械語 bytes | readable-c 成功 / 全領域 |
| --- | ---: |
| 1–127 | 212 / 1,031 |
| 128–511 | 57 / 1,117 |
| 512–1,023 | 2 / 233 |
| 1,024–4,095 | 0 / 176 |
| 4,096以上 | 0 / 29 |

1 KiB以上の205領域では成功がなかった。この層を、小さい関数での式変形だけで開拓するのは難しい。これを現行版の成功率として引用してはいけない。

次に、[固定11入口](../../tools/corpora/large-module-entries-v2.json)と[追加1入口](../../tools/corpora/cold-regions-v1.json)で `module-locals-c` を再生成した。成功8件と追加1件はすべて[過去の生成C](../../tools/corpora/cold-regions-v1.m5.json)と同一SHA-256。各プロジェクトの `main` はSQLiteの `sqlite3WalCheckpoint`（F0）、Luaの `tostringbuff`（F2）、bzip2の `compressStream`（F2）で生成失敗。今回再実行したのは生成と静的な照合まで。O0/O2のコンパイル結果は[既存測定](../evaluation.md#cold領域をまたぐ条件分岐)を参照。

| 入口 | 本文行 | step検査 | stepへのgoto | r[数値] | 入口本文の退避理由 |
| --- | ---: | ---: | ---: | ---: | --- |
| sqlite3MemRoundup | 103 | 4 | 4 | 32 | なし |
| sqlite3_stricmp | 632 | 26 | 26 | 274 | なし |
| sqlite3_complete | 8,190 | 281 | 611 | 4,767 | 構造化で複製予算562超過 |
| SHA3Final | 551 | 50 | 50 | 447 | 局所変数解析で領域外の辺が未解決 |
| luaV_shiftl | 471 | 16 | 16 | 220 | なし |
| lua_xmove | 899 | 37 | 37 | 433 | なし |
| BZ2_bzBuffToBuffDecompress | 1,023 | 96 | 96 | 787 | 局所変数解析で領域外の辺が未解決 |
| BZ2_decompress | 33,763 | 2,686 | 5,693 | 35,304 | 生存集合の上限と既約な制御フロー |
| 追加のgenlink（hot） | 419 | 33 | 72 | 308 | 局所変数の到達範囲不足と再入検査の失敗 |

呼出し先、画像初期化、共通runtimeを除き、入口関数の波括弧内を数えた。空行・再開表を含む。各列は静的な文字列出現数で、gotoには再開用も含まれる。意味上の分岐数や人の読解時間は測っていない。固定11入口の内訳は生成失敗3、生成後に入口で退避4、両退避なし4。集計単位を関数群全体にすると、読もうとした入口が失敗していても周囲の成功に埋もれる。

同じELFの `sqlite3MemRoundup` は単一関数の `readable-c` なら本文が次の1文になる。

```c
return (arg0 + 7) & UINT64_C(0xfffffff8);
```

この差は要求した契約の差を含む。moduleは各命令で停止・再開できる。103行を1行に書き換えて同値とする根拠にはならない。一方、丸めの規則を知りたい読者に再入処理まで追わせる理由もない。

## Luaの分岐表で失われる情報

Lua 5.4.7 `src/lgc.c` の `genlink` は、オブジェクトの状態によりリストへつなぎ直すか、印を更新する。関数本体は短いが、インライン化された型別のリンク位置選択と別領域への分岐がある。以下のアドレスはELFのリンク時仮想アドレス。今回のゲストPCでは `0x10000` を足す。

1. `0x15ad0` から第2引数+9の1 byteを読み、下位3 bitが5のときだけ型別処理へ進む。6なら元byteと2の排他的論理和を書き戻す。ほかはそのまま戻る。
2. 型別処理は第2引数+8のbyteを読み、第1引数+144から旧リンクを読む。`k = (uint8_t)(tag - 5)` が33を超えるとcoldへ進む。範囲内では `0x35b18 + 4*k` の符号付き32 bit値を表の基点へ足し、`0x15b18` で間接移転する。
3. 初期ELFの表を独立に読むと、次の対応になる。正常側は選んだ位置に旧リンクを書き、第1引数+144を第2引数に更新し、最後に元の印と `0xc7` の論理積を書き戻す。この順序は引数が重なる場合にも必要になる。

| k | リンク時の行先 | 第2引数からの書込み位置 | module-jumps が列挙した k |
| --- | --- | --- | --- |
| 0 | 0x15b35 | +48 | 0 |
| 1, 33 | 0x15b20 | +16 | 1 |
| 2 | 0x15b3b | +32 | 2 |
| 3 | 0x15b41 | +72 | 3 |
| 4, 6〜32 | 0x5b45 | coldでアドレス0へのStore、その後UD2 | なし |
| 5 | 0x15b47 | +120 | なし |

**発見の問題。** [表の走査](../../src/binary/jump_tables.rs)は行先が関数範囲を出ると終了する。k=4で止まり、k=5固有の行先を取りこぼす。k=33は既出の行先だが、キーの対応が落ちる。生成Cにも `0x25b47` のStepがない。ここでの4/34は初期表のキー対応率。実行可能な入力の割合や、実行時に誤った値を返した件数ではない。表の外まで無条件に読み進めると隣のデータを取り込むため、範囲の根拠が要る。

**利用の問題。** k=1の行先は既に発見済み。`module-locals-c` の診断は `missing original instruction at 0x25b20` だが、同じ出力に次の行がある。154400は0x25b20。行間を省略した。

```c
case UINT64_C(1):
    if(nv_target==UINT64_C(154400)) goto nv_step_21;
/* ... */
nv_step_21: ; /* 0x25b20 */
```

[構造化用の投影](../../src/codegen/module_outline.rs)はlinkのないTransferを終了とし、領域をまたぐ条件移転はfallthroughを残す。[局所変数の計画](../../src/dataflow/module_local_plan.rs)もlinkのないTransferで解析を切り、全命令の到達を要求する。[描画](../../src/codegen/module_readable.rs)は構造化を終えてから行先とキーのガードを組み立てる。実行時の照合は守られるが、先に失われた制御構造や値の合流は回復しない。表の探索だけを直してもこの問題が残る。

## 長い関数で試す二つの反例

**SQLite 3.46.1 の sqlite3_complete** は1,331 bytes。`sqlite3.c` の状態機械は、引用符の内部にあるセミコロンを無視し、トークンから次状態を決める。実バイナリでは二種類の表を区別する必要がある。

- `0x4d5ca` の分岐表は基点 `0x1145a4`、キーは文字から34を引いた0〜25。初期画像の26枠は5行先に集約できる。キー0と5が引用符、11がハイフン、13がスラッシュ、25がセミコロン、残りは共通処理。現行の `module-jumps` は表0件、`context_limited_branches=[382410]`（ゲストPC `0x5d5ca`）。[探索器](../../src/binary/jump_tables/context.rs)のどの制限で止まったかは未分離。
- `0x4d600` 付近の状態遷移は基点 `0x116400`、添字は `8 * state + token`、要素は1 byte。こちらは値の読込み。引用符走査は `0x4d630` から始まり、閉じずに終端へ達すると `0x4d749` で0を返す。分岐表を復元しても、外側の走査、内側の走査、状態更新が分断されれば処理の意図を読み取れない。

**bzip2 1.0.8 の BZ2_decompress** は11,642 bytes。`decompress.c` の `GET_BITS` は処理途中にcaseを置き、入力不足で状態保存へ進む。`RETURN` も共有の保存箇所へ飛ぶ。ここでは元プログラムが次回呼出しへ残す状態と、Nirvanaが命令予算で中断するための状態が共存する。両方のswitchを消せば復元を誤る。[生存解析](../../src/dataflow/value_liveness.rs)は作業集合・各点の前後・辺などの所属数を合算して100万に制限する。どの集合が支配的かは未計測。上限を増やしても既約な領域の退避は独立に残る。

## 先行研究と競合から採るもの

| 根拠 | Nirvanaでの判断 |
| --- | --- |
| Ghidraの[P-code](https://ghidra.re/ghidra_docs/languages/html/pcoderef.html)と[引数・型の解析](https://ghidra.re/ghidra_docs/GhidraClass/Beginner/Introduction_to_Ghidra_Student_Guide.html) | データフローや型伝播は競合も備える。比較の主条件は手作業の型・関数宣言を渡さない自動出力に固定する。 |
| Binary Ninjaの[4.1に向けた構造化の再設計](https://binary.ninja/2024/06/19/restructuring-the-decompiler.html)と[HLIL](https://docs.binary.ninja/dev/bnil-hlil.html) | 領域を内側から解き、条件式が膨張する変換を選択的に避ける。構造化後に読める木を独立して観察できるようにする。 |
| [SAILR, USENIX Security 2024](https://www.usenix.org/conference/usenixsecurity24/presentation/basque) | 最適化で生じた共有や複製を戻す。bzip2の共有出口のように元からあるgotoを許し、条件の肥大化・副作用の複製も評価する。 |
| [TRex, USENIX Security 2025](https://www.microsoft.com/en-us/research/publication/trex-practical-type-reconstruction-for-binary-code/) | 失われた宣言に複数の解がある。アクセスを説明できる型を作り、元の型名・境界の一致は別に採点する。Luaの型ごとに異なるリンク位置が試験になる。 |
| [D-Helix, USENIX Security 2024](https://www.usenix.org/conference/usenixsecurity24/presentation/zou)と[DecBench](https://decbench.com/) | 関数単位の振る舞いの差、制御構造、型、再コンパイルを別々に測る。一項目の完全一致を総合的な勝利としない。 |
| [Yangらの40人の読解実験](https://jeremylacomis.com/materials/YangHumanStudy2025.pdf) | 自動生成した変数名・型名の類似度から理解の改善は推定しづらい。読者に更新条件と書込み先を答えてもらい、正答と時間を取る。 |

この調査で競合製品は実行していない。論文の順位や他ツールの過去の不具合から現在の優劣は決められない。

## 再現手順

リポジトリ直下、測定版のdebug CLIを使う。入力の準備方法は[評価ガイド](../evaluation.md#simdを含む大きい関数)に従い、`INPUTS` は3プロジェクトが並ぶディレクトリに置き換える。各module生成は30秒・1 GiB・出力16 MiB、単一関数は3秒。生成器SHA-256は `edbd4a24f5f5bd08bb12a6a71505dd25907f10f848ff1cb0ed42701db5bb9f69`。以下はこの版の観測を再生するためのコードで、現行の出力形式とhashに依存する。

```sh
python3 tools/dev.py run -- python3 - INPUTS '{out}' <<'PY'
import csv, re, sys, json
from pathlib import Path
sys.path.insert(0, "tools")
from audit_large_elf import command, sha256
inputs, out = map(Path, sys.argv[1:])
base = Path("tools/corpora")
cp = json.loads((base / "cold-regions-v1.m5.json").read_text())
expected = {(r["binary"], r["symbol"]): r["outputs"]["module-locals-c"]
            for k in ("after", "additional") for r in cp[k]["cases"]}
rows = list(csv.DictReader((base / "large-programs-v1.observations.tsv").open(), delimiter="\t"))
leaf = {(r["binary"], r["symbol"]): r["c_sha256"] for r in rows}
for lo, hi in [(0,128), (128,512), (512,1024), (1024,4096), (4096,float("inf"))]:
    group = [r for r in rows if lo <= int(r["size"]) < hi]
    print(lo, sum(r["readable_c"] == "passed" for r in group), len(group))
exe = Path("target/debug/nirvana")
build = sha256(exe.read_bytes())
print("generator", build)
for manifest in ("large-module-entries-v2", "cold-regions-v1"):
    for p in json.loads((base / (manifest + ".json")).read_text())["projects"]:
        elf = inputs / p["id"] / p["binary"]
        assert sha256(elf.read_bytes()) == p["sha256"]
        for name in p["entries"]:
            stem = out / (p["id"] + "-" + name)
            row = command([exe, elf, "--symbol", name, "--emit", "module-locals-c"], stem, 30)
            ref = expected[elf.name, name]
            assert row["status"] == ref["status"]
            if row["status"] != "passed":
                print(elf.name, name, row["status"], row["stderr"][:150])
                continue
            code = stem.with_suffix(".stdout").read_bytes()
            assert sha256(code) == ref["stdout_sha256"]
            root = re.findall(r"^static void nv_fn_" + re.escape(name) +
                              r"_[0-9a-f]+\(struct nv_frame \*f\) \{\n(.*?)^\}$",
                              code.decode(), re.M | re.S)
            assert len(root) == 1
            body = root[0]
            print(name, len(body.splitlines()), body.count("if(!nv_step(s))"),
                  body.count("goto nv_step_"), len(re.findall(r"\br\[\d+\]", body)),
                  re.findall(r"/\* (.*?fallback: .*?) \*/", body))
            if name in ("sqlite3MemRoundup", "luaV_shiftl"):
                r = command([exe, elf, "--symbol", name, "--emit", "readable-c"], stem, 3)
                assert r["status"] == "passed"
                c = stem.with_suffix(".stdout").read_bytes()
                assert sha256(c) == leaf[elf.name, name]
                print(c.decode())
            if name in ("genlink", "sqlite3_complete"):
                r = command([exe, elf, "--symbol", name, "--emit", "module-jumps"], stem, 30)
                assert r["status"] == "passed"
                print(stem.with_suffix(".stdout").read_text())
assert sha256(exe.read_bytes()) == build
from audit_ctf import elf_loads
import struct
for file, table, n in [("lua/lua", 0x35b18, 34), ("sqlite/sqlite3", 0x1145a4, 26)]:
    data = (inputs / file).read_bytes()
    segment, = [s for s in elf_loads(data) if s["address"] <= table and
                table + n * 4 <= s["address"] + s["filesz"]]
    start = segment["file_offset"] + table - segment["address"]
    targets = {}
    for i, delta in enumerate(struct.unpack_from(f"<{n}i", data, start)):
        targets.setdefault(hex(table + delta), []).append(i)
    print(file, targets)
PY
```
