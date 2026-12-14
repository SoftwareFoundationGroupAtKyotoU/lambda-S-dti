# review — コードレビューのメモ（2026-12-11）

[CLAUDE.md](../CLAUDE.md) から参照される用途別ドキュメントの一つ。コンパイラ全体を通読して見つけた、不備・不自然な実装・最適化の余地のうち**未対応のもの**を置く。
[todo.md](todo.md) にすでに書かれている課題（型の hash consing、mref/marray の `has_tv`、monotonic の blame ラベル、I4/I6 など）はここでは繰り返さない。対応したらこのファイルから消し、経緯は [history.md](history.md) に書く（2026-12 に対応した分は history.md の「レビューの指摘への対応」の節）。

- 対象: `d216d06`（add bottom in compiler）＋ `c90d5da`（`ty_find` を入口に寄せる変更）
- 読んだ範囲: `libC/`（ty/crc/capp/app/lst/tpl/blame）、`lib/utils/coercion.ml`・`unify.ml`、`lib/backend/`（translate/kNormal/closure/static_manage/toC/builder）、`lib/interpreter/eval.ml` の前半、`lib/typing/typing.ml` の前半、`lib/pipeline.ml`
- 読んでいない範囲: `lib/bench/`、`lib/stdlib/`・`libC/stdlib_*.c`、`pp.ml`、`parser.mly`/`lexer.mll`、`eval.ml` の後半（match・ref/array・`coerce`）、`typing.ml` の CC 型検査

凡例: **[確認済み]** は実行またはコードで確かめたもの。**[要確認]** はコードを読んだだけの推測で、再現していないもの。

---

## 1. 確認済みで問題のなかったこと

- `dune runtest` と `compile_test/dotests.sh`（一時 prefix に `dune install --prefix` して PATH の先頭に置いたもの。2.1 を参照）は全件通る（2026-12-14、dotests 1510 件）
- 恒等の crc は必ず `&crc_id` になる。`new_id`、`toC_crc_gen` の `stm_crc`、`Cls.Coercion` の出力、`toC_crc_dyn` のどれも、proj も inj もない `C_ID` を別の実体として作らない。そのため `crc.c` の左 `C_TV` と右 `C_ID` の合成で `dti(c2->crcdat.id.g, …)` を呼んでも、g が既定値の 0（G_INT）になる心配はない
- `unify_meet_pointed` の OCaml 版（`lib/utils/unify.ml`）と C 版（`libC/ty.c`）は、⊥ を優先すること、`X & U` の扱い（OCaml は `staticize`、C は `dti` してから再帰。どちらも同じ結果になる）、`X & Y` の代入の向きの 3 点で一致している
- monotonic の DTI で作る ref/array の coercion の向き（`X! ;; Rf?` → `Ref(X1, X1, ?)`、`Rf! ;; X?` → `Ref(?, X1, X1)`）は、OCaml の `compose` と C の `normalize_tv`（`mid_eq_src = !has_proj`、`mid_eq_dst = !has_inj`）で一致している
- 評価順: `::` はインタプリタ（`eval.ml` の `ConsExp`）と k-正規化のどちらでも右から左、`&&`/`||` はどちらでも短絡評価する。インタプリタとコンパイラで副作用や blame の順序はずれない
- `alloc_crc`/`make_s_coercion*`/`occur_check_ty` の入口で `ty_find` するようになった後も、`compose_s_tv`・`internal_compose` の左 `C_TV`・`coerce` の `C_TV` にある `case SUBSTITUTED` は必要。crc を作った後に `compose_tv_tv` が型変数を新たに `SUBSTITUTED` にするため
- `CAST` と `MONOTONIC` は `Config.create` で同時に指定できない。MONOTONIC でしか使わない `unify_meet_pointed` が `#ifndef CAST` なしで `BASE_DUMMY` を参照していても問題はない
- C の `make_s_coercion` は一致する（consistent な）型の組しか受け取らない。呼び出し元は `consume`（`u_` とその meet `u__`）、toC のアクセスコード（rtti と、rtti がそれと同じかより精密な静的型）、自身の再帰（一致する組の成分）だけ。そのため `cannot_unify_crc` に来るのは monotonic の不変条件が壊れたときだけで、`TYTUPLE`/`TYTUPLE` で大きさを比べていないのも問題にならない
- `make_s_coercion_to_ground`/`from_ground` は `&tydyn` とのポインタ比較で足りる。呼ぶのは toC の `make_s_coercion_call` だけで、静的型が基底型 g の位置に限られ、不変条件から rtti は `?` か g（g に行き着く `SUBSTITUTED` を含む。型変数が `?` に解決されることはない）
- 型変数を rtti に含む ref/array を別のビューから読み書きしても、アクセスの時点で型変数は解決済み。ビューへのキャストが `new_mref`/`new_marray` で meet を取り、そこで DTI されるため。`compile_test/original/{ref,array}/tv_*.ml` と全ベンチの全 mutant にプローブを入れて確かめた（2026-12-11）: `make_s_coercion` の `TYVAR`/`TYVAR`、`to_ground`/`from_ground` に未解決の型変数、アクセス中の DTI、`coerce` の `C_TV` で未解決の X への `X!`、のどれも 0 回

---

## 2. 不備（直したほうがよいもの）

### 2.1 compile_test が作業ツリーではなく、インストール済みの古いコードを検査する [確認済み]

`compile_test/dotests.sh` は PATH の `lSdti` を呼ぶ。`Resources.find_root_dir`（`lib/utils/resources.ml`）は実行ファイルの位置から `<prefix>/share/lambda-S-dti` を root とするので、**libC もインストール時にコピーしたものが使われる**。`dune install` を忘れると、OCaml 側も libC 側も古いまま検査される。

- 2026-12-11 の例: インストール済みの `lSdti` と libC が 12/08 のままで、dotests の `original/{array,ref}/latent_bot.ml` が monotonic の 4 モードで失敗した。最新を `dune install --prefix` した版では全件通った（失敗はテストの環境のせいで、コードの不具合ではない）
- `./_build/default/bin/main.exe -c` は root が見つからずに失敗する（`howto.md` の「dune install していない場合」の記述は `--help` にしか当てはまらない）
- CI（`.github/workflows/ci.yml`）は `dune install` してから dotests を流すので、この問題はない。ローカルで手で流すときだけの問題
- 案: `LSDTI_ROOT_DIR` による上書きを復活させ（todo.md「その他の小さな TODO」の `resources.ml:19` と同じ件）、dotests/mutation_test では `_build/default/bin/main.exe` を `LSDTI_ROOT_DIR=<repo>` で呼ぶ。少なくとも、スクリプトの最初でインストール版の libC と作業ツリーの `libC/` を `diff -rq` し、違えば警告する

### 2.2 `cast`（CAST + PROFILE）のタプルの経路で、wrapper を辿る条件が逆 [確認済み（コードの比較）]

`libC/capp.c` の `cast` の `TYTUPLE → DYN`（`all_dyn` のとき）が `while(tmp->wrap != 1)` になっている。同じ関数の `TYTUPLE → TYTUPLE` は `while(tmp->wrap == 1)` で、こちらが正しい。wrap されていない生のタプルで `tpl_wrap` の `w` を読みにいくので、`-b` のプロファイルビルド（bench の `_profile`）で `(?, …, ?)` 型のタプルを `?` へ inject すると、不正なメモリを読む。通常のビルドでは `#ifdef PROFILE` の中なので影響しない。

### 2.3 出力ファイル名のキーに `tvs_opt` と最適化レベルが入っていない [確認済み（コード）]

`Builder.unique_base`（`lib/backend/builder.ml`）の `mode_key` は intoB/static/eager/alt/monotonic/hash だけで決まる。`--tvs_opt_off` や `-O0`/`-O3` だけが違う実行は同じ `.c`/`.out` を上書きし合う。dotests の「File exists / Text file busy ならリトライ」（`dotests.sh` の冒頭）は、この衝突の対症療法。キーに `tvs_opt` と `opt_level` を足し、さらにプロセス ID か一時ファイルを使えば、リトライは要らなくなる。

### 2.4 REPL モードとファイルモードで clang のフラグが違う [確認済み（コード）]

`builder.ml` の REPL（stdin）用のコマンドだけが `-std=c2x -pg` を付ける。ファイルモードは `-std` を指定せず、clang の既定に任せている（`enum tykind : uint8_t` は C23 の機能なので、古い clang では拡張扱いになる）。`-pg` は gprof 用の計測コードを入れ、カレントディレクトリに `gmon.out` を書く。両方で `-std=c2x` に揃え、`-pg` は外すか、フラグで指定したときだけにする。

---

## 3. 不自然な実装・整理したほうがよいもの

- **共有されうる crc をその場で書き換える**: `compose_s_tv`、`internal_compose` の左 `C_TV`、`coerce` の `C_TV` が、`SUBSTITUTED` を見つけると `crcdat.tv.tv_ptr` を代表に書き換える。対象の crc は static な crc（toC が出力したもの）のこともある。同値類は変わらないので結果は正しく、`C_TV` を含む static な crc は intern 表に入らない（toC の `static_crc_names` が `has_tv` の crc を除く）のでハッシュのずれも起きない。ただ、共有オブジェクトを黙って書き換えるのは読みにくい。書き換えずに、ローカル変数で `ty_find` した結果を使うほうが素直
- **CAST モードの `cast` が `dti` を使わない**: `capp.c` の `? ⇒ X` の分岐は、`*t2 = tyint` や、型変数ノードの `GC_MALLOC` を自前で書いていて、`ty.c` の `dti()`/`newty()` と重複している。PROFILE の `dti_by_ground` も CAST では数えられない。`dti(tag_of(x), size_of(x), t2)` を呼んでから cast し直す形にまとめられる
- `closure.ml` の `List.mem fundef !toplevel` は、関数定義を足すたびに既存の全定義と構造比較する（関数の数の 2 乗）。バックトラック時は `toplevel` を戻しているので、重複は起きないはず。不要なら消し、必要なら名前で比べる。また、known 判定のバックトラック（MinCaml と同じ方式）は、入れ子の深さについて最悪で指数時間になる
- `KNormal.genvar` の `let v = !counter in` の `v` は使われていない。`eval.ml` の while のエラーメッセージが "for: non-unit in while" になっている（while の誤り）
- `Pipeline` の各フェーズは、`ppf` が `Utils.Format.empty_formatter` でもプログラム全体を整形する（`fprintf ppf "%a" Pp...`）。bench で数百の mutant を生成するときは、無駄なコストになる。`config.debug` のときだけ整形する
- toC は `CSeq (CId _, CInj D)`（dummy の inject）を `crc_inj_DUMMY` に対応させていない（`toC.ml` の `Cls.Coercion` と `stm_crc`）。`static_manage.ml` は登録しないので、もし来ると `CrcTmpManager.find` が `Not_found` になる。静的な翻訳では `TyDummy` が出ないので到達しないが、C 側には `crc_inj_DUMMY` があるので揃えておくとよい
- libC は `-D STATIC -D MONOTONIC` を同時に付けるとコンパイルできない（`arr.h` が `MONOTONIC` のとき `ty *u` を持つが、`STATIC` では `ty` が宣言されない。`stdlib_*.c` で失敗）。`Config.create` が static のとき monotonic を false にするので今は実害がない。libC の側で `#if defined(STATIC) && defined(MONOTONIC)` を `#error` にしておくと、組み合わせを変えたときにすぐ分かる

---

## 4. 最適化の候補（todo.md にないもの）

### C ランタイム

- **空リストに wrapper を作らない**: `coerce` の `C_LIST`（非 EAGER）、`tl`（`lst.c`）、CAST の `cast` の `TYLIST → TYLIST` は、値が `NULL`（空リスト）でも wrapper を `GC_MALLOC` する。空リストは coercion をかけても空リストなので、`NULL` を返せばよい。`is_NULL` が wrapper を辿る回数も減る
- **compose cache のハッシュが対称**: `crc.c` の compose cache のハッシュは `(c1 >> 3) ^ (c2 >> 3)` なので、`compose(a, b)` と `compose(b, a)` が同じスロットに入り、追い出し合う（関数プロキシの合成では両方の順が出やすい）。`c1 * 定数 + c2` のような非対称な混ぜ方にする
- **全部が恒等か、intern で既存の crc が見つかる場合にも配列を確保している**: `internal_compose` の `C_TUPLE`/`C_TUPLE` と `normalize_tv` の `TYTUPLE` は、要素の crc の配列を先に `GC_MALLOC` する。`make_s_coercion` と同じように、スタックの配列に作ってから、必要なときだけ `heap_crcs` で写す。`unify_meet_pointed` の `TYTUPLE` も、`eq1`/`eq2` で既存の型を返す場合に `tys` が無駄になる
- **`unify_meet_pointed` の「子が同じなら既存のノードを返す」判定が、`SUBSTITUTED` の子で外れる**: `l == u1->tydat.tyfun.left` などは、`ty_find` する前のポインタと比べている。子が `SUBSTITUTED` なら、同じ型でも新しいノードを確保する。`ty_find` した子と比べる（ついでに子のポインタを代表に縮めてもよい）
- **toC が生成するタグ判定で `ty_find` を通す**: `make_s_coercion_call`（`toC.ml`）が生成する `rtti->tykind == DYN`/`TYLIST` などの判定は、rtti が `SUBSTITUTED` だとどれにも当たらず、汎用の `make_s_coercion` に落ちる。結果は正しいが遅い経路を通る。判定の前に `rtti = ty_find(rtti)` を出力すれば避けられる（子の rtti も同様）
- **`hash_crc` の軽量化**（効果は小さい見込みなので、測ってから）: `rid_proj` をハッシュから外す（同じ形で rid だけ違う crc は少ない）、タプルで全要素を回る部分を先頭の数要素に絞る、`C_BOT` の `g + size + kind_bot + p_bot` の単純な足し算（別の組が同じ値になる）を混ぜ方の良いものにする
- **`normalize_tv` の ref/array で ⊥ の検査を省く**: `new_mref_tv`/`new_marray_tv` は作るたびに `ty_is_bottom_free` で型を辿る。`normalize_tv` から来る中身は DTI で作った型（`dti` は ⊥ を作らない）なので、`has_bot_mid = 0` と決まる。⊥ を含みうるのは `compose_mkey`/`new_mref` の meet の結果だけ

### コンパイラ（OCaml 側）

- **パターンの束縛ごとに、スクルーティニーからの hd/tl/tget の経路を計算し直す**: `KNormal.k_normalize_mf` は、パターン変数ごとに `Hd`/`Tl`/`Tget` の列を根から作る（`x :: y :: rest` なら `tl` を 3 回、`(a, (b, c))` なら外側の `tget` を 2 回）。lazy なリスト・タプル（非 EAGER）では、`hd`/`tl`/`tget` のたびに coercion の適用や wrapper の確保が走るので、同じ経路を共有する（部分パターンごとに一度だけ let で束縛する）と減る。toC の `Match` の判定のコードも同じ経路を辿っていないか、あわせて確認する

### インタプリタ

- **関数を呼ぶたびに本体へ型の代入をしている**: `eval.ml` の `FunB`/`FunS`/`FunDual` は、`fun ys -> fun v -> eval … (subst_exp … f')` の形で、引数を受け取るたびに本体全体へ `subst_exp` をかける。`FixB` 等と同じく、`fun ys -> let f' = subst_exp … in fun v -> …` と型適用の時点で一度だけにできる。`tvs = []` なら代入そのものを省ける
- `Coercion.compose` は再帰のたびに両方の引数を `normalize_coercion` する。最初の一度だけにできないか検討する（ベンチの対象外なので優先度は低い）

---

## 5. 次に確かめること・残っている判断

- `coerce` の `C_TV`（`capp.c` 末尾）の「`X!q` は未解決の X では来ない」という前提（来ると、タグのない値に `tag_of` をかけて DTI する）。プローブでは全テスト・全 mutant で一度も来なかった（第 1 節）。理論上の根拠（未解決の型変数の型を持つ値は、射影を通らないと作れない）を確かめ、コメントに書く
- インタプリタの monotonic の deref/subst/get/put（`eval.ml` の `make_s_coercion ... dummy_range`）も、C と同じ理由で一致しない組は来ないはず。来た場合に blame（ラベルは dummy）になるのか、バグとして止めるべきかを確かめる
- `git stash` の `stash@{0}`（`WIP: src_prec (no meet in make_s_coercion) + ty_find refactor`、基点 `f809996`）: 固有の内容は `src_prec` 版の `make_s_coercion` と書き換え前の `ty_find` だけ（ほかは `d216d06`/`c90d5da` に入っている）。`src_prec` を使わないなら drop してよい
- 別セッションのバックアップ `/tmp/claude-1000/s/633347153497/scratchpad/backup-20261211-113258/`（patch 3 つ、`latent_bot.ml` 2 つ、`worktree_files.tgz`）: scratchpad は再起動などで消えうる。上の stash と同じ内容なら不要。残すなら別の場所へ
- 今回読まなかった範囲（冒頭の「読んでいない範囲」）
