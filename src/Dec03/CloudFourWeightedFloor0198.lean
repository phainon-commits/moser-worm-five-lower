import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0198
def c3147 : Cut := ⟨3147,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3147 : AnnotatedLeaf := [⟨⟨9554541173005718,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨47973925903745972,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14529126961176244,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t3147 : CornerProof.Search := .done
def c3152 : Cut := ⟨3152,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3152 : AnnotatedLeaf := [⟨⟨10374560638757165,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨6366206005729559,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨55316827393441210,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t3152 : CornerProof.Search := .done
def c3168 : Cut := ⟨3168,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3168 : AnnotatedLeaf := [⟨⟨10374560638757165,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨6366206005729559,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨55316827393441210,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t3168 : CornerProof.Search := .done
def c3169 : Cut := ⟨3169,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3169 : AnnotatedLeaf := [⟨⟨10374560638757165,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6366206005729559,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨55316827393441210,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t3169 : CornerProof.Search := .done
def c3172 : Cut := ⟨3172,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3172 : AnnotatedLeaf := [⟨⟨34805770032599274,[0, 9, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24121159051841551,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13130664953487110,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t3172 : CornerProof.Search := .done
def c3173 : Cut := ⟨3173,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3173 : AnnotatedLeaf := [⟨⟨14992900877389019,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10618330027861034,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨46446363132677882,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t3173 : CornerProof.Search := .done
def c3187 : Cut := ⟨3187,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3187 : AnnotatedLeaf := [⟨⟨19187156172690779,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨38952469189333447,[0, 6, 2, 7, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨13917968675903708,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t3187 : CornerProof.Search := .done
def c3203 : Cut := ⟨3203,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f3203 : AnnotatedLeaf := [⟨⟨11339184470841270,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨39737461376190903,[0, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20980948190895762,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩]
def t3203 : CornerProof.Search := .done
def c3207 : Cut := ⟨3207,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f3207 : AnnotatedLeaf := [⟨⟨11339184470841270,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨39737461376190903,[0, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20980948190895762,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩]
def t3207 : CornerProof.Search := .done
def c3215 : Cut := ⟨3215,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3215 : AnnotatedLeaf := [⟨⟨944797771919881,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46375636082113865,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24737160183894188,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3215 : CornerProof.Search := .done
def c3222 : Cut := ⟨3222,[(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f3222 : AnnotatedLeaf := [⟨⟨8338482083926898,[0, 8, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨32110714702603552,[7, 0, 8, 2, 3, 1, 11, 4]⟩,.terminal⟩,⟨⟨31608397251397484,[7, 0, 9, 8, 10, 1, 11, 4]⟩,.terminal⟩]
def t3222 : CornerProof.Search := .done
def c3229 : Cut := ⟨3229,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f3229 : AnnotatedLeaf := [⟨⟨6736437701357445,[0, 9, 10, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26019457279543651,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39301699057026839,[0, 2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t3229 : CornerProof.Search := .done
def c3230 : Cut := ⟨3230,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f3230 : AnnotatedLeaf := [⟨⟨10828189988276343,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10209375295406900,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨51020028754244692,[0, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t3230 : CornerProof.Search := .done
def c3237 : Cut := ⟨3237,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f3237 : AnnotatedLeaf := [⟨⟨26263785557721439,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨523866634991080,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨45269941845215416,[0, 8, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t3237 : CornerProof.Search := .done
def c3240 : Cut := ⟨3240,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f3240 : AnnotatedLeaf := [⟨⟨24523628600832271,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12616428599766416,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34917536837329247,[0, 8, 5, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩]
def t3240 : CornerProof.Search := .done
def c3245 : Cut := ⟨3245,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(0,2719696793371278),(8610882487532388,12861160760758788),(0,2719696793371278),(0,4305441243766194)]⟩
def f3245 : AnnotatedLeaf := [⟨⟨17999397127209603,[0, 9, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20949492673197603,[0, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨33108704237520728,[0, 2, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩]
def t3245 : CornerProof.Search := .done
def c3247 : Cut := ⟨3247,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f3247 : AnnotatedLeaf := [⟨⟨24523628600832271,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12616428599766416,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34917536837329247,[0, 8, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t3247 : CornerProof.Search := .done
def c3253 : Cut := ⟨3253,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f3253 : AnnotatedLeaf := [⟨⟨24523628600832271,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12616428599766416,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34917536837329247,[0, 8, 5, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩]
def t3253 : CornerProof.Search := .done
def cuts : List Cut := [c3147,c3152,c3168,c3169,c3172,c3173,c3187,c3203,c3207,c3215,c3222,c3229,c3230,c3237,c3240,c3245,c3247,c3253]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3147,t3147,c3147.box),(f3152,t3152,c3152.box),(f3168,t3168,c3168.box),(f3169,t3169,c3169.box),(f3172,t3172,c3172.box),(f3173,t3173,c3173.box),(f3187,t3187,c3187.box),(f3203,t3203,c3203.box),(f3207,t3207,c3207.box),(f3215,t3215,c3215.box),(f3222,t3222,c3222.box),(f3229,t3229,c3229.box),(f3230,t3230,c3230.box),(f3237,t3237,c3237.box),(f3240,t3240,c3240.box),(f3245,t3245,c3245.box),(f3247,t3247,c3247.box),(f3253,t3253,c3253.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3147 : FifthStrict.CornerKernel.rawCheck f3147 t3147 c3147.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3147 : StrictCut c3147 := physical c3147 f3147 t3147 check3147
theorem check3152 : FifthStrict.CornerKernel.rawCheck f3152 t3152 c3152.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3152 : StrictCut c3152 := physical c3152 f3152 t3152 check3152
theorem check3168 : FifthStrict.CornerKernel.rawCheck f3168 t3168 c3168.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3168 : StrictCut c3168 := physical c3168 f3168 t3168 check3168
theorem check3169 : FifthStrict.CornerKernel.rawCheck f3169 t3169 c3169.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3169 : StrictCut c3169 := physical c3169 f3169 t3169 check3169
theorem check3172 : FifthStrict.CornerKernel.rawCheck f3172 t3172 c3172.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3172 : StrictCut c3172 := physical c3172 f3172 t3172 check3172
theorem check3173 : FifthStrict.CornerKernel.rawCheck f3173 t3173 c3173.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3173 : StrictCut c3173 := physical c3173 f3173 t3173 check3173
theorem check3187 : FifthStrict.CornerKernel.rawCheck f3187 t3187 c3187.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3187 : StrictCut c3187 := physical c3187 f3187 t3187 check3187
theorem check3203 : FifthStrict.CornerKernel.rawCheck f3203 t3203 c3203.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3203 : StrictCut c3203 := physical c3203 f3203 t3203 check3203
theorem check3207 : FifthStrict.CornerKernel.rawCheck f3207 t3207 c3207.box = true := check_of_batch batchCheckOK 8 rfl
theorem area3207 : StrictCut c3207 := physical c3207 f3207 t3207 check3207
theorem check3215 : FifthStrict.CornerKernel.rawCheck f3215 t3215 c3215.box = true := check_of_batch batchCheckOK 9 rfl
theorem area3215 : StrictCut c3215 := physical c3215 f3215 t3215 check3215
theorem check3222 : FifthStrict.CornerKernel.rawCheck f3222 t3222 c3222.box = true := check_of_batch batchCheckOK 10 rfl
theorem area3222 : StrictCut c3222 := physical c3222 f3222 t3222 check3222
theorem check3229 : FifthStrict.CornerKernel.rawCheck f3229 t3229 c3229.box = true := check_of_batch batchCheckOK 11 rfl
theorem area3229 : StrictCut c3229 := physical c3229 f3229 t3229 check3229
theorem check3230 : FifthStrict.CornerKernel.rawCheck f3230 t3230 c3230.box = true := check_of_batch batchCheckOK 12 rfl
theorem area3230 : StrictCut c3230 := physical c3230 f3230 t3230 check3230
theorem check3237 : FifthStrict.CornerKernel.rawCheck f3237 t3237 c3237.box = true := check_of_batch batchCheckOK 13 rfl
theorem area3237 : StrictCut c3237 := physical c3237 f3237 t3237 check3237
theorem check3240 : FifthStrict.CornerKernel.rawCheck f3240 t3240 c3240.box = true := check_of_batch batchCheckOK 14 rfl
theorem area3240 : StrictCut c3240 := physical c3240 f3240 t3240 check3240
theorem check3245 : FifthStrict.CornerKernel.rawCheck f3245 t3245 c3245.box = true := check_of_batch batchCheckOK 15 rfl
theorem area3245 : StrictCut c3245 := physical c3245 f3245 t3245 check3245
theorem check3247 : FifthStrict.CornerKernel.rawCheck f3247 t3247 c3247.box = true := check_of_batch batchCheckOK 16 rfl
theorem area3247 : StrictCut c3247 := physical c3247 f3247 t3247 check3247
theorem check3253 : FifthStrict.CornerKernel.rawCheck f3253 t3253 c3253.box = true := check_of_batch batchCheckOK 17 rfl
theorem area3253 : StrictCut c3253 := physical c3253 f3253 t3253 check3253
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3147
  · exact area3152
  · exact area3168
  · exact area3169
  · exact area3172
  · exact area3173
  · exact area3187
  · exact area3203
  · exact area3207
  · exact area3215
  · exact area3222
  · exact area3229
  · exact area3230
  · exact area3237
  · exact area3240
  · exact area3245
  · exact area3247
  · exact area3253
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0198
