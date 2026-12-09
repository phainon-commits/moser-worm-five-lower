import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0304
def c19040 : Cut := ⟨19040,[(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f19040 : AnnotatedLeaf := [⟨⟨37049224640146208,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2702015300946251,[0, 8, 5, 10, 1, 3, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨32306354096835476,[0, 9, 5, 10, 11, 7]⟩,(.rotate 3 .terminal)⟩]
def t19040 : CornerProof.Search := .done
def c19041 : Cut := ⟨19041,[(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-11839963420357035,-11301783264886261),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f19041 : AnnotatedLeaf := [⟨⟨20891916061487914,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨27634428794483509,[0, 5, 10, 1, 3, 7]⟩,.terminal⟩,⟨⟨23531249181956512,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t19041 : CornerProof.Search := .done
def c19047 : Cut := ⟨19047,[(0,1179039625338073),(124683440379501259,125567720098504814),(3537118876014220,14148475504056880),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-13598483966856393,-12918559768513574),(9149062643003162,9687242798473936),(-5439393586742557,-1359848396685640),(1076360310941548,4305441243766194)]⟩
def f19047 : AnnotatedLeaf := [⟨⟨6210006464536961,[0, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨49862893609768883,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨15984693963622091,[7, 0, 2, 3, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t19047 : CornerProof.Search := .done
def c19056 : Cut := ⟨19056,[(2358079250676146,3537118876014219),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-14278408165199213,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9149062643003162,9687242798473936),(-5439393586742557,-1359848396685640),(2152720621883097,4305441243766194)]⟩
def f19056 : AnnotatedLeaf := [⟨⟨6210006464536961,[0, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨49862893609768883,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15984693963622091,[7, 0, 2, 3, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t19056 : CornerProof.Search := .done
def c19070 : Cut := ⟨19070,[(0,1179039625338073),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(8341792409797000,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]⟩
def f19070 : AnnotatedLeaf := [⟨⟨23430111809095856,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨23012664152435630,[4, 7, 12, 0, 2, 8, 3, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨25614818076396449,[0, 9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t19070 : CornerProof.Search := .done
def c19071 : Cut := ⟨19071,[(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]⟩
def f19071 : AnnotatedLeaf := [⟨⟨5096231761100693,[0, 9, 2, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨28538093353537968,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨38423268923289274,[0, 9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t19071 : CornerProof.Search := .done
def c19073 : Cut := ⟨19073,[(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f19073 : AnnotatedLeaf := [⟨⟨3123158146209494,[0, 2, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16816562514521542,[4, 7, 0, 9, 2, 3, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨52117873377196898,[9, 8, 5, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t19073 : CornerProof.Search := .done
def c19076 : Cut := ⟨19076,[(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f19076 : AnnotatedLeaf := [⟨⟨14195725913107571,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11150609242840854,[0, 9, 2, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨46711258881979510,[0, 9, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 8 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t19076 : CornerProof.Search := .done
def c19083 : Cut := ⟨19083,[(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-1359848396685640,-679924198342820),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f19083 : AnnotatedLeaf := [⟨⟨2370266675253789,[4, 7, 0, 9, 2, 10, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨34028005116338224,[4, 7, 0, 9, 2, 3, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨35659322246335922,[0, 9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t19083 : CornerProof.Search := .done
def c19085 : Cut := ⟨19085,[(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-679924198342820,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f19085 : AnnotatedLeaf := [⟨⟨16194277655221858,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨12478591573686303,[4, 7, 0, 9, 8, 3, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨43384724809019773,[4, 7, 12, 9, 8, 5, 10, 1, 6]⟩,(.rotate 8 .terminal)⟩]
def t19085 : CornerProof.Search := .done
def c19087 : Cut := ⟨19087,[(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-679924198342820,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f19087 : AnnotatedLeaf := [⟨⟨13682103404348383,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16088680117374356,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨42286810516205195,[0, 9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t19087 : CornerProof.Search := .done
def c19094 : Cut := ⟨19094,[(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-679924198342820,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f19094 : AnnotatedLeaf := [⟨⟨13682103404348383,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16088680117374356,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨42286810516205195,[0, 9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t19094 : CornerProof.Search := .done
def c19095 : Cut := ⟨19095,[(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-679924198342820,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f19095 : AnnotatedLeaf := [⟨⟨12484742914316539,[4, 7, 0, 9, 2, 3, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨24363335402030990,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨35209515721580406,[4, 0, 9, 8, 5, 1, 11, 6]⟩,.terminal⟩]
def t19095 : CornerProof.Search := .done
def c19097 : Cut := ⟨19097,[(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f19097 : AnnotatedLeaf := [⟨⟨17007975641988985,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13834829056248311,[4, 0, 9, 2, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨41214789339690639,[0, 9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t19097 : CornerProof.Search := .done
def c19101 : Cut := ⟨19101,[(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(56431904770803,2152720621883097)]⟩
def f19101 : AnnotatedLeaf := [⟨⟨8718983001877711,[4, 7, 0, 9, 3, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10337211808298459,[4, 7, 0, 9, 3, 1, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨53001399227751764,[4, 7, 0, 9, 8, 5, 1, 6]⟩,(.rotate 7 .terminal)⟩]
def t19101 : CornerProof.Search := .done
def c19103 : Cut := ⟨19103,[(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f19103 : AnnotatedLeaf := [⟨⟨8718983001877711,[4, 7, 0, 9, 3, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10337211808298459,[4, 7, 0, 9, 3, 1, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨53001399227751764,[4, 7, 0, 9, 8, 5, 1, 6]⟩,(.rotate 7 .terminal)⟩]
def t19103 : CornerProof.Search := .done
def c19104 : Cut := ⟨19104,[(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f19104 : AnnotatedLeaf := [⟨⟨7753983595238920,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨29907075878930246,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨34396534563758769,[4, 0, 9, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t19104 : CornerProof.Search := .done
def c19106 : Cut := ⟨19106,[(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(8341792409797000,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]⟩
def f19106 : AnnotatedLeaf := [⟨⟨23430111809095856,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨23012664152435630,[4, 7, 12, 0, 2, 8, 3, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨25614818076396449,[0, 9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t19106 : CornerProof.Search := .done
def cuts : List Cut := [c19040,c19041,c19047,c19056,c19070,c19071,c19073,c19076,c19083,c19085,c19087,c19094,c19095,c19097,c19101,c19103,c19104,c19106]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19040,t19040,c19040.box),(f19041,t19041,c19041.box),(f19047,t19047,c19047.box),(f19056,t19056,c19056.box),(f19070,t19070,c19070.box),(f19071,t19071,c19071.box),(f19073,t19073,c19073.box),(f19076,t19076,c19076.box),(f19083,t19083,c19083.box),(f19085,t19085,c19085.box),(f19087,t19087,c19087.box),(f19094,t19094,c19094.box),(f19095,t19095,c19095.box),(f19097,t19097,c19097.box),(f19101,t19101,c19101.box),(f19103,t19103,c19103.box),(f19104,t19104,c19104.box),(f19106,t19106,c19106.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19040 : FifthStrict.CornerKernel.rawCheck f19040 t19040 c19040.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19040 : StrictCut c19040 := physical c19040 f19040 t19040 check19040
theorem check19041 : FifthStrict.CornerKernel.rawCheck f19041 t19041 c19041.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19041 : StrictCut c19041 := physical c19041 f19041 t19041 check19041
theorem check19047 : FifthStrict.CornerKernel.rawCheck f19047 t19047 c19047.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19047 : StrictCut c19047 := physical c19047 f19047 t19047 check19047
theorem check19056 : FifthStrict.CornerKernel.rawCheck f19056 t19056 c19056.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19056 : StrictCut c19056 := physical c19056 f19056 t19056 check19056
theorem check19070 : FifthStrict.CornerKernel.rawCheck f19070 t19070 c19070.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19070 : StrictCut c19070 := physical c19070 f19070 t19070 check19070
theorem check19071 : FifthStrict.CornerKernel.rawCheck f19071 t19071 c19071.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19071 : StrictCut c19071 := physical c19071 f19071 t19071 check19071
theorem check19073 : FifthStrict.CornerKernel.rawCheck f19073 t19073 c19073.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19073 : StrictCut c19073 := physical c19073 f19073 t19073 check19073
theorem check19076 : FifthStrict.CornerKernel.rawCheck f19076 t19076 c19076.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19076 : StrictCut c19076 := physical c19076 f19076 t19076 check19076
theorem check19083 : FifthStrict.CornerKernel.rawCheck f19083 t19083 c19083.box = true := check_of_batch batchCheckOK 8 rfl
theorem area19083 : StrictCut c19083 := physical c19083 f19083 t19083 check19083
theorem check19085 : FifthStrict.CornerKernel.rawCheck f19085 t19085 c19085.box = true := check_of_batch batchCheckOK 9 rfl
theorem area19085 : StrictCut c19085 := physical c19085 f19085 t19085 check19085
theorem check19087 : FifthStrict.CornerKernel.rawCheck f19087 t19087 c19087.box = true := check_of_batch batchCheckOK 10 rfl
theorem area19087 : StrictCut c19087 := physical c19087 f19087 t19087 check19087
theorem check19094 : FifthStrict.CornerKernel.rawCheck f19094 t19094 c19094.box = true := check_of_batch batchCheckOK 11 rfl
theorem area19094 : StrictCut c19094 := physical c19094 f19094 t19094 check19094
theorem check19095 : FifthStrict.CornerKernel.rawCheck f19095 t19095 c19095.box = true := check_of_batch batchCheckOK 12 rfl
theorem area19095 : StrictCut c19095 := physical c19095 f19095 t19095 check19095
theorem check19097 : FifthStrict.CornerKernel.rawCheck f19097 t19097 c19097.box = true := check_of_batch batchCheckOK 13 rfl
theorem area19097 : StrictCut c19097 := physical c19097 f19097 t19097 check19097
theorem check19101 : FifthStrict.CornerKernel.rawCheck f19101 t19101 c19101.box = true := check_of_batch batchCheckOK 14 rfl
theorem area19101 : StrictCut c19101 := physical c19101 f19101 t19101 check19101
theorem check19103 : FifthStrict.CornerKernel.rawCheck f19103 t19103 c19103.box = true := check_of_batch batchCheckOK 15 rfl
theorem area19103 : StrictCut c19103 := physical c19103 f19103 t19103 check19103
theorem check19104 : FifthStrict.CornerKernel.rawCheck f19104 t19104 c19104.box = true := check_of_batch batchCheckOK 16 rfl
theorem area19104 : StrictCut c19104 := physical c19104 f19104 t19104 check19104
theorem check19106 : FifthStrict.CornerKernel.rawCheck f19106 t19106 c19106.box = true := check_of_batch batchCheckOK 17 rfl
theorem area19106 : StrictCut c19106 := physical c19106 f19106 t19106 check19106
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19040
  · exact area19041
  · exact area19047
  · exact area19056
  · exact area19070
  · exact area19071
  · exact area19073
  · exact area19076
  · exact area19083
  · exact area19085
  · exact area19087
  · exact area19094
  · exact area19095
  · exact area19097
  · exact area19101
  · exact area19103
  · exact area19104
  · exact area19106
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0304
