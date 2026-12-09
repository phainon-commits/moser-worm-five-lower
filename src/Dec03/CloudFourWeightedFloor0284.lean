import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0284
def c16161 : Cut := ⟨16161,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-13598483966856393,-12918559768513574),(-7534522176590841,-6458161865649292),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f16161 : AnnotatedLeaf := [⟨⟨21966986037093025,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28688081595815885,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨21402526405019024,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t16161 : CornerProof.Search := .done
def c16181 : Cut := ⟨16181,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-7534522176590841,-6996342021120067),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16181 : AnnotatedLeaf := [⟨⟨17208760452838375,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15948110899589787,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨38900722685499772,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t16181 : CornerProof.Search := .done
def c16222 : Cut := ⟨16222,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-8610882487532389,-8072702332061615),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f16222 : AnnotatedLeaf := [⟨⟨5451433329842383,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7793149924017484,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨58813010784068068,[0, 6, 2, 7, 10, 1, 5, 12]⟩,.terminal⟩]
def t16222 : CornerProof.Search := .done
def c16232 : Cut := ⟨16232,[(68384298269608258,70742377520284405),(343542670832881130,343984810692382908),(0,3537118876014220),(-2719696793371279,-2039772595028460),(-8341792409797002,-8072702332061615),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f16232 : AnnotatedLeaf := [⟨⟨11719167450525305,[6, 2, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨30060046110682281,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨30278380476720349,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t16232 : CornerProof.Search := .done
def c16233 : Cut := ⟨16233,[(68384298269608258,70742377520284405),(343542670832881130,343984810692382908),(0,3537118876014220),(-2039772595028460,-1359848396685640),(-8341792409797002,-8072702332061615),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f16233 : AnnotatedLeaf := [⟨⟨11719167450525305,[6, 2, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨30060046110682281,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨30278380476720349,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t16233 : CornerProof.Search := .done
def c16234 : Cut := ⟨16234,[(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f16234 : AnnotatedLeaf := [⟨⟨23315225294147236,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15291327490446019,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨33451041253334680,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t16234 : CornerProof.Search := .done
def c16241 : Cut := ⟨16241,[(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f16241 : AnnotatedLeaf := [⟨⟨23315225294147236,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨15291327490446019,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨33451041253334680,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16241 : CornerProof.Search := .done
def c16272 : Cut := ⟨16272,[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,3537118876014220),(10878787173485113,12238635570170752),(-10225422953944712,-9687242798473938),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2039772595028458,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16272 : AnnotatedLeaf := [⟨⟨16690140403326791,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨53890844013256372,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1476609621344772,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t16272 : CornerProof.Search := .done
def c16274 : Cut := ⟨16274,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16274 : AnnotatedLeaf := [⟨⟨12931700317463118,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨37752913595132322,[2, 7, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21372980125332495,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t16274 : CornerProof.Search := .done
def c16275 : Cut := ⟨16275,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16275 : AnnotatedLeaf := [⟨⟨18589020424043153,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18716019555634398,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34752554058250384,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t16275 : CornerProof.Search := .done
def c16287 : Cut := ⟨16287,[(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(0,14148475504056880),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f16287 : AnnotatedLeaf := [⟨⟨2541963783315373,[0, 6, 2, 1, 3, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨49921150877511855,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19594479377100706,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t16287 : CornerProof.Search := .done
def c16289 : Cut := ⟨16289,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f16289 : AnnotatedLeaf := [⟨⟨24634441074786806,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨41505338817448867,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5917814145692262,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t16289 : CornerProof.Search := .done
def c16293 : Cut := ⟨16293,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16293 : AnnotatedLeaf := [⟨⟨24634441074786806,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨41505338817448867,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5917814145692262,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t16293 : CornerProof.Search := .done
def c16296 : Cut := ⟨16296,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16296 : AnnotatedLeaf := [⟨⟨24634441074786806,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨41505338817448867,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5917814145692262,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t16296 : CornerProof.Search := .done
def c16299 : Cut := ⟨16299,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16299 : AnnotatedLeaf := [⟨⟨24634441074786806,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨41505338817448867,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5917814145692262,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t16299 : CornerProof.Search := .done
def c16301 : Cut := ⟨16301,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16301 : AnnotatedLeaf := [⟨⟨24634441074786806,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨41505338817448867,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5917814145692262,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t16301 : CornerProof.Search := .done
def c16305 : Cut := ⟨16305,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,0)]⟩
def f16305 : AnnotatedLeaf := [⟨⟨34832773255677017,[4, 6, 2, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21602742537336267,[4, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15622078244914650,[4, 6, 2, 1, 11]⟩,.terminal⟩]
def t16305 : CornerProof.Search := .done
def c16310 : Cut := ⟨16310,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-10763603109415486,-9687242798473938),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16310 : AnnotatedLeaf := [⟨⟨16690140403326791,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨53890844013256372,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1476609621344772,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t16310 : CornerProof.Search := .done
def cuts : List Cut := [c16161,c16181,c16222,c16232,c16233,c16234,c16241,c16272,c16274,c16275,c16287,c16289,c16293,c16296,c16299,c16301,c16305,c16310]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16161,t16161,c16161.box),(f16181,t16181,c16181.box),(f16222,t16222,c16222.box),(f16232,t16232,c16232.box),(f16233,t16233,c16233.box),(f16234,t16234,c16234.box),(f16241,t16241,c16241.box),(f16272,t16272,c16272.box),(f16274,t16274,c16274.box),(f16275,t16275,c16275.box),(f16287,t16287,c16287.box),(f16289,t16289,c16289.box),(f16293,t16293,c16293.box),(f16296,t16296,c16296.box),(f16299,t16299,c16299.box),(f16301,t16301,c16301.box),(f16305,t16305,c16305.box),(f16310,t16310,c16310.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16161 : FifthStrict.CornerKernel.rawCheck f16161 t16161 c16161.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16161 : StrictCut c16161 := physical c16161 f16161 t16161 check16161
theorem check16181 : FifthStrict.CornerKernel.rawCheck f16181 t16181 c16181.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16181 : StrictCut c16181 := physical c16181 f16181 t16181 check16181
theorem check16222 : FifthStrict.CornerKernel.rawCheck f16222 t16222 c16222.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16222 : StrictCut c16222 := physical c16222 f16222 t16222 check16222
theorem check16232 : FifthStrict.CornerKernel.rawCheck f16232 t16232 c16232.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16232 : StrictCut c16232 := physical c16232 f16232 t16232 check16232
theorem check16233 : FifthStrict.CornerKernel.rawCheck f16233 t16233 c16233.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16233 : StrictCut c16233 := physical c16233 f16233 t16233 check16233
theorem check16234 : FifthStrict.CornerKernel.rawCheck f16234 t16234 c16234.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16234 : StrictCut c16234 := physical c16234 f16234 t16234 check16234
theorem check16241 : FifthStrict.CornerKernel.rawCheck f16241 t16241 c16241.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16241 : StrictCut c16241 := physical c16241 f16241 t16241 check16241
theorem check16272 : FifthStrict.CornerKernel.rawCheck f16272 t16272 c16272.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16272 : StrictCut c16272 := physical c16272 f16272 t16272 check16272
theorem check16274 : FifthStrict.CornerKernel.rawCheck f16274 t16274 c16274.box = true := check_of_batch batchCheckOK 8 rfl
theorem area16274 : StrictCut c16274 := physical c16274 f16274 t16274 check16274
theorem check16275 : FifthStrict.CornerKernel.rawCheck f16275 t16275 c16275.box = true := check_of_batch batchCheckOK 9 rfl
theorem area16275 : StrictCut c16275 := physical c16275 f16275 t16275 check16275
theorem check16287 : FifthStrict.CornerKernel.rawCheck f16287 t16287 c16287.box = true := check_of_batch batchCheckOK 10 rfl
theorem area16287 : StrictCut c16287 := physical c16287 f16287 t16287 check16287
theorem check16289 : FifthStrict.CornerKernel.rawCheck f16289 t16289 c16289.box = true := check_of_batch batchCheckOK 11 rfl
theorem area16289 : StrictCut c16289 := physical c16289 f16289 t16289 check16289
theorem check16293 : FifthStrict.CornerKernel.rawCheck f16293 t16293 c16293.box = true := check_of_batch batchCheckOK 12 rfl
theorem area16293 : StrictCut c16293 := physical c16293 f16293 t16293 check16293
theorem check16296 : FifthStrict.CornerKernel.rawCheck f16296 t16296 c16296.box = true := check_of_batch batchCheckOK 13 rfl
theorem area16296 : StrictCut c16296 := physical c16296 f16296 t16296 check16296
theorem check16299 : FifthStrict.CornerKernel.rawCheck f16299 t16299 c16299.box = true := check_of_batch batchCheckOK 14 rfl
theorem area16299 : StrictCut c16299 := physical c16299 f16299 t16299 check16299
theorem check16301 : FifthStrict.CornerKernel.rawCheck f16301 t16301 c16301.box = true := check_of_batch batchCheckOK 15 rfl
theorem area16301 : StrictCut c16301 := physical c16301 f16301 t16301 check16301
theorem check16305 : FifthStrict.CornerKernel.rawCheck f16305 t16305 c16305.box = true := check_of_batch batchCheckOK 16 rfl
theorem area16305 : StrictCut c16305 := physical c16305 f16305 t16305 check16305
theorem check16310 : FifthStrict.CornerKernel.rawCheck f16310 t16310 c16310.box = true := check_of_batch batchCheckOK 17 rfl
theorem area16310 : StrictCut c16310 := physical c16310 f16310 t16310 check16310
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16161
  · exact area16181
  · exact area16222
  · exact area16232
  · exact area16233
  · exact area16234
  · exact area16241
  · exact area16272
  · exact area16274
  · exact area16275
  · exact area16287
  · exact area16289
  · exact area16293
  · exact area16296
  · exact area16299
  · exact area16301
  · exact area16305
  · exact area16310
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0284
