import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0351
def c30356 : Cut := ⟨30356,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f30356 : AnnotatedLeaf := [⟨⟨13892648934395473,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7801699845780460,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨50363245257752002,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t30356 : CornerProof.Search := .done
def c30370 : Cut := ⟨30370,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-8072702332061615),(-679924198342820,0),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f30370 : AnnotatedLeaf := [⟨⟨14458932776520137,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25721923763598484,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31876737497809313,[0, 9, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t30370 : CornerProof.Search := .done
def c30379 : Cut := ⟨30379,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-4305441243766195),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]⟩
def f30379 : AnnotatedLeaf := [⟨⟨18433516172941633,[0, 6, 2, 7, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28957762978167947,[0, 2, 7, 10, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24666314886818355,[0, 6, 2, 10, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t30379 : CornerProof.Search := .done
def c30385 : Cut := ⟨30385,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]⟩
def f30385 : AnnotatedLeaf := [⟨⟨18433516172941633,[0, 6, 2, 7, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28957762978167947,[0, 2, 7, 10, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24666314886818355,[0, 6, 2, 10, 11, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t30385 : CornerProof.Search := .done
def c30388 : Cut := ⟨30388,[(68384298269608258,69563337894946331),(339563412097365133,341331971535372243),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f30388 : AnnotatedLeaf := [⟨⟨5082409529297149,[2, 7, 10, 11, 5, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨19594796070226503,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨47380388438404282,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t30388 : CornerProof.Search := .done
def c30393 : Cut := ⟨30393,[(68384298269608258,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]⟩
def f30393 : AnnotatedLeaf := [⟨⟨23238430803496381,[0, 9, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13562956893301756,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨35256206341129798,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩]
def t30393 : CornerProof.Search := .done
def c30396 : Cut := ⟨30396,[(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(1768559438007110,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(13598483966856391,14278408165199210),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f30396 : AnnotatedLeaf := [⟨⟨23789547938198327,[0, 2, 7, 10, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25926679406151608,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22341366693577999,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t30396 : CornerProof.Search := .done
def c30398 : Cut := ⟨30398,[(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(14278408165199210,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f30398 : AnnotatedLeaf := [⟨⟨20960610223208933,[0, 9, 2, 7, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14385933101497758,[0, 2, 7, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨36711050713221244,[0, 9, 6, 2, 7, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩]
def t30398 : CornerProof.Search := .done
def c30400 : Cut := ⟨30400,[(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(0,7074237752028440),(19037877553598947,21757574346970226),(-11642253234987649,-8610882487532389),(10878787173485113,21757574346970226),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-6458161865649292,-5381801554707744)]⟩
def f30400 : AnnotatedLeaf := [⟨⟨10949596369706334,[0, 2, 7, 10, 11, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28465798185612497,[0, 9, 6, 2, 7, 10, 11, 1, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨32642199482609104,[0, 6, 2, 7, 11, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t30400 : CornerProof.Search := .done
def c30403 : Cut := ⟨30403,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-11867268925041767,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-6458161865649292,-4305441243766195)]⟩
def f30403 : AnnotatedLeaf := [⟨⟨10949596369706334,[0, 2, 7, 10, 11, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28465798185612497,[0, 9, 6, 2, 7, 10, 11, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨32642199482609104,[0, 6, 2, 7, 11, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t30403 : CornerProof.Search := .done
def c30410 : Cut := ⟨30410,[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-8610882487532389,-5799903494321833),(5439393586742556,8159090380113834),(0,1833633742812464)]⟩
def f30410 : AnnotatedLeaf := [⟨⟨35790344461119221,[0, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27794771568909488,[0, 2, 1, 11, 8]⟩,.terminal⟩,⟨⟨8472478007899226,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t30410 : CornerProof.Search := .done
def c30411 : Cut := ⟨30411,[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-8024048323991265,-7534522176590841),(10878787173485113,13598483966856391),(-8610882487532389,-5870018415624498),(5439393586742556,8159090380113834),(0,1591177232697406)]⟩
def f30411 : AnnotatedLeaf := [⟨⟨35790344461119221,[0, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27794771568909488,[0, 2, 1, 11, 8]⟩,.terminal⟩,⟨⟨8472478007899226,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t30411 : CornerProof.Search := .done
def c30412 : Cut := ⟨30412,[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-8024048323991265,-7534522176590841),(13598483966856391,16318180760227669),(-8610882487532389,-5828531976433101),(5439393586742556,8159090380113834),(0,1412639411373692)]⟩
def f30412 : AnnotatedLeaf := [⟨⟨38592586471052677,[0, 2, 7, 3, 11, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31603695205156133,[2, 7, 3, 11, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1861312361719124,[0, 9, 2, 7, 3, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t30412 : CornerProof.Search := .done
def c30414 : Cut := ⟨30414,[(71921417145622478,72510936958291515),(344426950551884685,344869090411386463),(0,1768559438007110),(16318180760227669,17678029156913308),(-9687242798473938,-9149062643003164),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f30414 : AnnotatedLeaf := [⟨⟨5717037621466186,[0, 6, 2, 7, 10, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨6468830208619388,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨59871726207842361,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t30414 : CornerProof.Search := .done
def c30415 : Cut := ⟨30415,[(71921417145622478,72510936958291515),(344426950551884685,344869090411386463),(0,1768559438007110),(16318180760227669,17678029156913308),(-9687242798473938,-9149062643003164),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f30415 : AnnotatedLeaf := [⟨⟨5717037621466186,[0, 6, 2, 7, 10, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨6468830208619388,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨59871726207842361,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t30415 : CornerProof.Search := .done
def c30416 : Cut := ⟨30416,[(71921417145622478,73100456770960552),(343984810692382908,344869090411386463),(0,3537118876014220),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f30416 : AnnotatedLeaf := [⟨⟨5717037621466186,[0, 6, 2, 7, 10, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨6468830208619388,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨59871726207842361,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t30416 : CornerProof.Search := .done
def c30424 : Cut := ⟨30424,[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,10611356628042660),(17678029156913308,19037877553598947),(-10763603109415486,-10225422953944712),(13598483966856391,14958332363542030),(-10763603109415486,-10225422953944712),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f30424 : AnnotatedLeaf := [⟨⟨17544374461677548,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨22322696548621405,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32190523027628982,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t30424 : CornerProof.Search := .done
def c30440 : Cut := ⟨30440,[(58951981266903670,61310060517579817),(17685594380071100,28296951008113761),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-2719696793371279,-2039772595028460),(-2152720621883098,0)]⟩
def f30440 : AnnotatedLeaf := [⟨⟨8484995492847524,[0, 2, 1, 11, 7, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨22102812512184292,[2, 10, 1, 4, 0, 5]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨41469786032896118,[2, 6, 10, 1, 11, 7, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t30440 : CornerProof.Search := .done
def cuts : List Cut := [c30356,c30370,c30379,c30385,c30388,c30393,c30396,c30398,c30400,c30403,c30410,c30411,c30412,c30414,c30415,c30416,c30424,c30440]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30356,t30356,c30356.box),(f30370,t30370,c30370.box),(f30379,t30379,c30379.box),(f30385,t30385,c30385.box),(f30388,t30388,c30388.box),(f30393,t30393,c30393.box),(f30396,t30396,c30396.box),(f30398,t30398,c30398.box),(f30400,t30400,c30400.box),(f30403,t30403,c30403.box),(f30410,t30410,c30410.box),(f30411,t30411,c30411.box),(f30412,t30412,c30412.box),(f30414,t30414,c30414.box),(f30415,t30415,c30415.box),(f30416,t30416,c30416.box),(f30424,t30424,c30424.box),(f30440,t30440,c30440.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30356 : FifthStrict.CornerKernel.rawCheck f30356 t30356 c30356.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30356 : StrictCut c30356 := physical c30356 f30356 t30356 check30356
theorem check30370 : FifthStrict.CornerKernel.rawCheck f30370 t30370 c30370.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30370 : StrictCut c30370 := physical c30370 f30370 t30370 check30370
theorem check30379 : FifthStrict.CornerKernel.rawCheck f30379 t30379 c30379.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30379 : StrictCut c30379 := physical c30379 f30379 t30379 check30379
theorem check30385 : FifthStrict.CornerKernel.rawCheck f30385 t30385 c30385.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30385 : StrictCut c30385 := physical c30385 f30385 t30385 check30385
theorem check30388 : FifthStrict.CornerKernel.rawCheck f30388 t30388 c30388.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30388 : StrictCut c30388 := physical c30388 f30388 t30388 check30388
theorem check30393 : FifthStrict.CornerKernel.rawCheck f30393 t30393 c30393.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30393 : StrictCut c30393 := physical c30393 f30393 t30393 check30393
theorem check30396 : FifthStrict.CornerKernel.rawCheck f30396 t30396 c30396.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30396 : StrictCut c30396 := physical c30396 f30396 t30396 check30396
theorem check30398 : FifthStrict.CornerKernel.rawCheck f30398 t30398 c30398.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30398 : StrictCut c30398 := physical c30398 f30398 t30398 check30398
theorem check30400 : FifthStrict.CornerKernel.rawCheck f30400 t30400 c30400.box = true := check_of_batch batchCheckOK 8 rfl
theorem area30400 : StrictCut c30400 := physical c30400 f30400 t30400 check30400
theorem check30403 : FifthStrict.CornerKernel.rawCheck f30403 t30403 c30403.box = true := check_of_batch batchCheckOK 9 rfl
theorem area30403 : StrictCut c30403 := physical c30403 f30403 t30403 check30403
theorem check30410 : FifthStrict.CornerKernel.rawCheck f30410 t30410 c30410.box = true := check_of_batch batchCheckOK 10 rfl
theorem area30410 : StrictCut c30410 := physical c30410 f30410 t30410 check30410
theorem check30411 : FifthStrict.CornerKernel.rawCheck f30411 t30411 c30411.box = true := check_of_batch batchCheckOK 11 rfl
theorem area30411 : StrictCut c30411 := physical c30411 f30411 t30411 check30411
theorem check30412 : FifthStrict.CornerKernel.rawCheck f30412 t30412 c30412.box = true := check_of_batch batchCheckOK 12 rfl
theorem area30412 : StrictCut c30412 := physical c30412 f30412 t30412 check30412
theorem check30414 : FifthStrict.CornerKernel.rawCheck f30414 t30414 c30414.box = true := check_of_batch batchCheckOK 13 rfl
theorem area30414 : StrictCut c30414 := physical c30414 f30414 t30414 check30414
theorem check30415 : FifthStrict.CornerKernel.rawCheck f30415 t30415 c30415.box = true := check_of_batch batchCheckOK 14 rfl
theorem area30415 : StrictCut c30415 := physical c30415 f30415 t30415 check30415
theorem check30416 : FifthStrict.CornerKernel.rawCheck f30416 t30416 c30416.box = true := check_of_batch batchCheckOK 15 rfl
theorem area30416 : StrictCut c30416 := physical c30416 f30416 t30416 check30416
theorem check30424 : FifthStrict.CornerKernel.rawCheck f30424 t30424 c30424.box = true := check_of_batch batchCheckOK 16 rfl
theorem area30424 : StrictCut c30424 := physical c30424 f30424 t30424 check30424
theorem check30440 : FifthStrict.CornerKernel.rawCheck f30440 t30440 c30440.box = true := check_of_batch batchCheckOK 17 rfl
theorem area30440 : StrictCut c30440 := physical c30440 f30440 t30440 check30440
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30356
  · exact area30370
  · exact area30379
  · exact area30385
  · exact area30388
  · exact area30393
  · exact area30396
  · exact area30398
  · exact area30400
  · exact area30403
  · exact area30410
  · exact area30411
  · exact area30412
  · exact area30414
  · exact area30415
  · exact area30416
  · exact area30424
  · exact area30440
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0351
