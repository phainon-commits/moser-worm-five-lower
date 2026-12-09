import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0402
def c35235 : Cut := ⟨35235,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-8341792409797002),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4439986282633889,-4305441243766195)]⟩
def f35235 : AnnotatedLeaf := [⟨⟨13081530897725280,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨18003025010896631,[0, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨40973038129306024,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t35235 : CornerProof.Search := .done
def c35238 : Cut := ⟨35238,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-12656698058252108,-11839963420357035),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]⟩
def f35238 : AnnotatedLeaf := [⟨⟨2472389726313556,[0, 9, 6, 2, 1, 8]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2661000983110991,[9, 6, 2, 7, 3, 1, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨66924203328503387,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t35238 : CornerProof.Search := .done
def c35241 : Cut := ⟨35241,[(71921417145622478,72216177051956996),(344869090411386463,345753370130390018),(7074237752028440,7958517471031995),(2719696793371278,3059658892542687),(-8610882487532389,-8072702332061615),(-1699810495857050,-1359848396685640),(-9687242798473938,-9418152720738551),(679924198342819,1359848396685639),(-2690900777353873,-2152720621883098)]⟩
def f35241 : AnnotatedLeaf := [⟨⟨19931611999734228,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨6003629696159851,[6, 2, 7, 10, 1, 11, 3, 4, 5, 12, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨46122352342033855,[0, 9, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t35241 : CornerProof.Search := .done
def c35247 : Cut := ⟨35247,[(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f35247 : AnnotatedLeaf := [⟨⟨13180534645226473,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24324681546861224,[0, 6, 2, 10, 1, 11, 3, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨34552377845840238,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t35247 : CornerProof.Search := .done
def c35252 : Cut := ⟨35252,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,7958517471031995),(2719696793371278,3059658892542687),(-10225422953944712,-9687242798473938),(-1699810495857050,-1359848396685640),(-11301783264886261,-10763603109415486),(0,679924198342819),(-3229080932824647,-2152720621883098)]⟩
def f35252 : AnnotatedLeaf := [⟨⟨9504956469050775,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7718724517439469,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨54833913051437690,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t35252 : CornerProof.Search := .done
def c35253 : Cut := ⟨35253,[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(2719696793371278,3059658892542687),(-10225422953944712,-9687242798473938),(-1529829446271345,-1359848396685640),(-11839963420357035,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f35253 : AnnotatedLeaf := [⟨⟨9504956469050775,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7718724517439469,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨54833913051437690,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t35253 : CornerProof.Search := .done
def c35255 : Cut := ⟨35255,[(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(11558711371827932,11728692421413637),(-10763603109415486,-10225422953944712),(4589488338814031,4759469388399736),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f35255 : AnnotatedLeaf := [⟨⟨27394939616090932,[0, 9, 6, 2, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9523323301252696,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35139331120584306,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t35255 : CornerProof.Search := .done
def c35256 : Cut := ⟨35256,[(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(10538825074313703,10878787173485113),(-11032693187150874,-10763603109415486),(11558711371827932,11898673470999342),(-12666541846173629,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f35256 : AnnotatedLeaf := [⟨⟨26711546573868275,[0, 9, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29490219196088944,[0, 9, 2, 7, 1, 8, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨15855828267970716,[0, 9, 2, 7, 10, 11, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t35256 : CornerProof.Search := .done
def c35257 : Cut := ⟨35257,[(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f35257 : AnnotatedLeaf := [⟨⟨26319405779433593,[0, 9, 6, 2, 7, 10, 11, 5, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨64087087324523,[0, 9, 2, 7, 1, 3, 5, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨45674101171169819,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t35257 : CornerProof.Search := .done
def c35265 : Cut := ⟨35265,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(6189958033024885,7074237752028440),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(4079545190056917,4759469388399736),(-3229080932824647,-2152720621883098)]⟩
def f35265 : AnnotatedLeaf := [⟨⟨16627291553634128,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨918915909120556,[0, 6, 2, 7, 10, 11, 3, 5, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨54511386575173251,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t35265 : CornerProof.Search := .done
def c35268 : Cut := ⟨35268,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-11301783264886261,-10763603109415486),(-3399620991714099,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f35268 : AnnotatedLeaf := [⟨⟨15891731813035413,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38685805074616535,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17480057150275986,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩]
def t35268 : CornerProof.Search := .done
def c35269 : Cut := ⟨35269,[(74279496396298625,74869016208967662),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-9687242798473938,-9418152720738551),(-2719696793371279,-1359848396685640),(-11032693187150874,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f35269 : AnnotatedLeaf := [⟨⟨570744999829146,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20862589053060041,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨50624259985038747,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t35269 : CornerProof.Search := .done
def c35270 : Cut := ⟨35270,[(74279496396298625,74869016208967662),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-9149062643003164,-8610882487532389),(12238635570170752,13598483966856391),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f35270 : AnnotatedLeaf := [⟨⟨27470542731985902,[0, 9, 2, 7, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨36220349018231684,[0, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8366702287710348,[0, 6, 2, 7, 10, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t35270 : CornerProof.Search := .done
def c35274 : Cut := ⟨35274,[(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-5919981710178518,-5381801554707744)]⟩
def f35274 : AnnotatedLeaf := [⟨⟨12412291321766703,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨5387900803085389,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨54257401913075842,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t35274 : CornerProof.Search := .done
def c35289 : Cut := ⟨35289,[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12379212189947391,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f35289 : AnnotatedLeaf := [⟨⟨48826346704800359,[11, 6, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨291643023805348,[11, 2, 12, 1, 8, 10]⟩,.terminal⟩,⟨⟨22939604309322228,[2, 1, 8, 4, 0, 5]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t35289 : CornerProof.Search := .done
def c35304 : Cut := ⟨35304,[(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,7958517471031995),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,538180155470774)]⟩
def f35304 : AnnotatedLeaf := [⟨⟨11079938757488156,[2, 7, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32768279735761177,[2, 7, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28209375544678601,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t35304 : CornerProof.Search := .done
def c35310 : Cut := ⟨35310,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4320469575578744),(0,2719696793371278),(0,538180155470774)]⟩
def f35310 : AnnotatedLeaf := [⟨⟨20684279582251833,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13744612155879290,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37628702299796811,[0, 6, 2, 7, 1, 3, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t35310 : CornerProof.Search := .done
def c35312 : Cut := ⟨35312,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-12206214877029253,-10763603109415486),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]⟩
def f35312 : AnnotatedLeaf := [⟨⟨23833917089707257,[0, 6, 2, 7, 10, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2624060945757823,[0, 6, 2, 10, 3, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨45599616002462854,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t35312 : CornerProof.Search := .done
def cuts : List Cut := [c35235,c35238,c35241,c35247,c35252,c35253,c35255,c35256,c35257,c35265,c35268,c35269,c35270,c35274,c35289,c35304,c35310,c35312]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f35235,t35235,c35235.box),(f35238,t35238,c35238.box),(f35241,t35241,c35241.box),(f35247,t35247,c35247.box),(f35252,t35252,c35252.box),(f35253,t35253,c35253.box),(f35255,t35255,c35255.box),(f35256,t35256,c35256.box),(f35257,t35257,c35257.box),(f35265,t35265,c35265.box),(f35268,t35268,c35268.box),(f35269,t35269,c35269.box),(f35270,t35270,c35270.box),(f35274,t35274,c35274.box),(f35289,t35289,c35289.box),(f35304,t35304,c35304.box),(f35310,t35310,c35310.box),(f35312,t35312,c35312.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check35235 : FifthStrict.CornerKernel.rawCheck f35235 t35235 c35235.box = true := check_of_batch batchCheckOK 0 rfl
theorem area35235 : StrictCut c35235 := physical c35235 f35235 t35235 check35235
theorem check35238 : FifthStrict.CornerKernel.rawCheck f35238 t35238 c35238.box = true := check_of_batch batchCheckOK 1 rfl
theorem area35238 : StrictCut c35238 := physical c35238 f35238 t35238 check35238
theorem check35241 : FifthStrict.CornerKernel.rawCheck f35241 t35241 c35241.box = true := check_of_batch batchCheckOK 2 rfl
theorem area35241 : StrictCut c35241 := physical c35241 f35241 t35241 check35241
theorem check35247 : FifthStrict.CornerKernel.rawCheck f35247 t35247 c35247.box = true := check_of_batch batchCheckOK 3 rfl
theorem area35247 : StrictCut c35247 := physical c35247 f35247 t35247 check35247
theorem check35252 : FifthStrict.CornerKernel.rawCheck f35252 t35252 c35252.box = true := check_of_batch batchCheckOK 4 rfl
theorem area35252 : StrictCut c35252 := physical c35252 f35252 t35252 check35252
theorem check35253 : FifthStrict.CornerKernel.rawCheck f35253 t35253 c35253.box = true := check_of_batch batchCheckOK 5 rfl
theorem area35253 : StrictCut c35253 := physical c35253 f35253 t35253 check35253
theorem check35255 : FifthStrict.CornerKernel.rawCheck f35255 t35255 c35255.box = true := check_of_batch batchCheckOK 6 rfl
theorem area35255 : StrictCut c35255 := physical c35255 f35255 t35255 check35255
theorem check35256 : FifthStrict.CornerKernel.rawCheck f35256 t35256 c35256.box = true := check_of_batch batchCheckOK 7 rfl
theorem area35256 : StrictCut c35256 := physical c35256 f35256 t35256 check35256
theorem check35257 : FifthStrict.CornerKernel.rawCheck f35257 t35257 c35257.box = true := check_of_batch batchCheckOK 8 rfl
theorem area35257 : StrictCut c35257 := physical c35257 f35257 t35257 check35257
theorem check35265 : FifthStrict.CornerKernel.rawCheck f35265 t35265 c35265.box = true := check_of_batch batchCheckOK 9 rfl
theorem area35265 : StrictCut c35265 := physical c35265 f35265 t35265 check35265
theorem check35268 : FifthStrict.CornerKernel.rawCheck f35268 t35268 c35268.box = true := check_of_batch batchCheckOK 10 rfl
theorem area35268 : StrictCut c35268 := physical c35268 f35268 t35268 check35268
theorem check35269 : FifthStrict.CornerKernel.rawCheck f35269 t35269 c35269.box = true := check_of_batch batchCheckOK 11 rfl
theorem area35269 : StrictCut c35269 := physical c35269 f35269 t35269 check35269
theorem check35270 : FifthStrict.CornerKernel.rawCheck f35270 t35270 c35270.box = true := check_of_batch batchCheckOK 12 rfl
theorem area35270 : StrictCut c35270 := physical c35270 f35270 t35270 check35270
theorem check35274 : FifthStrict.CornerKernel.rawCheck f35274 t35274 c35274.box = true := check_of_batch batchCheckOK 13 rfl
theorem area35274 : StrictCut c35274 := physical c35274 f35274 t35274 check35274
theorem check35289 : FifthStrict.CornerKernel.rawCheck f35289 t35289 c35289.box = true := check_of_batch batchCheckOK 14 rfl
theorem area35289 : StrictCut c35289 := physical c35289 f35289 t35289 check35289
theorem check35304 : FifthStrict.CornerKernel.rawCheck f35304 t35304 c35304.box = true := check_of_batch batchCheckOK 15 rfl
theorem area35304 : StrictCut c35304 := physical c35304 f35304 t35304 check35304
theorem check35310 : FifthStrict.CornerKernel.rawCheck f35310 t35310 c35310.box = true := check_of_batch batchCheckOK 16 rfl
theorem area35310 : StrictCut c35310 := physical c35310 f35310 t35310 check35310
theorem check35312 : FifthStrict.CornerKernel.rawCheck f35312 t35312 c35312.box = true := check_of_batch batchCheckOK 17 rfl
theorem area35312 : StrictCut c35312 := physical c35312 f35312 t35312 check35312
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area35235
  · exact area35238
  · exact area35241
  · exact area35247
  · exact area35252
  · exact area35253
  · exact area35255
  · exact area35256
  · exact area35257
  · exact area35265
  · exact area35268
  · exact area35269
  · exact area35270
  · exact area35274
  · exact area35289
  · exact area35304
  · exact area35310
  · exact area35312
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0402
