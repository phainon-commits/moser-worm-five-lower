import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0385
def c33896 : Cut := ⟨33896,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f33896 : AnnotatedLeaf := [⟨⟨23973056196511636,[0, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24883571847492033,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23200965993924266,[0, 9, 2, 7, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩]
def t33896 : CornerProof.Search := .done
def c33914 : Cut := ⟨33914,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195)]⟩
def f33914 : AnnotatedLeaf := [⟨⟨7254649472541211,[0, 9, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27895342208793036,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨36907602356593688,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33914 : CornerProof.Search := .done
def c33915 : Cut := ⟨33915,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-4305441243766195)]⟩
def f33915 : AnnotatedLeaf := [⟨⟨7254649472541211,[0, 9, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27895342208793036,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨36907602356593688,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33915 : CornerProof.Search := .done
def c33918 : Cut := ⟨33918,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33918 : AnnotatedLeaf := [⟨⟨6994866930112515,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15342969855764981,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨49719757252050438,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t33918 : CornerProof.Search := .done
def c33929 : Cut := ⟨33929,[(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f33929 : AnnotatedLeaf := [⟨⟨35306768037200913,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18583146288977181,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18167679711749840,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t33929 : CornerProof.Search := .done
def c33930 : Cut := ⟨33930,[(70742377520284405,73100456770960552),(343100530973379353,350174768725407793),(1768559438007110,3537118876014220),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-6458161865649292,-4305441243766195)]⟩
def f33930 : AnnotatedLeaf := [⟨⟨31827059046924526,[2, 7, 10, 1, 5, 0, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3982563919076383,[2, 7, 10, 1, 8, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨36247971071927025,[0, 6, 2, 7, 10, 11, 1, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t33930 : CornerProof.Search := .done
def c33936 : Cut := ⟨33936,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f33936 : AnnotatedLeaf := [⟨⟨62656483514640108,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1272799688582481,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8128310834705345,[0, 6, 2, 1, 12]⟩,.terminal⟩]
def t33936 : CornerProof.Search := .done
def c33942 : Cut := ⟨33942,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-6458161865649292,-5381801554707744)]⟩
def f33942 : AnnotatedLeaf := [⟨⟨7254649472541211,[0, 9, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27895342208793036,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36907602356593688,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33942 : CornerProof.Search := .done
def c33943 : Cut := ⟨33943,[(70742377520284405,75458536021636699),(343100530973379353,353711887601422013),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744)]⟩
def f33943 : AnnotatedLeaf := [⟨⟨7254649472541211,[0, 9, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27895342208793036,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36907602356593688,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33943 : CornerProof.Search := .done
def c33947 : Cut := ⟨33947,[(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(3537118876014220,10611356628042660),(10198862975142293,10878787173485113),(-11301783264886261,-10763603109415486),(10878787173485113,11558711371827932),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f33947 : AnnotatedLeaf := [⟨⟨46734279842122747,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15484256422986878,[0, 9, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9839057772818309,[0, 6, 2, 7, 10, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t33947 : CornerProof.Search := .done
def c33959 : Cut := ⟨33959,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-4305441243766195),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]⟩
def f33959 : AnnotatedLeaf := [⟨⟨3241404658143980,[0, 6, 2, 7, 10, 11, 1, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21770362790242470,[0, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨47045826589541484,[0, 6, 2, 7, 10, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t33959 : CornerProof.Search := .done
def c33962 : Cut := ⟨33962,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647)]⟩
def f33962 : AnnotatedLeaf := [⟨⟨20669442779524236,[0, 2, 7, 10, 11, 1, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14249756210326684,[0, 9, 2, 7, 10, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37138395048077015,[0, 6, 2, 7, 10, 3, 1, 4]⟩,(.rotate 7 .terminal)⟩]
def t33962 : CornerProof.Search := .done
def c33963 : Cut := ⟨33963,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]⟩
def f33963 : AnnotatedLeaf := [⟨⟨3241404658143980,[0, 6, 2, 7, 10, 11, 1, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21770362790242470,[0, 6, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨47045826589541484,[0, 6, 2, 7, 10, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩]
def t33963 : CornerProof.Search := .done
def c33965 : Cut := ⟨33965,[(64847179393594037,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-12916323731298583,-11839963420357035),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,6119317785085375),(-3229080932824647,-2690900777353873)]⟩
def f33965 : AnnotatedLeaf := [⟨⟨3241404658143980,[0, 6, 2, 7, 10, 11, 1, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21770362790242470,[0, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨47045826589541484,[0, 6, 2, 7, 10, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩]
def t33965 : CornerProof.Search := .done
def c33971 : Cut := ⟨33971,[(66026219018932111,68384298269608258),(343100530973379353,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-1076360310941549,0)]⟩
def f33971 : AnnotatedLeaf := [⟨⟨23474460808268003,[0, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14008262894071131,[0, 6, 2, 7, 10, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨34574870335588801,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t33971 : CornerProof.Search := .done
def c33973 : Cut := ⟨33973,[(66026219018932111,68384298269608258),(346637649849393573,360786125353450453),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]⟩
def f33973 : AnnotatedLeaf := [⟨⟨43108912982739746,[0, 9, 6, 2, 7, 3, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨11319561890948049,[0, 2, 7, 10, 11, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17629119164240139,[0, 6, 2, 10, 11, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t33973 : CornerProof.Search := .done
def c33988 : Cut := ⟨33988,[(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(15638256561884849,16318180760227669),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f33988 : AnnotatedLeaf := [⟨⟨24704401720780636,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2854151724217627,[0, 2, 7, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨44499040592929672,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t33988 : CornerProof.Search := .done
def c33990 : Cut := ⟨33990,[(68384298269608258,70742377520284405),(341774111394874020,342216251254375798),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8745427526400083,-8610882487532389),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f33990 : AnnotatedLeaf := [⟨⟨22601902886643274,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28053978471273394,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21401712680011267,[0, 9, 6, 2, 7, 10, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t33990 : CornerProof.Search := .done
def cuts : List Cut := [c33896,c33914,c33915,c33918,c33929,c33930,c33936,c33942,c33943,c33947,c33959,c33962,c33963,c33965,c33971,c33973,c33988,c33990]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33896,t33896,c33896.box),(f33914,t33914,c33914.box),(f33915,t33915,c33915.box),(f33918,t33918,c33918.box),(f33929,t33929,c33929.box),(f33930,t33930,c33930.box),(f33936,t33936,c33936.box),(f33942,t33942,c33942.box),(f33943,t33943,c33943.box),(f33947,t33947,c33947.box),(f33959,t33959,c33959.box),(f33962,t33962,c33962.box),(f33963,t33963,c33963.box),(f33965,t33965,c33965.box),(f33971,t33971,c33971.box),(f33973,t33973,c33973.box),(f33988,t33988,c33988.box),(f33990,t33990,c33990.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33896 : FifthStrict.CornerKernel.rawCheck f33896 t33896 c33896.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33896 : StrictCut c33896 := physical c33896 f33896 t33896 check33896
theorem check33914 : FifthStrict.CornerKernel.rawCheck f33914 t33914 c33914.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33914 : StrictCut c33914 := physical c33914 f33914 t33914 check33914
theorem check33915 : FifthStrict.CornerKernel.rawCheck f33915 t33915 c33915.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33915 : StrictCut c33915 := physical c33915 f33915 t33915 check33915
theorem check33918 : FifthStrict.CornerKernel.rawCheck f33918 t33918 c33918.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33918 : StrictCut c33918 := physical c33918 f33918 t33918 check33918
theorem check33929 : FifthStrict.CornerKernel.rawCheck f33929 t33929 c33929.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33929 : StrictCut c33929 := physical c33929 f33929 t33929 check33929
theorem check33930 : FifthStrict.CornerKernel.rawCheck f33930 t33930 c33930.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33930 : StrictCut c33930 := physical c33930 f33930 t33930 check33930
theorem check33936 : FifthStrict.CornerKernel.rawCheck f33936 t33936 c33936.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33936 : StrictCut c33936 := physical c33936 f33936 t33936 check33936
theorem check33942 : FifthStrict.CornerKernel.rawCheck f33942 t33942 c33942.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33942 : StrictCut c33942 := physical c33942 f33942 t33942 check33942
theorem check33943 : FifthStrict.CornerKernel.rawCheck f33943 t33943 c33943.box = true := check_of_batch batchCheckOK 8 rfl
theorem area33943 : StrictCut c33943 := physical c33943 f33943 t33943 check33943
theorem check33947 : FifthStrict.CornerKernel.rawCheck f33947 t33947 c33947.box = true := check_of_batch batchCheckOK 9 rfl
theorem area33947 : StrictCut c33947 := physical c33947 f33947 t33947 check33947
theorem check33959 : FifthStrict.CornerKernel.rawCheck f33959 t33959 c33959.box = true := check_of_batch batchCheckOK 10 rfl
theorem area33959 : StrictCut c33959 := physical c33959 f33959 t33959 check33959
theorem check33962 : FifthStrict.CornerKernel.rawCheck f33962 t33962 c33962.box = true := check_of_batch batchCheckOK 11 rfl
theorem area33962 : StrictCut c33962 := physical c33962 f33962 t33962 check33962
theorem check33963 : FifthStrict.CornerKernel.rawCheck f33963 t33963 c33963.box = true := check_of_batch batchCheckOK 12 rfl
theorem area33963 : StrictCut c33963 := physical c33963 f33963 t33963 check33963
theorem check33965 : FifthStrict.CornerKernel.rawCheck f33965 t33965 c33965.box = true := check_of_batch batchCheckOK 13 rfl
theorem area33965 : StrictCut c33965 := physical c33965 f33965 t33965 check33965
theorem check33971 : FifthStrict.CornerKernel.rawCheck f33971 t33971 c33971.box = true := check_of_batch batchCheckOK 14 rfl
theorem area33971 : StrictCut c33971 := physical c33971 f33971 t33971 check33971
theorem check33973 : FifthStrict.CornerKernel.rawCheck f33973 t33973 c33973.box = true := check_of_batch batchCheckOK 15 rfl
theorem area33973 : StrictCut c33973 := physical c33973 f33973 t33973 check33973
theorem check33988 : FifthStrict.CornerKernel.rawCheck f33988 t33988 c33988.box = true := check_of_batch batchCheckOK 16 rfl
theorem area33988 : StrictCut c33988 := physical c33988 f33988 t33988 check33988
theorem check33990 : FifthStrict.CornerKernel.rawCheck f33990 t33990 c33990.box = true := check_of_batch batchCheckOK 17 rfl
theorem area33990 : StrictCut c33990 := physical c33990 f33990 t33990 check33990
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33896
  · exact area33914
  · exact area33915
  · exact area33918
  · exact area33929
  · exact area33930
  · exact area33936
  · exact area33942
  · exact area33943
  · exact area33947
  · exact area33959
  · exact area33962
  · exact area33963
  · exact area33965
  · exact area33971
  · exact area33973
  · exact area33988
  · exact area33990
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0385
