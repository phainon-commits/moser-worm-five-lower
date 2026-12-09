import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0329
def c26963 : Cut := ⟨26963,[(65436699206263074,66026219018932111),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5392422123492992),(9518938776799473,10198862975142293),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]⟩
def f26963 : AnnotatedLeaf := [⟨⟨38560320233363998,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨7243020529784994,[7, 1, 3, 4, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨26254253274778943,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t26963 : CornerProof.Search := .done
def c26964 : Cut := ⟨26964,[(65436699206263074,66026219018932111),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5392422123492992),(10198862975142293,10878787173485113),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]⟩
def f26964 : AnnotatedLeaf := [⟨⟨38560320233363998,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨7243020529784994,[7, 1, 3, 4, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨26254253274778943,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t26964 : CornerProof.Search := .done
def c26976 : Cut := ⟨26976,[(66026219018932111,70742377520284405),(339563412097365133,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f26976 : AnnotatedLeaf := [⟨⟨34876291828259180,[4, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19681829302293910,[4, 0, 9, 2, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17499472907374844,[4, 9, 2, 1, 11, 3]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t26976 : CornerProof.Search := .done
def c26978 : Cut := ⟨26978,[(66026219018932111,75458536021636699),(318340698841279812,321877817717294032),(198078657056796327,205152894808824767),(19037877553598947,21757574346970226),(-9687242798473938,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
def f26978 : AnnotatedLeaf := [⟨⟨5852976506404152,[0, 6, 7, 9, 3, 10]⟩,.terminal⟩,⟨⟨4809282208683005,[0, 6, 7, 9, 3, 1, 4, 10]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩,⟨⟨61395335322840777,[0, 11, 6, 2, 9, 3, 5, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t26978 : CornerProof.Search := .done
def c26979 : Cut := ⟨26979,[(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(205152894808824767,212227132560853208),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f26979 : AnnotatedLeaf := [⟨⟨8814784654015047,[0, 2, 8, 1, 5, 10]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1353633176998288,[0, 6, 2, 3, 5, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨61889176206914599,[0, 6, 7, 1, 5, 10]⟩,(.rotate 1 .terminal)⟩]
def t26979 : CornerProof.Search := .done
def c26999 : Cut := ⟨26999,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f26999 : AnnotatedLeaf := [⟨⟨30427650923025673,[0, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨37860869489886412,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3769073625015849,[2, 7, 10, 1, 5, 4, 0, 6]⟩,(.cut 3 7 true (.side 5 true) .terminal .terminal)⟩]
def t26999 : CornerProof.Search := .done
def c27003 : Cut := ⟨27003,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f27003 : AnnotatedLeaf := [⟨⟨3408349781848224,[0, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26135042298201548,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42514201957878162,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t27003 : CornerProof.Search := .done
def c27017 : Cut := ⟨27017,[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f27017 : AnnotatedLeaf := [⟨⟨24089028138314474,[0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14425247868920039,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨33543318030693421,[2, 7, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t27017 : CornerProof.Search := .done
def c27018 : Cut := ⟨27018,[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-12638222491140783,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f27018 : AnnotatedLeaf := [⟨⟨20549990075091405,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12145560313044672,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39362043649791858,[0, 9, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t27018 : CornerProof.Search := .done
def c27021 : Cut := ⟨27021,[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f27021 : AnnotatedLeaf := [⟨⟨23421343624880539,[4, 0, 9, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4014210677629119,[4, 0, 9, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨44622039735418277,[4, 0, 9, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t27021 : CornerProof.Search := .done
def c27023 : Cut := ⟨27023,[(63668139768255964,66026219018932111),(339563412097365133,350174768725407793),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-14958332363542032,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f27023 : AnnotatedLeaf := [⟨⟨25822496179099387,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨30534059206298551,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15701038652529996,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27023 : CornerProof.Search := .done
def c27027 : Cut := ⟨27027,[(64847179393594037,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f27027 : AnnotatedLeaf := [⟨⟨3408349781848224,[0, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26135042298201548,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨42514201957878162,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t27027 : CornerProof.Search := .done
def c27029 : Cut := ⟨27029,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6617944536396813),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f27029 : AnnotatedLeaf := [⟨⟨21733685431373117,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13725253004824620,[4, 0, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36598655601730198,[2, 7, 10, 1, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t27029 : CornerProof.Search := .done
def c27032 : Cut := ⟨27032,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-6617944536396813),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2171436140782568)]⟩
def f27032 : AnnotatedLeaf := [⟨⟨21733685431373117,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13725253004824620,[4, 0, 6, 2, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36598655601730198,[2, 7, 10, 1, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t27032 : CornerProof.Search := .done
def c27033 : Cut := ⟨27033,[(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7119690210594190),(-18697915454427540,-18357953355256130),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f27033 : AnnotatedLeaf := [⟨⟨21733685431373117,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13725253004824620,[4, 0, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36598655601730198,[2, 7, 10, 1, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t27033 : CornerProof.Search := .done
def c27061 : Cut := ⟨27061,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-14958332363542032,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f27061 : AnnotatedLeaf := [⟨⟨49250515821774849,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3034699375954247,[2, 7, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19772378840198839,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t27061 : CornerProof.Search := .done
def c27081 : Cut := ⟨27081,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-18357953355256130,-17678029156913310),(-9149062643003164,-8610882487532389),(-16318180760227671,-15638256561884852),(-11301783264886261,-10763603109415486),(-4079545190056918,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f27081 : AnnotatedLeaf := [⟨⟨63765599702913818,[4, 0, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2365355950225014,[6, 2, 10, 1, 3, 4, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨5926638384789102,[4, 0, 9, 6, 2, 7, 1, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩]
def t27081 : CornerProof.Search := .done
def c27094 : Cut := ⟨27094,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8476337448664696),(-13598483966856393,-12238635570170754),(-10494513031680099,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f27094 : AnnotatedLeaf := [⟨⟨13859636238230518,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11872138853605086,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46325818946092330,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t27094 : CornerProof.Search := .done
def cuts : List Cut := [c26963,c26964,c26976,c26978,c26979,c26999,c27003,c27017,c27018,c27021,c27023,c27027,c27029,c27032,c27033,c27061,c27081,c27094]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26963,t26963,c26963.box),(f26964,t26964,c26964.box),(f26976,t26976,c26976.box),(f26978,t26978,c26978.box),(f26979,t26979,c26979.box),(f26999,t26999,c26999.box),(f27003,t27003,c27003.box),(f27017,t27017,c27017.box),(f27018,t27018,c27018.box),(f27021,t27021,c27021.box),(f27023,t27023,c27023.box),(f27027,t27027,c27027.box),(f27029,t27029,c27029.box),(f27032,t27032,c27032.box),(f27033,t27033,c27033.box),(f27061,t27061,c27061.box),(f27081,t27081,c27081.box),(f27094,t27094,c27094.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26963 : FifthStrict.CornerKernel.rawCheck f26963 t26963 c26963.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26963 : StrictCut c26963 := physical c26963 f26963 t26963 check26963
theorem check26964 : FifthStrict.CornerKernel.rawCheck f26964 t26964 c26964.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26964 : StrictCut c26964 := physical c26964 f26964 t26964 check26964
theorem check26976 : FifthStrict.CornerKernel.rawCheck f26976 t26976 c26976.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26976 : StrictCut c26976 := physical c26976 f26976 t26976 check26976
theorem check26978 : FifthStrict.CornerKernel.rawCheck f26978 t26978 c26978.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26978 : StrictCut c26978 := physical c26978 f26978 t26978 check26978
theorem check26979 : FifthStrict.CornerKernel.rawCheck f26979 t26979 c26979.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26979 : StrictCut c26979 := physical c26979 f26979 t26979 check26979
theorem check26999 : FifthStrict.CornerKernel.rawCheck f26999 t26999 c26999.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26999 : StrictCut c26999 := physical c26999 f26999 t26999 check26999
theorem check27003 : FifthStrict.CornerKernel.rawCheck f27003 t27003 c27003.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27003 : StrictCut c27003 := physical c27003 f27003 t27003 check27003
theorem check27017 : FifthStrict.CornerKernel.rawCheck f27017 t27017 c27017.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27017 : StrictCut c27017 := physical c27017 f27017 t27017 check27017
theorem check27018 : FifthStrict.CornerKernel.rawCheck f27018 t27018 c27018.box = true := check_of_batch batchCheckOK 8 rfl
theorem area27018 : StrictCut c27018 := physical c27018 f27018 t27018 check27018
theorem check27021 : FifthStrict.CornerKernel.rawCheck f27021 t27021 c27021.box = true := check_of_batch batchCheckOK 9 rfl
theorem area27021 : StrictCut c27021 := physical c27021 f27021 t27021 check27021
theorem check27023 : FifthStrict.CornerKernel.rawCheck f27023 t27023 c27023.box = true := check_of_batch batchCheckOK 10 rfl
theorem area27023 : StrictCut c27023 := physical c27023 f27023 t27023 check27023
theorem check27027 : FifthStrict.CornerKernel.rawCheck f27027 t27027 c27027.box = true := check_of_batch batchCheckOK 11 rfl
theorem area27027 : StrictCut c27027 := physical c27027 f27027 t27027 check27027
theorem check27029 : FifthStrict.CornerKernel.rawCheck f27029 t27029 c27029.box = true := check_of_batch batchCheckOK 12 rfl
theorem area27029 : StrictCut c27029 := physical c27029 f27029 t27029 check27029
theorem check27032 : FifthStrict.CornerKernel.rawCheck f27032 t27032 c27032.box = true := check_of_batch batchCheckOK 13 rfl
theorem area27032 : StrictCut c27032 := physical c27032 f27032 t27032 check27032
theorem check27033 : FifthStrict.CornerKernel.rawCheck f27033 t27033 c27033.box = true := check_of_batch batchCheckOK 14 rfl
theorem area27033 : StrictCut c27033 := physical c27033 f27033 t27033 check27033
theorem check27061 : FifthStrict.CornerKernel.rawCheck f27061 t27061 c27061.box = true := check_of_batch batchCheckOK 15 rfl
theorem area27061 : StrictCut c27061 := physical c27061 f27061 t27061 check27061
theorem check27081 : FifthStrict.CornerKernel.rawCheck f27081 t27081 c27081.box = true := check_of_batch batchCheckOK 16 rfl
theorem area27081 : StrictCut c27081 := physical c27081 f27081 t27081 check27081
theorem check27094 : FifthStrict.CornerKernel.rawCheck f27094 t27094 c27094.box = true := check_of_batch batchCheckOK 17 rfl
theorem area27094 : StrictCut c27094 := physical c27094 f27094 t27094 check27094
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26963
  · exact area26964
  · exact area26976
  · exact area26978
  · exact area26979
  · exact area26999
  · exact area27003
  · exact area27017
  · exact area27018
  · exact area27021
  · exact area27023
  · exact area27027
  · exact area27029
  · exact area27032
  · exact area27033
  · exact area27061
  · exact area27081
  · exact area27094
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0329
