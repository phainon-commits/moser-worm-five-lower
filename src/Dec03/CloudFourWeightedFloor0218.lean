import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0218
def c5897 : Cut := ⟨5897,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f5897 : AnnotatedLeaf := [⟨⟨10797768785283004,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9380085414384252,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨51879739838260678,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩]
def t5897 : CornerProof.Search := .done
def c5898 : Cut := ⟨5898,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-7534522176590841,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f5898 : AnnotatedLeaf := [⟨⟨9414820498774680,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨41443566621712292,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21199206917440963,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t5898 : CornerProof.Search := .done
def c5910 : Cut := ⟨5910,[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-12238635570170754),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f5910 : AnnotatedLeaf := [⟨⟨24239122761840314,[7, 0, 2, 8, 3, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨32155865230550048,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨15662606045537572,[7, 0, 2, 8, 10, 1, 11, 6, 4]⟩,.terminal⟩]
def t5910 : CornerProof.Search := .done
def c5911 : Cut := ⟨5911,[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-12238635570170754,-10878787173485114),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f5911 : AnnotatedLeaf := [⟨⟨2616349342043884,[0, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨20399721549322670,[0, 8, 3, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨49041523146561380,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t5911 : CornerProof.Search := .done
def c5912 : Cut := ⟨5912,[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-12238635570170754,-10878787173485114),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f5912 : AnnotatedLeaf := [⟨⟨2616349342043884,[0, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨20399721549322670,[0, 8, 3, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨49041523146561380,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t5912 : CornerProof.Search := .done
def c5922 : Cut := ⟨5922,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f5922 : AnnotatedLeaf := [⟨⟨19284423188060470,[7, 0, 2, 8, 3, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨3442157400122619,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨49331013449744845,[9, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t5922 : CornerProof.Search := .done
def c5926 : Cut := ⟨5926,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f5926 : AnnotatedLeaf := [⟨⟨17416172400611434,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨6517744632834591,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨48123677004481910,[9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t5926 : CornerProof.Search := .done
def c5933 : Cut := ⟨5933,[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f5933 : AnnotatedLeaf := [⟨⟨6612640167339539,[7, 0, 2, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨50289849388309857,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15155104482278538,[7, 0, 8, 5, 1, 11, 6, 4]⟩,.terminal⟩]
def t5933 : CornerProof.Search := .done
def c5934 : Cut := ⟨5934,[(1179039625338073,1768559438007109),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-12238635570170754),(7803612254326226,8072702332061613),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2495279541635644,4305441243766194)]⟩
def f5934 : AnnotatedLeaf := [⟨⟨19284423188060470,[7, 0, 2, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3442157400122619,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨49331013449744845,[9, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t5934 : CornerProof.Search := .done
def c5935 : Cut := ⟨5935,[(1179039625338073,1768559438007109),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-12238635570170754),(7803612254326226,8072702332061613),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f5935 : AnnotatedLeaf := [⟨⟨19284423188060470,[7, 0, 2, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3442157400122619,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨49331013449744845,[9, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t5935 : CornerProof.Search := .done
def c5936 : Cut := ⟨5936,[(1768559438007109,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-12238635570170754),(7803612254326226,8072702332061613),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2554351636651997,4305441243766194)]⟩
def f5936 : AnnotatedLeaf := [⟨⟨19284423188060470,[7, 0, 2, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3442157400122619,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨49331013449744845,[9, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t5936 : CornerProof.Search := .done
def c5937 : Cut := ⟨5937,[(1768559438007109,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-12238635570170754),(7803612254326226,8072702332061613),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f5937 : AnnotatedLeaf := [⟨⟨19284423188060470,[7, 0, 2, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3442157400122619,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨49331013449744845,[9, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t5937 : CornerProof.Search := .done
def c5949 : Cut := ⟨5949,[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12662713426202394,-10763603109415486),(-21477451170723723,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5949 : AnnotatedLeaf := [⟨⟨13866558766958343,[9, 6, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29925622236524538,[9, 6, 2, 1, 8, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28265413034445054,[2, 7, 10, 1, 4, 0, 6]⟩,(.rotate 4 .terminal)⟩]
def t5949 : CornerProof.Search := .done
def c5954 : Cut := ⟨5954,[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12895229591219920,-10763603109415486),(-21655352002916142,-16318180760227671),(-12916323731298583,-9408506010336722),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5954 : AnnotatedLeaf := [⟨⟨13866558766958343,[9, 6, 2, 1, 11, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29925622236524538,[9, 6, 2, 1, 8, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28265413034445054,[2, 7, 10, 1, 4, 0, 6]⟩,(.rotate 4 .terminal)⟩]
def t5954 : CornerProof.Search := .done
def c5958 : Cut := ⟨5958,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-15780335672569172,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5958 : AnnotatedLeaf := [⟨⟨4302521393695661,[2, 7, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨36712704038003740,[9, 2, 7, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31042368606228533,[2, 7, 10, 1, 4, 0, 5, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t5958 : CornerProof.Search := .done
def c5959 : Cut := ⟨5959,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-16963685657986356,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5959 : AnnotatedLeaf := [⟨⟨37795692243157601,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15764737941648534,[9, 6, 2, 7, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18497163853121800,[2, 7, 10, 1, 12, 0, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t5959 : CornerProof.Search := .done
def c5973 : Cut := ⟨5973,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8193996880105659,-7534522176590841),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def f5973 : AnnotatedLeaf := [⟨⟨7673493245085922,[0, 9, 2, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10600616685979442,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨53783484106862571,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.rotate 6 .terminal)⟩]
def t5973 : CornerProof.Search := .done
def c5974 : Cut := ⟨5974,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8169705544579533,-7534522176590841),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def f5974 : AnnotatedLeaf := [⟨⟨7673493245085922,[0, 9, 2, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10600616685979442,[2, 1, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨53783484106862571,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.rotate 6 .terminal)⟩]
def t5974 : CornerProof.Search := .done
def cuts : List Cut := [c5897,c5898,c5910,c5911,c5912,c5922,c5926,c5933,c5934,c5935,c5936,c5937,c5949,c5954,c5958,c5959,c5973,c5974]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5897,t5897,c5897.box),(f5898,t5898,c5898.box),(f5910,t5910,c5910.box),(f5911,t5911,c5911.box),(f5912,t5912,c5912.box),(f5922,t5922,c5922.box),(f5926,t5926,c5926.box),(f5933,t5933,c5933.box),(f5934,t5934,c5934.box),(f5935,t5935,c5935.box),(f5936,t5936,c5936.box),(f5937,t5937,c5937.box),(f5949,t5949,c5949.box),(f5954,t5954,c5954.box),(f5958,t5958,c5958.box),(f5959,t5959,c5959.box),(f5973,t5973,c5973.box),(f5974,t5974,c5974.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5897 : FifthStrict.CornerKernel.rawCheck f5897 t5897 c5897.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5897 : StrictCut c5897 := physical c5897 f5897 t5897 check5897
theorem check5898 : FifthStrict.CornerKernel.rawCheck f5898 t5898 c5898.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5898 : StrictCut c5898 := physical c5898 f5898 t5898 check5898
theorem check5910 : FifthStrict.CornerKernel.rawCheck f5910 t5910 c5910.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5910 : StrictCut c5910 := physical c5910 f5910 t5910 check5910
theorem check5911 : FifthStrict.CornerKernel.rawCheck f5911 t5911 c5911.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5911 : StrictCut c5911 := physical c5911 f5911 t5911 check5911
theorem check5912 : FifthStrict.CornerKernel.rawCheck f5912 t5912 c5912.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5912 : StrictCut c5912 := physical c5912 f5912 t5912 check5912
theorem check5922 : FifthStrict.CornerKernel.rawCheck f5922 t5922 c5922.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5922 : StrictCut c5922 := physical c5922 f5922 t5922 check5922
theorem check5926 : FifthStrict.CornerKernel.rawCheck f5926 t5926 c5926.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5926 : StrictCut c5926 := physical c5926 f5926 t5926 check5926
theorem check5933 : FifthStrict.CornerKernel.rawCheck f5933 t5933 c5933.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5933 : StrictCut c5933 := physical c5933 f5933 t5933 check5933
theorem check5934 : FifthStrict.CornerKernel.rawCheck f5934 t5934 c5934.box = true := check_of_batch batchCheckOK 8 rfl
theorem area5934 : StrictCut c5934 := physical c5934 f5934 t5934 check5934
theorem check5935 : FifthStrict.CornerKernel.rawCheck f5935 t5935 c5935.box = true := check_of_batch batchCheckOK 9 rfl
theorem area5935 : StrictCut c5935 := physical c5935 f5935 t5935 check5935
theorem check5936 : FifthStrict.CornerKernel.rawCheck f5936 t5936 c5936.box = true := check_of_batch batchCheckOK 10 rfl
theorem area5936 : StrictCut c5936 := physical c5936 f5936 t5936 check5936
theorem check5937 : FifthStrict.CornerKernel.rawCheck f5937 t5937 c5937.box = true := check_of_batch batchCheckOK 11 rfl
theorem area5937 : StrictCut c5937 := physical c5937 f5937 t5937 check5937
theorem check5949 : FifthStrict.CornerKernel.rawCheck f5949 t5949 c5949.box = true := check_of_batch batchCheckOK 12 rfl
theorem area5949 : StrictCut c5949 := physical c5949 f5949 t5949 check5949
theorem check5954 : FifthStrict.CornerKernel.rawCheck f5954 t5954 c5954.box = true := check_of_batch batchCheckOK 13 rfl
theorem area5954 : StrictCut c5954 := physical c5954 f5954 t5954 check5954
theorem check5958 : FifthStrict.CornerKernel.rawCheck f5958 t5958 c5958.box = true := check_of_batch batchCheckOK 14 rfl
theorem area5958 : StrictCut c5958 := physical c5958 f5958 t5958 check5958
theorem check5959 : FifthStrict.CornerKernel.rawCheck f5959 t5959 c5959.box = true := check_of_batch batchCheckOK 15 rfl
theorem area5959 : StrictCut c5959 := physical c5959 f5959 t5959 check5959
theorem check5973 : FifthStrict.CornerKernel.rawCheck f5973 t5973 c5973.box = true := check_of_batch batchCheckOK 16 rfl
theorem area5973 : StrictCut c5973 := physical c5973 f5973 t5973 check5973
theorem check5974 : FifthStrict.CornerKernel.rawCheck f5974 t5974 c5974.box = true := check_of_batch batchCheckOK 17 rfl
theorem area5974 : StrictCut c5974 := physical c5974 f5974 t5974 check5974
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5897
  · exact area5898
  · exact area5910
  · exact area5911
  · exact area5912
  · exact area5922
  · exact area5926
  · exact area5933
  · exact area5934
  · exact area5935
  · exact area5936
  · exact area5937
  · exact area5949
  · exact area5954
  · exact area5958
  · exact area5959
  · exact area5973
  · exact area5974
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0218
