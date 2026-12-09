import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0252
def c9877 : Cut := ⟨9877,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f9877 : AnnotatedLeaf := [⟨⟨15024539724630950,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25665153141743262,[0, 9, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨31367901171553723,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9877 : CornerProof.Search := .done
def c9879 : Cut := ⟨9879,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9879 : AnnotatedLeaf := [⟨⟨16118740544083027,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨13042996441988835,[6, 2, 1, 11, 3, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨42895857051856073,[0, 9, 6, 2, 10, 1, 11, 3, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t9879 : CornerProof.Search := .done
def c9922 : Cut := ⟨9922,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f9922 : AnnotatedLeaf := [⟨⟨35967872647403148,[6, 2, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15326570283264460,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20763151107260327,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t9922 : CornerProof.Search := .done
def c9926 : Cut := ⟨9926,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9926 : AnnotatedLeaf := [⟨⟨31331769589037760,[2, 1, 8, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨18628983637754182,[0, 9, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨22096840811135993,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩]
def t9926 : CornerProof.Search := .done
def c9937 : Cut := ⟨9937,[(66026219018932111,70742377520284405),(12379916066049770,14148475504056880),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-7673908945345927,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5360230393356548),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f9937 : AnnotatedLeaf := [⟨⟨12131933153293749,[0, 5, 2, 10, 1, 7, 8]⟩,.terminal⟩,⟨⟨15211770919362830,[8, 9, 5, 2, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨44713889965271355,[5, 2, 6, 1, 3, 7, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t9937 : CornerProof.Search := .done
def c9960 : Cut := ⟨9960,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]⟩
def f9960 : AnnotatedLeaf := [⟨⟨12817119591628369,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33176818119436960,[0, 6, 2, 7, 10, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26063656326862605,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9960 : CornerProof.Search := .done
def c9976 : Cut := ⟨9976,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]⟩
def f9976 : AnnotatedLeaf := [⟨⟨37373863773010245,[0, 9, 2, 7, 10, 11, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨6672782743360280,[0, 2, 7, 10, 11, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨28010947521557410,[0, 6, 2, 7, 10, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩]
def t9976 : CornerProof.Search := .done
def c9977 : Cut := ⟨9977,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8440737214186272,-6458161865649292),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]⟩
def f9977 : AnnotatedLeaf := [⟨⟨37373863773010245,[0, 9, 2, 7, 10, 11, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨6672782743360280,[0, 2, 7, 10, 11, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨28010947521557410,[0, 6, 2, 7, 10, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t9977 : CornerProof.Search := .done
def c10013 : Cut := ⟨10013,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10013 : AnnotatedLeaf := [⟨⟨21309472885403107,[4, 7, 0, 9, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21428806602198191,[7, 0, 9, 2, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨29319314550326636,[9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t10013 : CornerProof.Search := .done
def c10016 : Cut := ⟨10016,[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(246204946156911,2152720621883097)]⟩
def f10016 : AnnotatedLeaf := [⟨⟨32843699537136915,[4, 7, 0, 9, 5, 10, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨36197494150842704,[0, 9, 2, 8, 3, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩,⟨⟨3016400349948315,[9, 10, 1, 6, 4, 7, 0]⟩,(.rotate 5 .terminal)⟩]
def t10016 : CornerProof.Search := .done
def c10017 : Cut := ⟨10017,[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10017 : AnnotatedLeaf := [⟨⟨30808713241691636,[0, 9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨22530545669817492,[0, 9, 2, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.rotate 10 .terminal)⟩,⟨⟨18718335126418807,[0, 9, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t10017 : CornerProof.Search := .done
def c10018 : Cut := ⟨10018,[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f10018 : AnnotatedLeaf := [⟨⟨25964833417957614,[4, 7, 12, 0, 9, 8, 3, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨26967391619507018,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨19125369000463302,[4, 7, 0, 9, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t10018 : CornerProof.Search := .done
def c10027 : Cut := ⟨10027,[(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10027 : AnnotatedLeaf := [⟨⟨43701218623511357,[7, 0, 9, 8, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7148050566398044,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21208324848018533,[9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) .terminal)⟩]
def t10027 : CornerProof.Search := .done
def c10028 : Cut := ⟨10028,[(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f10028 : AnnotatedLeaf := [⟨⟨5711740662016717,[9, 8, 3, 10, 1, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨41316347631699317,[9, 8, 3, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩,⟨⟨25029505744211900,[9, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t10028 : CornerProof.Search := .done
def c10033 : Cut := ⟨10033,[(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10033 : AnnotatedLeaf := [⟨⟨26564062594502005,[9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨22036998204266592,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23456533239159337,[7, 0, 9, 8, 3, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩]
def t10033 : CornerProof.Search := .done
def c10040 : Cut := ⟨10040,[(2358079250676146,4716158501352293),(125567720098504814,126451999817508369),(0,3537118876014220),(-14958332363542032,-13598483966856393),(7265432098855452,7534522176590839),(-16318180760227671,-14958332363542032),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(3197477913231491,4305441243766194)]⟩
def f10040 : AnnotatedLeaf := [⟨⟨12119302609980405,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16003629474356159,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨43934661953591370,[9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t10040 : CornerProof.Search := .done
def c10041 : Cut := ⟨10041,[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-14958332363542032,-14278408165199213),(7265432098855452,7534522176590839),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2702474668108243,4305441243766194)]⟩
def f10041 : AnnotatedLeaf := [⟨⟨12119302609980405,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16003629474356159,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨43934661953591370,[9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t10041 : CornerProof.Search := .done
def c10047 : Cut := ⟨10047,[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-14278408165199213,-13598483966856393),(7265432098855452,7534522176590839),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2876328025243552,4305441243766194)]⟩
def f10047 : AnnotatedLeaf := [⟨⟨12119302609980405,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16003629474356159,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨43934661953591370,[9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t10047 : CornerProof.Search := .done
def cuts : List Cut := [c9877,c9879,c9922,c9926,c9937,c9960,c9976,c9977,c10013,c10016,c10017,c10018,c10027,c10028,c10033,c10040,c10041,c10047]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9877,t9877,c9877.box),(f9879,t9879,c9879.box),(f9922,t9922,c9922.box),(f9926,t9926,c9926.box),(f9937,t9937,c9937.box),(f9960,t9960,c9960.box),(f9976,t9976,c9976.box),(f9977,t9977,c9977.box),(f10013,t10013,c10013.box),(f10016,t10016,c10016.box),(f10017,t10017,c10017.box),(f10018,t10018,c10018.box),(f10027,t10027,c10027.box),(f10028,t10028,c10028.box),(f10033,t10033,c10033.box),(f10040,t10040,c10040.box),(f10041,t10041,c10041.box),(f10047,t10047,c10047.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9877 : FifthStrict.CornerKernel.rawCheck f9877 t9877 c9877.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9877 : StrictCut c9877 := physical c9877 f9877 t9877 check9877
theorem check9879 : FifthStrict.CornerKernel.rawCheck f9879 t9879 c9879.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9879 : StrictCut c9879 := physical c9879 f9879 t9879 check9879
theorem check9922 : FifthStrict.CornerKernel.rawCheck f9922 t9922 c9922.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9922 : StrictCut c9922 := physical c9922 f9922 t9922 check9922
theorem check9926 : FifthStrict.CornerKernel.rawCheck f9926 t9926 c9926.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9926 : StrictCut c9926 := physical c9926 f9926 t9926 check9926
theorem check9937 : FifthStrict.CornerKernel.rawCheck f9937 t9937 c9937.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9937 : StrictCut c9937 := physical c9937 f9937 t9937 check9937
theorem check9960 : FifthStrict.CornerKernel.rawCheck f9960 t9960 c9960.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9960 : StrictCut c9960 := physical c9960 f9960 t9960 check9960
theorem check9976 : FifthStrict.CornerKernel.rawCheck f9976 t9976 c9976.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9976 : StrictCut c9976 := physical c9976 f9976 t9976 check9976
theorem check9977 : FifthStrict.CornerKernel.rawCheck f9977 t9977 c9977.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9977 : StrictCut c9977 := physical c9977 f9977 t9977 check9977
theorem check10013 : FifthStrict.CornerKernel.rawCheck f10013 t10013 c10013.box = true := check_of_batch batchCheckOK 8 rfl
theorem area10013 : StrictCut c10013 := physical c10013 f10013 t10013 check10013
theorem check10016 : FifthStrict.CornerKernel.rawCheck f10016 t10016 c10016.box = true := check_of_batch batchCheckOK 9 rfl
theorem area10016 : StrictCut c10016 := physical c10016 f10016 t10016 check10016
theorem check10017 : FifthStrict.CornerKernel.rawCheck f10017 t10017 c10017.box = true := check_of_batch batchCheckOK 10 rfl
theorem area10017 : StrictCut c10017 := physical c10017 f10017 t10017 check10017
theorem check10018 : FifthStrict.CornerKernel.rawCheck f10018 t10018 c10018.box = true := check_of_batch batchCheckOK 11 rfl
theorem area10018 : StrictCut c10018 := physical c10018 f10018 t10018 check10018
theorem check10027 : FifthStrict.CornerKernel.rawCheck f10027 t10027 c10027.box = true := check_of_batch batchCheckOK 12 rfl
theorem area10027 : StrictCut c10027 := physical c10027 f10027 t10027 check10027
theorem check10028 : FifthStrict.CornerKernel.rawCheck f10028 t10028 c10028.box = true := check_of_batch batchCheckOK 13 rfl
theorem area10028 : StrictCut c10028 := physical c10028 f10028 t10028 check10028
theorem check10033 : FifthStrict.CornerKernel.rawCheck f10033 t10033 c10033.box = true := check_of_batch batchCheckOK 14 rfl
theorem area10033 : StrictCut c10033 := physical c10033 f10033 t10033 check10033
theorem check10040 : FifthStrict.CornerKernel.rawCheck f10040 t10040 c10040.box = true := check_of_batch batchCheckOK 15 rfl
theorem area10040 : StrictCut c10040 := physical c10040 f10040 t10040 check10040
theorem check10041 : FifthStrict.CornerKernel.rawCheck f10041 t10041 c10041.box = true := check_of_batch batchCheckOK 16 rfl
theorem area10041 : StrictCut c10041 := physical c10041 f10041 t10041 check10041
theorem check10047 : FifthStrict.CornerKernel.rawCheck f10047 t10047 c10047.box = true := check_of_batch batchCheckOK 17 rfl
theorem area10047 : StrictCut c10047 := physical c10047 f10047 t10047 check10047
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9877
  · exact area9879
  · exact area9922
  · exact area9926
  · exact area9937
  · exact area9960
  · exact area9976
  · exact area9977
  · exact area10013
  · exact area10016
  · exact area10017
  · exact area10018
  · exact area10027
  · exact area10028
  · exact area10033
  · exact area10040
  · exact area10041
  · exact area10047
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0252
