import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0212
def c5004 : Cut := ⟨5004,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f5004 : AnnotatedLeaf := [⟨⟨39008679733175366,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨252890305616562,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨32796023999136007,[0, 6, 2, 7, 10, 1, 3, 12]⟩,.terminal⟩]
def t5004 : CornerProof.Search := .done
def c5007 : Cut := ⟨5007,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f5007 : AnnotatedLeaf := [⟨⟨77781056674766,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨13574994127948749,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨58404818853304419,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t5007 : CornerProof.Search := .done
def c5008 : Cut := ⟨5008,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f5008 : AnnotatedLeaf := [⟨⟨39008679733175366,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨252890305616562,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨32796023999136007,[0, 6, 2, 7, 10, 1, 3, 12]⟩,.terminal⟩]
def t5008 : CornerProof.Search := .done
def c5018 : Cut := ⟨5018,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f5018 : AnnotatedLeaf := [⟨⟨13298910847413070,[6, 2, 10, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨5082678803443390,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨53676004387071474,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t5018 : CornerProof.Search := .done
def c5020 : Cut := ⟨5020,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5020 : AnnotatedLeaf := [⟨⟨3835873032301642,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17114204604444361,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨51107516401181932,[6, 2, 7, 1, 8, 4, 12, 0, 9]⟩,.terminal⟩]
def t5020 : CornerProof.Search := .done
def c5047 : Cut := ⟨5047,[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(12238635570170752,13598483966856391),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]⟩
def f5047 : AnnotatedLeaf := [⟨⟨7170642711799161,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨1581167279964032,[0, 9, 8, 10, 3, 1, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨63305784046164741,[0, 9, 8, 10, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t5047 : CornerProof.Search := .done
def c5049 : Cut := ⟨5049,[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(12238635570170752,13598483966856391),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]⟩
def f5049 : AnnotatedLeaf := [⟨⟨41328491539338877,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨25119717265290874,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨5609385233298184,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t5049 : CornerProof.Search := .done
def c5085 : Cut := ⟨5085,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f5085 : AnnotatedLeaf := [⟨⟨7714760340961067,[0, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3193835041564903,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨61148998655401965,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t5085 : CornerProof.Search := .done
def c5086 : Cut := ⟨5086,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f5086 : AnnotatedLeaf := [⟨⟨7632672041602683,[7, 0, 9, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3082627403764664,[7, 0, 9, 5, 10, 1, 4]⟩,.terminal⟩,⟨⟨61342294592560587,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t5086 : CornerProof.Search := .done
def c5088 : Cut := ⟨5088,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f5088 : AnnotatedLeaf := [⟨⟨2352240605784339,[7, 0, 8, 5, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨4450353893235267,[0, 8, 5, 10, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨65254999538908328,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t5088 : CornerProof.Search := .done
def c5140 : Cut := ⟨5140,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f5140 : AnnotatedLeaf := [⟨⟨20923908552376843,[0, 6, 2, 7, 10, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨34095905381516139,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17037780104034953,[0, 9, 2, 7, 10, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t5140 : CornerProof.Search := .done
def c5143 : Cut := ⟨5143,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f5143 : AnnotatedLeaf := [⟨⟨20923908552376843,[0, 6, 2, 7, 10, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨34095905381516139,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17037780104034953,[0, 9, 2, 7, 10, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t5143 : CornerProof.Search := .done
def c5175 : Cut := ⟨5175,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f5175 : AnnotatedLeaf := [⟨⟨5446911211413345,[0, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30400600069878271,[0, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨36210082756636318,[0, 9, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t5175 : CornerProof.Search := .done
def c5186 : Cut := ⟨5186,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,-766664698101878),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f5186 : AnnotatedLeaf := [⟨⟨27738796869572855,[0, 9, 7, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨16912248353288696,[0, 9, 7, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27406548815066383,[0, 7, 10, 1, 3, 5]⟩,.terminal⟩]
def t5186 : CornerProof.Search := .done
def c5215 : Cut := ⟨5215,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f5215 : AnnotatedLeaf := [⟨⟨34489234712933524,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7562483045093347,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30005876279901064,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t5215 : CornerProof.Search := .done
def c5216 : Cut := ⟨5216,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8591861444434197,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5216 : AnnotatedLeaf := [⟨⟨7638917337696627,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨20551328761072103,[0, 9, 6, 2, 1, 11, 3, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨43867347939159205,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.rotate 3 .terminal)⟩]
def t5216 : CornerProof.Search := .done
def c5219 : Cut := ⟨5219,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f5219 : AnnotatedLeaf := [⟨⟨13576442859453324,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨22116438553275709,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨36364712625198901,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5219 : CornerProof.Search := .done
def c5220 : Cut := ⟨5220,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f5220 : AnnotatedLeaf := [⟨⟨34489234712933524,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7562483045093347,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30005876279901064,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t5220 : CornerProof.Search := .done
def cuts : List Cut := [c5004,c5007,c5008,c5018,c5020,c5047,c5049,c5085,c5086,c5088,c5140,c5143,c5175,c5186,c5215,c5216,c5219,c5220]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5004,t5004,c5004.box),(f5007,t5007,c5007.box),(f5008,t5008,c5008.box),(f5018,t5018,c5018.box),(f5020,t5020,c5020.box),(f5047,t5047,c5047.box),(f5049,t5049,c5049.box),(f5085,t5085,c5085.box),(f5086,t5086,c5086.box),(f5088,t5088,c5088.box),(f5140,t5140,c5140.box),(f5143,t5143,c5143.box),(f5175,t5175,c5175.box),(f5186,t5186,c5186.box),(f5215,t5215,c5215.box),(f5216,t5216,c5216.box),(f5219,t5219,c5219.box),(f5220,t5220,c5220.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5004 : FifthStrict.CornerKernel.rawCheck f5004 t5004 c5004.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5004 : StrictCut c5004 := physical c5004 f5004 t5004 check5004
theorem check5007 : FifthStrict.CornerKernel.rawCheck f5007 t5007 c5007.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5007 : StrictCut c5007 := physical c5007 f5007 t5007 check5007
theorem check5008 : FifthStrict.CornerKernel.rawCheck f5008 t5008 c5008.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5008 : StrictCut c5008 := physical c5008 f5008 t5008 check5008
theorem check5018 : FifthStrict.CornerKernel.rawCheck f5018 t5018 c5018.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5018 : StrictCut c5018 := physical c5018 f5018 t5018 check5018
theorem check5020 : FifthStrict.CornerKernel.rawCheck f5020 t5020 c5020.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5020 : StrictCut c5020 := physical c5020 f5020 t5020 check5020
theorem check5047 : FifthStrict.CornerKernel.rawCheck f5047 t5047 c5047.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5047 : StrictCut c5047 := physical c5047 f5047 t5047 check5047
theorem check5049 : FifthStrict.CornerKernel.rawCheck f5049 t5049 c5049.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5049 : StrictCut c5049 := physical c5049 f5049 t5049 check5049
theorem check5085 : FifthStrict.CornerKernel.rawCheck f5085 t5085 c5085.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5085 : StrictCut c5085 := physical c5085 f5085 t5085 check5085
theorem check5086 : FifthStrict.CornerKernel.rawCheck f5086 t5086 c5086.box = true := check_of_batch batchCheckOK 8 rfl
theorem area5086 : StrictCut c5086 := physical c5086 f5086 t5086 check5086
theorem check5088 : FifthStrict.CornerKernel.rawCheck f5088 t5088 c5088.box = true := check_of_batch batchCheckOK 9 rfl
theorem area5088 : StrictCut c5088 := physical c5088 f5088 t5088 check5088
theorem check5140 : FifthStrict.CornerKernel.rawCheck f5140 t5140 c5140.box = true := check_of_batch batchCheckOK 10 rfl
theorem area5140 : StrictCut c5140 := physical c5140 f5140 t5140 check5140
theorem check5143 : FifthStrict.CornerKernel.rawCheck f5143 t5143 c5143.box = true := check_of_batch batchCheckOK 11 rfl
theorem area5143 : StrictCut c5143 := physical c5143 f5143 t5143 check5143
theorem check5175 : FifthStrict.CornerKernel.rawCheck f5175 t5175 c5175.box = true := check_of_batch batchCheckOK 12 rfl
theorem area5175 : StrictCut c5175 := physical c5175 f5175 t5175 check5175
theorem check5186 : FifthStrict.CornerKernel.rawCheck f5186 t5186 c5186.box = true := check_of_batch batchCheckOK 13 rfl
theorem area5186 : StrictCut c5186 := physical c5186 f5186 t5186 check5186
theorem check5215 : FifthStrict.CornerKernel.rawCheck f5215 t5215 c5215.box = true := check_of_batch batchCheckOK 14 rfl
theorem area5215 : StrictCut c5215 := physical c5215 f5215 t5215 check5215
theorem check5216 : FifthStrict.CornerKernel.rawCheck f5216 t5216 c5216.box = true := check_of_batch batchCheckOK 15 rfl
theorem area5216 : StrictCut c5216 := physical c5216 f5216 t5216 check5216
theorem check5219 : FifthStrict.CornerKernel.rawCheck f5219 t5219 c5219.box = true := check_of_batch batchCheckOK 16 rfl
theorem area5219 : StrictCut c5219 := physical c5219 f5219 t5219 check5219
theorem check5220 : FifthStrict.CornerKernel.rawCheck f5220 t5220 c5220.box = true := check_of_batch batchCheckOK 17 rfl
theorem area5220 : StrictCut c5220 := physical c5220 f5220 t5220 check5220
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5004
  · exact area5007
  · exact area5008
  · exact area5018
  · exact area5020
  · exact area5047
  · exact area5049
  · exact area5085
  · exact area5086
  · exact area5088
  · exact area5140
  · exact area5143
  · exact area5175
  · exact area5186
  · exact area5215
  · exact area5216
  · exact area5219
  · exact area5220
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0212
