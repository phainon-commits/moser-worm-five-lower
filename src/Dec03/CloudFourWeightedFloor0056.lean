import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0056
def c8125 : Cut := ⟨8125,[(9432317002704587,10611356628042660),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f8125 : AnnotatedLeaf := [⟨⟨69857532369395454,[7, 0, 2, 5, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2200061668532481,[7, 9, 2, 5, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩]
def t8125 : CornerProof.Search := .done
def c8131 : Cut := ⟨8131,[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f8131 : AnnotatedLeaf := [⟨⟨60649733635936937,[9, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11407860401990998,[9, 2, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩]
def t8131 : CornerProof.Search := .done
def c8163 : Cut := ⟨8163,[(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f8163 : AnnotatedLeaf := [⟨⟨3502987772491092,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨68554606265436843,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t8163 : CornerProof.Search := .done
def c8164 : Cut := ⟨8164,[(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f8164 : AnnotatedLeaf := [⟨⟨53284763986923659,[0, 6, 2, 10, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨18772830051004276,[0, 6, 2, 7, 10, 11, 4]⟩,(.rotate 1 .terminal)⟩]
def t8164 : CornerProof.Search := .done
def c8174 : Cut := ⟨8174,[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,3537118876014220),(-8839014578456656,-8499052479285246),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8174 : AnnotatedLeaf := [⟨⟨7220526238596580,[0, 6, 2, 10, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨64837067799331355,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t8174 : CornerProof.Search := .done
def c8175 : Cut := ⟨8175,[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,3537118876014220),(-8839014578456656,-8499052479285246),(-7534522176590841,-6996342021120067),(-9518938776799475,-8159090380113836),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f8175 : AnnotatedLeaf := [⟨⟨20717282320609174,[2, 7, 1, 5, 4, 12, 9, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨51340311717318761,[9, 6, 2, 7, 1, 5, 12]⟩,.terminal⟩]
def t8175 : CornerProof.Search := .done
def c8178 : Cut := ⟨8178,[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,3537118876014220),(-8839014578456656,-8499052479285246),(-7534522176590841,-6996342021120067),(-9518938776799475,-8159090380113836),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8178 : AnnotatedLeaf := [⟨⟨7220526238596580,[0, 6, 2, 10, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨64837067799331355,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t8178 : CornerProof.Search := .done
def c8183 : Cut := ⟨8183,[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-8839014578456656,-8499052479285246),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f8183 : AnnotatedLeaf := [⟨⟨21480158806877291,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨50577435231050644,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t8183 : CornerProof.Search := .done
def c8186 : Cut := ⟨8186,[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-8839014578456656,-8499052479285246),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3876769896258621,-2152720621883098)]⟩
def f8186 : AnnotatedLeaf := [⟨⟨29999131761156708,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨42058462276771227,[0, 6, 2, 10, 1, 11, 3, 5, 4]⟩,(.rotate 2 .terminal)⟩]
def t8186 : CornerProof.Search := .done
def c8195 : Cut := ⟨8195,[(70742377520284405,71921417145622478),(343763740762632019,343984810692382908),(0,3537118876014220),(-8839014578456656,-8499052479285246),(-7534522176590841,-6996342021120067),(-10878787173485114,-9518938776799475),(-8879972565267777,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f8195 : AnnotatedLeaf := [⟨⟨65630900876516512,[12, 0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨6426693161411423,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t8195 : CornerProof.Search := .done
def c8199 : Cut := ⟨8199,[(0,1179039625338073),(122030601222490594,122914880941494149),(0,3537118876014220),(12238635570170752,13598483966856391),(8072702332061613,8610882487532388),(6799241983428195,8159090380113834),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f8199 : AnnotatedLeaf := [⟨⟨14082090294676224,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨57975503743251711,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t8199 : CornerProof.Search := .done
def c8227 : Cut := ⟨8227,[(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f8227 : AnnotatedLeaf := [⟨⟨3668335379168569,[0, 9, 2, 3, 1, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨68389258658759366,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t8227 : CornerProof.Search := .done
def c8232 : Cut := ⟨8232,[(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(8207247370929306,8341792409797000),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(0,1359848396685639),(1076360310941548,2152720621883097)]⟩
def f8232 : AnnotatedLeaf := [⟨⟨51595272525842409,[0, 9, 8, 10, 3, 1, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨20462321512085526,[0, 9, 2, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t8232 : CornerProof.Search := .done
def c8236 : Cut := ⟨8236,[(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(0,1359848396685639),(0,2152720621883097)]⟩
def f8236 : AnnotatedLeaf := [⟨⟨3668335379168569,[0, 9, 2, 3, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨68389258658759366,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t8236 : CornerProof.Search := .done
def c8242 : Cut := ⟨8242,[(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f8242 : AnnotatedLeaf := [⟨⟨3668335379168569,[0, 9, 2, 3, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨68389258658759366,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t8242 : CornerProof.Search := .done
def c8266 : Cut := ⟨8266,[(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(2039772595028458,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def f8266 : AnnotatedLeaf := [⟨⟨30125238171215417,[0, 9, 2, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨41932355866712518,[0, 9, 2, 8, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t8266 : CornerProof.Search := .done
def c8267 : Cut := ⟨8267,[(56593902016227524,58951981266903670),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(2039772595028458,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def f8267 : AnnotatedLeaf := [⟨⟨30125238171215417,[0, 9, 2, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨41932355866712518,[0, 9, 2, 8, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t8267 : CornerProof.Search := .done
def c8275 : Cut := ⟨8275,[(58951981266903670,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(2039772595028458,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def f8275 : AnnotatedLeaf := [⟨⟨37455085723915511,[0, 9, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34602508314012424,[0, 9, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t8275 : CornerProof.Search := .done
def cuts : List Cut := [c8125,c8131,c8163,c8164,c8174,c8175,c8178,c8183,c8186,c8195,c8199,c8227,c8232,c8236,c8242,c8266,c8267,c8275]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8125,t8125,c8125.box),(f8131,t8131,c8131.box),(f8163,t8163,c8163.box),(f8164,t8164,c8164.box),(f8174,t8174,c8174.box),(f8175,t8175,c8175.box),(f8178,t8178,c8178.box),(f8183,t8183,c8183.box),(f8186,t8186,c8186.box),(f8195,t8195,c8195.box),(f8199,t8199,c8199.box),(f8227,t8227,c8227.box),(f8232,t8232,c8232.box),(f8236,t8236,c8236.box),(f8242,t8242,c8242.box),(f8266,t8266,c8266.box),(f8267,t8267,c8267.box),(f8275,t8275,c8275.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8125 : FifthStrict.CornerKernel.rawCheck f8125 t8125 c8125.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8125 : StrictCut c8125 := physical c8125 f8125 t8125 check8125
theorem check8131 : FifthStrict.CornerKernel.rawCheck f8131 t8131 c8131.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8131 : StrictCut c8131 := physical c8131 f8131 t8131 check8131
theorem check8163 : FifthStrict.CornerKernel.rawCheck f8163 t8163 c8163.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8163 : StrictCut c8163 := physical c8163 f8163 t8163 check8163
theorem check8164 : FifthStrict.CornerKernel.rawCheck f8164 t8164 c8164.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8164 : StrictCut c8164 := physical c8164 f8164 t8164 check8164
theorem check8174 : FifthStrict.CornerKernel.rawCheck f8174 t8174 c8174.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8174 : StrictCut c8174 := physical c8174 f8174 t8174 check8174
theorem check8175 : FifthStrict.CornerKernel.rawCheck f8175 t8175 c8175.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8175 : StrictCut c8175 := physical c8175 f8175 t8175 check8175
theorem check8178 : FifthStrict.CornerKernel.rawCheck f8178 t8178 c8178.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8178 : StrictCut c8178 := physical c8178 f8178 t8178 check8178
theorem check8183 : FifthStrict.CornerKernel.rawCheck f8183 t8183 c8183.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8183 : StrictCut c8183 := physical c8183 f8183 t8183 check8183
theorem check8186 : FifthStrict.CornerKernel.rawCheck f8186 t8186 c8186.box = true := check_of_batch batchCheckOK 8 rfl
theorem area8186 : StrictCut c8186 := physical c8186 f8186 t8186 check8186
theorem check8195 : FifthStrict.CornerKernel.rawCheck f8195 t8195 c8195.box = true := check_of_batch batchCheckOK 9 rfl
theorem area8195 : StrictCut c8195 := physical c8195 f8195 t8195 check8195
theorem check8199 : FifthStrict.CornerKernel.rawCheck f8199 t8199 c8199.box = true := check_of_batch batchCheckOK 10 rfl
theorem area8199 : StrictCut c8199 := physical c8199 f8199 t8199 check8199
theorem check8227 : FifthStrict.CornerKernel.rawCheck f8227 t8227 c8227.box = true := check_of_batch batchCheckOK 11 rfl
theorem area8227 : StrictCut c8227 := physical c8227 f8227 t8227 check8227
theorem check8232 : FifthStrict.CornerKernel.rawCheck f8232 t8232 c8232.box = true := check_of_batch batchCheckOK 12 rfl
theorem area8232 : StrictCut c8232 := physical c8232 f8232 t8232 check8232
theorem check8236 : FifthStrict.CornerKernel.rawCheck f8236 t8236 c8236.box = true := check_of_batch batchCheckOK 13 rfl
theorem area8236 : StrictCut c8236 := physical c8236 f8236 t8236 check8236
theorem check8242 : FifthStrict.CornerKernel.rawCheck f8242 t8242 c8242.box = true := check_of_batch batchCheckOK 14 rfl
theorem area8242 : StrictCut c8242 := physical c8242 f8242 t8242 check8242
theorem check8266 : FifthStrict.CornerKernel.rawCheck f8266 t8266 c8266.box = true := check_of_batch batchCheckOK 15 rfl
theorem area8266 : StrictCut c8266 := physical c8266 f8266 t8266 check8266
theorem check8267 : FifthStrict.CornerKernel.rawCheck f8267 t8267 c8267.box = true := check_of_batch batchCheckOK 16 rfl
theorem area8267 : StrictCut c8267 := physical c8267 f8267 t8267 check8267
theorem check8275 : FifthStrict.CornerKernel.rawCheck f8275 t8275 c8275.box = true := check_of_batch batchCheckOK 17 rfl
theorem area8275 : StrictCut c8275 := physical c8275 f8275 t8275 check8275
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8125
  · exact area8131
  · exact area8163
  · exact area8164
  · exact area8174
  · exact area8175
  · exact area8178
  · exact area8183
  · exact area8186
  · exact area8195
  · exact area8199
  · exact area8227
  · exact area8232
  · exact area8236
  · exact area8242
  · exact area8266
  · exact area8267
  · exact area8275
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0056
