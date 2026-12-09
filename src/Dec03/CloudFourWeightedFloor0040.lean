import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0040
def c4891 : Cut := ⟨4891,[(71331897332953441,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-8879972565267777,-8745427526400083),(-14824235883197224,-13598483966856393),(-10519000003574038,-9687242798473938),(-5439393586742557,-4079545190056918),(-4102940669545167,-2152720621883098)]⟩
def f4891 : AnnotatedLeaf := [⟨⟨13705434369943275,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨58352159667984660,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩]
def t4891 : CornerProof.Search := .done
def c4943 : Cut := ⟨4943,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f4943 : AnnotatedLeaf := [⟨⟨60531235715175099,[9, 2, 7, 10, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨11526358322752836,[0, 9, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩]
def t4943 : CornerProof.Search := .done
def c4962 : Cut := ⟨4962,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4962 : AnnotatedLeaf := [⟨⟨11520401897914472,[2, 7, 10, 1, 12, 0, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨60537192140013463,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t4962 : CornerProof.Search := .done
def c4963 : Cut := ⟨4963,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4963 : AnnotatedLeaf := [⟨⟨12663162489128437,[2, 7, 10, 1, 12, 0, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨59394431548799498,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t4963 : CornerProof.Search := .done
def c4964 : Cut := ⟨4964,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4964 : AnnotatedLeaf := [⟨⟨11520401897914472,[2, 7, 10, 1, 12, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨60537192140013463,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t4964 : CornerProof.Search := .done
def c4966 : Cut := ⟨4966,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4966 : AnnotatedLeaf := [⟨⟨12663162489128437,[2, 7, 10, 1, 12, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨59394431548799498,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t4966 : CornerProof.Search := .done
def c5011 : Cut := ⟨5011,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f5011 : AnnotatedLeaf := [⟨⟨2931647432820003,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨69125946605107932,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5011 : CornerProof.Search := .done
def c5022 : Cut := ⟨5022,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f5022 : AnnotatedLeaf := [⟨⟨55025619470129430,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨17031974567798505,[6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t5022 : CornerProof.Search := .done
def c5025 : Cut := ⟨5025,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f5025 : AnnotatedLeaf := [⟨⟨2931647432820003,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨69125946605107932,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5025 : CornerProof.Search := .done
def c5032 : Cut := ⟨5032,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4302551734245274,-2152720621883098)]⟩
def f5032 : AnnotatedLeaf := [⟨⟨51845262008895786,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20212332029032149,[6, 2, 7, 10, 1, 11, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t5032 : CornerProof.Search := .done
def c5038 : Cut := ⟨5038,[(0,1179039625338073),(121146321503487039,122030601222490594),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f5038 : AnnotatedLeaf := [⟨⟨4816520898407273,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨67241073139520662,[9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t5038 : CornerProof.Search := .done
def c5040 : Cut := ⟨5040,[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8341792409797000,8476337448664694),(10878787173485113,12238635570170752),(9687242798473936,10225422953944710),(0,1359848396685639),(0,2152720621883097)]⟩
def f5040 : AnnotatedLeaf := [⟨⟨16794057253762272,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨55263536784165663,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def t5040 : CornerProof.Search := .done
def c5042 : Cut := ⟨5042,[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(8476337448664694,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10225422953944710),(0,1359848396685639),(0,2152720621883097)]⟩
def f5042 : AnnotatedLeaf := [⟨⟨2478320498648442,[0, 9, 2, 10, 3, 1, 6, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨69579273539279493,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def t5042 : CornerProof.Search := .done
def c5055 : Cut := ⟨5055,[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(8341792409797000,8476337448664694),(10878787173485113,12238635570170752),(9687242798473936,10225422953944710),(0,1359848396685639),(0,2152720621883097)]⟩
def f5055 : AnnotatedLeaf := [⟨⟨16794057253762272,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨55263536784165663,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def t5055 : CornerProof.Search := .done
def c5057 : Cut := ⟨5057,[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]⟩
def f5057 : AnnotatedLeaf := [⟨⟨5916177933904442,[0, 9, 2, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨66141416104023493,[0, 9, 8, 10, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t5057 : CornerProof.Search := .done
def c5061 : Cut := ⟨5061,[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(12238635570170752,13598483966856391),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]⟩
def f5061 : AnnotatedLeaf := [⟨⟨5916177933904442,[0, 9, 2, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨66141416104023493,[0, 9, 8, 10, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t5061 : CornerProof.Search := .done
def c5064 : Cut := ⟨5064,[(0,1179039625338073),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(13598483966856391,14958332363542030),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]⟩
def f5064 : AnnotatedLeaf := [⟨⟨5916177933904442,[0, 9, 2, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨66141416104023493,[0, 9, 8, 10, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t5064 : CornerProof.Search := .done
def c5072 : Cut := ⟨5072,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f5072 : AnnotatedLeaf := [⟨⟨4816520898407273,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩,⟨⟨67241073139520662,[9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t5072 : CornerProof.Search := .done
def cuts : List Cut := [c4891,c4943,c4962,c4963,c4964,c4966,c5011,c5022,c5025,c5032,c5038,c5040,c5042,c5055,c5057,c5061,c5064,c5072]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4891,t4891,c4891.box),(f4943,t4943,c4943.box),(f4962,t4962,c4962.box),(f4963,t4963,c4963.box),(f4964,t4964,c4964.box),(f4966,t4966,c4966.box),(f5011,t5011,c5011.box),(f5022,t5022,c5022.box),(f5025,t5025,c5025.box),(f5032,t5032,c5032.box),(f5038,t5038,c5038.box),(f5040,t5040,c5040.box),(f5042,t5042,c5042.box),(f5055,t5055,c5055.box),(f5057,t5057,c5057.box),(f5061,t5061,c5061.box),(f5064,t5064,c5064.box),(f5072,t5072,c5072.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4891 : FifthStrict.CornerKernel.rawCheck f4891 t4891 c4891.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4891 : StrictCut c4891 := physical c4891 f4891 t4891 check4891
theorem check4943 : FifthStrict.CornerKernel.rawCheck f4943 t4943 c4943.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4943 : StrictCut c4943 := physical c4943 f4943 t4943 check4943
theorem check4962 : FifthStrict.CornerKernel.rawCheck f4962 t4962 c4962.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4962 : StrictCut c4962 := physical c4962 f4962 t4962 check4962
theorem check4963 : FifthStrict.CornerKernel.rawCheck f4963 t4963 c4963.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4963 : StrictCut c4963 := physical c4963 f4963 t4963 check4963
theorem check4964 : FifthStrict.CornerKernel.rawCheck f4964 t4964 c4964.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4964 : StrictCut c4964 := physical c4964 f4964 t4964 check4964
theorem check4966 : FifthStrict.CornerKernel.rawCheck f4966 t4966 c4966.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4966 : StrictCut c4966 := physical c4966 f4966 t4966 check4966
theorem check5011 : FifthStrict.CornerKernel.rawCheck f5011 t5011 c5011.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5011 : StrictCut c5011 := physical c5011 f5011 t5011 check5011
theorem check5022 : FifthStrict.CornerKernel.rawCheck f5022 t5022 c5022.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5022 : StrictCut c5022 := physical c5022 f5022 t5022 check5022
theorem check5025 : FifthStrict.CornerKernel.rawCheck f5025 t5025 c5025.box = true := check_of_batch batchCheckOK 8 rfl
theorem area5025 : StrictCut c5025 := physical c5025 f5025 t5025 check5025
theorem check5032 : FifthStrict.CornerKernel.rawCheck f5032 t5032 c5032.box = true := check_of_batch batchCheckOK 9 rfl
theorem area5032 : StrictCut c5032 := physical c5032 f5032 t5032 check5032
theorem check5038 : FifthStrict.CornerKernel.rawCheck f5038 t5038 c5038.box = true := check_of_batch batchCheckOK 10 rfl
theorem area5038 : StrictCut c5038 := physical c5038 f5038 t5038 check5038
theorem check5040 : FifthStrict.CornerKernel.rawCheck f5040 t5040 c5040.box = true := check_of_batch batchCheckOK 11 rfl
theorem area5040 : StrictCut c5040 := physical c5040 f5040 t5040 check5040
theorem check5042 : FifthStrict.CornerKernel.rawCheck f5042 t5042 c5042.box = true := check_of_batch batchCheckOK 12 rfl
theorem area5042 : StrictCut c5042 := physical c5042 f5042 t5042 check5042
theorem check5055 : FifthStrict.CornerKernel.rawCheck f5055 t5055 c5055.box = true := check_of_batch batchCheckOK 13 rfl
theorem area5055 : StrictCut c5055 := physical c5055 f5055 t5055 check5055
theorem check5057 : FifthStrict.CornerKernel.rawCheck f5057 t5057 c5057.box = true := check_of_batch batchCheckOK 14 rfl
theorem area5057 : StrictCut c5057 := physical c5057 f5057 t5057 check5057
theorem check5061 : FifthStrict.CornerKernel.rawCheck f5061 t5061 c5061.box = true := check_of_batch batchCheckOK 15 rfl
theorem area5061 : StrictCut c5061 := physical c5061 f5061 t5061 check5061
theorem check5064 : FifthStrict.CornerKernel.rawCheck f5064 t5064 c5064.box = true := check_of_batch batchCheckOK 16 rfl
theorem area5064 : StrictCut c5064 := physical c5064 f5064 t5064 check5064
theorem check5072 : FifthStrict.CornerKernel.rawCheck f5072 t5072 c5072.box = true := check_of_batch batchCheckOK 17 rfl
theorem area5072 : StrictCut c5072 := physical c5072 f5072 t5072 check5072
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4891
  · exact area4943
  · exact area4962
  · exact area4963
  · exact area4964
  · exact area4966
  · exact area5011
  · exact area5022
  · exact area5025
  · exact area5032
  · exact area5038
  · exact area5040
  · exact area5042
  · exact area5055
  · exact area5057
  · exact area5061
  · exact area5064
  · exact area5072
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0040
