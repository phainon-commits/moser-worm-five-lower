import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0104
def c18007 : Cut := ⟨18007,[(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(0,3537118876014220),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-11839963420357035,-11570873342621648),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f18007 : AnnotatedLeaf := [⟨⟨42245717193476086,[0, 9, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29811876844451849,[0, 8, 5, 3, 7, 12]⟩,(.rotate 3 .terminal)⟩]
def t18007 : CornerProof.Search := .done
def c18008 : Cut := ⟨18008,[(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f18008 : AnnotatedLeaf := [⟨⟨6850288988167747,[0, 2, 10, 3, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨65207305049760188,[0, 9, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t18008 : CornerProof.Search := .done
def c18011 : Cut := ⟨18011,[(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9388563350610786,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]⟩
def f18011 : AnnotatedLeaf := [⟨⟨40751117312915834,[2, 10, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨31306476725012101,[0, 9, 2, 10, 1, 11, 7]⟩,(.rotate 6 .terminal)⟩]
def t18011 : CornerProof.Search := .done
def c18017 : Cut := ⟨18017,[(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-14108801252152551,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f18017 : AnnotatedLeaf := [⟨⟨49197619494913110,[4, 0, 9, 5, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22859974543014825,[4, 0, 5, 10, 1, 7, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t18017 : CornerProof.Search := .done
def c18022 : Cut := ⟨18022,[(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4370504207150860,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f18022 : AnnotatedLeaf := [⟨⟨34043077221138360,[2, 1, 6, 4, 12, 9]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨38014516816789575,[2, 5, 1, 6, 4, 12, 9]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t18022 : CornerProof.Search := .done
def c18028 : Cut := ⟨18028,[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(994946038317795,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f18028 : AnnotatedLeaf := [⟨⟨23998500525599963,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨48059093512327972,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t18028 : CornerProof.Search := .done
def c18029 : Cut := ⟨18029,[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(1638893050893380,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f18029 : AnnotatedLeaf := [⟨⟨23998500525599963,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨48059093512327972,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t18029 : CornerProof.Search := .done
def c18041 : Cut := ⟨18041,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f18041 : AnnotatedLeaf := [⟨⟨23998500525599963,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨48059093512327972,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩]
def t18041 : CornerProof.Search := .done
def c18100 : Cut := ⟨18100,[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-12238635570170754),(7534522176590839,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]⟩
def f18100 : AnnotatedLeaf := [⟨⟨17913407125306848,[0, 8, 5, 10, 1, 4, 7, 12, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨54144186912621087,[0, 8, 5, 3, 10, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 6 true (.side 8 true) (.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t18100 : CornerProof.Search := .done
def c18101 : Cut := ⟨18101,[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-12238635570170754),(7534522176590839,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f18101 : AnnotatedLeaf := [⟨⟨17913407125306848,[0, 8, 5, 10, 1, 4, 7, 12, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨54144186912621087,[0, 8, 5, 3, 10, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 6 true (.side 8 true) (.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t18101 : CornerProof.Search := .done
def c18102 : Cut := ⟨18102,[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-12238635570170754),(7534522176590839,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]⟩
def f18102 : AnnotatedLeaf := [⟨⟨17913407125306848,[0, 8, 5, 10, 1, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨54144186912621087,[0, 8, 5, 3, 10, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 6 true (.side 8 true) (.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t18102 : CornerProof.Search := .done
def c18117 : Cut := ⟨18117,[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(671524894965781,2152720621883097)]⟩
def f18117 : AnnotatedLeaf := [⟨⟨13216673474191533,[9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨58840920563736402,[7, 0, 9, 3, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩]
def t18117 : CornerProof.Search := .done
def c18124 : Cut := ⟨18124,[(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f18124 : AnnotatedLeaf := [⟨⟨7990604232870441,[4, 7, 12, 0, 2, 8, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨64066989805057494,[4, 7, 12, 0, 2, 8, 3, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t18124 : CornerProof.Search := .done
def c18127 : Cut := ⟨18127,[(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f18127 : AnnotatedLeaf := [⟨⟨7990604232870441,[4, 7, 12, 0, 2, 8, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨64066989805057494,[4, 7, 12, 0, 2, 8, 3, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t18127 : CornerProof.Search := .done
def c18139 : Cut := ⟨18139,[(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f18139 : AnnotatedLeaf := [⟨⟨40397127897021050,[0, 9, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨31660466140906885,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t18139 : CornerProof.Search := .done
def c18140 : Cut := ⟨18140,[(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f18140 : AnnotatedLeaf := [⟨⟨40397127897021050,[0, 9, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨31660466140906885,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t18140 : CornerProof.Search := .done
def c18153 : Cut := ⟨18153,[(0,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f18153 : AnnotatedLeaf := [⟨⟨30008909832552467,[4, 7, 0, 9, 1, 11]⟩,(.rotate 4 .terminal)⟩,⟨⟨42048684205375468,[2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t18153 : CornerProof.Search := .done
def c18171 : Cut := ⟨18171,[(16506554754733027,17685594380071100),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,4843621399236968),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f18171 : AnnotatedLeaf := [⟨⟨59672440843467306,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12385153194460629,[0, 9, 8, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t18171 : CornerProof.Search := .done
def cuts : List Cut := [c18007,c18008,c18011,c18017,c18022,c18028,c18029,c18041,c18100,c18101,c18102,c18117,c18124,c18127,c18139,c18140,c18153,c18171]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18007,t18007,c18007.box),(f18008,t18008,c18008.box),(f18011,t18011,c18011.box),(f18017,t18017,c18017.box),(f18022,t18022,c18022.box),(f18028,t18028,c18028.box),(f18029,t18029,c18029.box),(f18041,t18041,c18041.box),(f18100,t18100,c18100.box),(f18101,t18101,c18101.box),(f18102,t18102,c18102.box),(f18117,t18117,c18117.box),(f18124,t18124,c18124.box),(f18127,t18127,c18127.box),(f18139,t18139,c18139.box),(f18140,t18140,c18140.box),(f18153,t18153,c18153.box),(f18171,t18171,c18171.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18007 : FifthStrict.CornerKernel.rawCheck f18007 t18007 c18007.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18007 : StrictCut c18007 := physical c18007 f18007 t18007 check18007
theorem check18008 : FifthStrict.CornerKernel.rawCheck f18008 t18008 c18008.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18008 : StrictCut c18008 := physical c18008 f18008 t18008 check18008
theorem check18011 : FifthStrict.CornerKernel.rawCheck f18011 t18011 c18011.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18011 : StrictCut c18011 := physical c18011 f18011 t18011 check18011
theorem check18017 : FifthStrict.CornerKernel.rawCheck f18017 t18017 c18017.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18017 : StrictCut c18017 := physical c18017 f18017 t18017 check18017
theorem check18022 : FifthStrict.CornerKernel.rawCheck f18022 t18022 c18022.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18022 : StrictCut c18022 := physical c18022 f18022 t18022 check18022
theorem check18028 : FifthStrict.CornerKernel.rawCheck f18028 t18028 c18028.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18028 : StrictCut c18028 := physical c18028 f18028 t18028 check18028
theorem check18029 : FifthStrict.CornerKernel.rawCheck f18029 t18029 c18029.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18029 : StrictCut c18029 := physical c18029 f18029 t18029 check18029
theorem check18041 : FifthStrict.CornerKernel.rawCheck f18041 t18041 c18041.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18041 : StrictCut c18041 := physical c18041 f18041 t18041 check18041
theorem check18100 : FifthStrict.CornerKernel.rawCheck f18100 t18100 c18100.box = true := check_of_batch batchCheckOK 8 rfl
theorem area18100 : StrictCut c18100 := physical c18100 f18100 t18100 check18100
theorem check18101 : FifthStrict.CornerKernel.rawCheck f18101 t18101 c18101.box = true := check_of_batch batchCheckOK 9 rfl
theorem area18101 : StrictCut c18101 := physical c18101 f18101 t18101 check18101
theorem check18102 : FifthStrict.CornerKernel.rawCheck f18102 t18102 c18102.box = true := check_of_batch batchCheckOK 10 rfl
theorem area18102 : StrictCut c18102 := physical c18102 f18102 t18102 check18102
theorem check18117 : FifthStrict.CornerKernel.rawCheck f18117 t18117 c18117.box = true := check_of_batch batchCheckOK 11 rfl
theorem area18117 : StrictCut c18117 := physical c18117 f18117 t18117 check18117
theorem check18124 : FifthStrict.CornerKernel.rawCheck f18124 t18124 c18124.box = true := check_of_batch batchCheckOK 12 rfl
theorem area18124 : StrictCut c18124 := physical c18124 f18124 t18124 check18124
theorem check18127 : FifthStrict.CornerKernel.rawCheck f18127 t18127 c18127.box = true := check_of_batch batchCheckOK 13 rfl
theorem area18127 : StrictCut c18127 := physical c18127 f18127 t18127 check18127
theorem check18139 : FifthStrict.CornerKernel.rawCheck f18139 t18139 c18139.box = true := check_of_batch batchCheckOK 14 rfl
theorem area18139 : StrictCut c18139 := physical c18139 f18139 t18139 check18139
theorem check18140 : FifthStrict.CornerKernel.rawCheck f18140 t18140 c18140.box = true := check_of_batch batchCheckOK 15 rfl
theorem area18140 : StrictCut c18140 := physical c18140 f18140 t18140 check18140
theorem check18153 : FifthStrict.CornerKernel.rawCheck f18153 t18153 c18153.box = true := check_of_batch batchCheckOK 16 rfl
theorem area18153 : StrictCut c18153 := physical c18153 f18153 t18153 check18153
theorem check18171 : FifthStrict.CornerKernel.rawCheck f18171 t18171 c18171.box = true := check_of_batch batchCheckOK 17 rfl
theorem area18171 : StrictCut c18171 := physical c18171 f18171 t18171 check18171
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18007
  · exact area18008
  · exact area18011
  · exact area18017
  · exact area18022
  · exact area18028
  · exact area18029
  · exact area18041
  · exact area18100
  · exact area18101
  · exact area18102
  · exact area18117
  · exact area18124
  · exact area18127
  · exact area18139
  · exact area18140
  · exact area18153
  · exact area18171
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0104
