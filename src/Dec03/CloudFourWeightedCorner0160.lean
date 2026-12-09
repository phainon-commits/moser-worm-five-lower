import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0160
def c17707 : Cut := ⟨17707,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f17707 : AnnotatedLeaf := [⟨⟨2046891939362601,[6, 2, 7, 10, 1, 5, 4, 0]⟩,(.rotate 7 .terminal)⟩,⟨⟨18648127106704644,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5597671406696191,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12926826702090362,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32838076883074135,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17707 : CornerProof.Search := (.branch (2,3) .done .done)
def c17712 : Cut := ⟨17712,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f17712 : AnnotatedLeaf := [⟨⟨1865564121920896,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13877807245629288,[2, 7, 1, 11, 3, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨10671901328878026,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5752347793852157,[2, 7, 10, 1, 11, 8, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨39889973547647566,[2, 7, 10, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t17712 : CornerProof.Search := (.branch (1,1) .done .done)
def c17769 : Cut := ⟨17769,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,14148475504056880),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,0),(-4305441243766195,0)]⟩
def f17769 : AnnotatedLeaf := [⟨⟨19251017071291705,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨6479523267344240,[0, 9, 6, 2, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3590336204156650,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25435432209248502,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17301285285886836,[0, 6, 2, 7, 10, 1, 11, 3, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t17769 : CornerProof.Search := (.branch (1,0) .done .done)
def c17794 : Cut := ⟨17794,[(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8072702332061615,-7534522176590841),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f17794 : AnnotatedLeaf := [⟨⟨15996354251431714,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3620211354702369,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11223279038197728,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨35703279504028607,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5514469889567515,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t17794 : CornerProof.Search := (.branch (2,1) .done .done)
def c17851 : Cut := ⟨17851,[(71921417145622478,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(-6119317785085377,-5779355685913967),(-8610882487532389,-7534522176590841),(-2039772595028460,-1699810495857050),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f17851 : AnnotatedLeaf := [⟨⟨35728883404359018,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1135347523247472,[0, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4769671793722058,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28411854385918084,[0, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2011836930681303,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t17851 : CornerProof.Search := (.branch (2,0) .done .done)
def c17961 : Cut := ⟨17961,[(60720540704910780,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11032693187150874,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f17961 : AnnotatedLeaf := [⟨⟨15515828874644332,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10006061253000717,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1171354052163177,[0, 9, 5, 3, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18695558134593424,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26668791723526284,[0, 9, 5, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩]
def t17961 : CornerProof.Search := (.branch (1,3) .done .done)
def c17962 : Cut := ⟨17962,[(60720540704910780,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11032693187150874,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f17962 : AnnotatedLeaf := [⟨⟨15515828874644332,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10006061253000717,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1171354052163177,[0, 9, 5, 3, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18695558134593424,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26668791723526284,[0, 9, 5, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩]
def t17962 : CornerProof.Search := (.branch (1,3) .done .done)
def c18023 : Cut := ⟨18023,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(-24477271140341506,-23117422743655867),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f18023 : AnnotatedLeaf := [⟨⟨9878541453119557,[2, 8, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨23789835087710855,[8, 1, 11, 6, 4, 7, 9]⟩,.terminal⟩,⟨⟨10541728852772773,[2, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20916597465687164,[2, 5, 1, 6, 4, 7, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6930891178637584,[2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t18023 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c17707,c17712,c17769,c17794,c17851,c17961,c17962,c18023]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17707,t17707,c17707.box),(f17712,t17712,c17712.box),(f17769,t17769,c17769.box),(f17794,t17794,c17794.box),(f17851,t17851,c17851.box),(f17961,t17961,c17961.box),(f17962,t17962,c17962.box),(f18023,t18023,c18023.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17707 : FifthStrict.CornerKernel.rawCheck f17707 t17707 c17707.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17707 : StrictCut c17707 := physical c17707 f17707 t17707 check17707
theorem check17712 : FifthStrict.CornerKernel.rawCheck f17712 t17712 c17712.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17712 : StrictCut c17712 := physical c17712 f17712 t17712 check17712
theorem check17769 : FifthStrict.CornerKernel.rawCheck f17769 t17769 c17769.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17769 : StrictCut c17769 := physical c17769 f17769 t17769 check17769
theorem check17794 : FifthStrict.CornerKernel.rawCheck f17794 t17794 c17794.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17794 : StrictCut c17794 := physical c17794 f17794 t17794 check17794
theorem check17851 : FifthStrict.CornerKernel.rawCheck f17851 t17851 c17851.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17851 : StrictCut c17851 := physical c17851 f17851 t17851 check17851
theorem check17961 : FifthStrict.CornerKernel.rawCheck f17961 t17961 c17961.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17961 : StrictCut c17961 := physical c17961 f17961 t17961 check17961
theorem check17962 : FifthStrict.CornerKernel.rawCheck f17962 t17962 c17962.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17962 : StrictCut c17962 := physical c17962 f17962 t17962 check17962
theorem check18023 : FifthStrict.CornerKernel.rawCheck f18023 t18023 c18023.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18023 : StrictCut c18023 := physical c18023 f18023 t18023 check18023
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17707
  · exact area17712
  · exact area17769
  · exact area17794
  · exact area17851
  · exact area17961
  · exact area17962
  · exact area18023
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0160
