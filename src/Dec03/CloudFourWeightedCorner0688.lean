import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0688
def c30232 : Cut := ⟨30232,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]⟩
def f30232 : AnnotatedLeaf := [⟨⟨16712893508680095,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨25618476126596902,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨29726224402650937,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t30232 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done (.branch (0,3) .done (.branch (2,1) .done .done))) .done)
def c30248 : Cut := ⟨30248,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,14148475504056880),(0,1359848396685639),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-6458161865649292,0)]⟩
def f30248 : AnnotatedLeaf := [⟨⟨13994044129327596,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨16597945017598271,[0, 6, 2, 1, 3, 4, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨41465604891002067,[0, 6, 2, 1, 4, 5]⟩,(.cut 0 2 true (.side 6 true) .terminal .terminal)⟩]
def t30248 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,1) .done (.branch (1,3) .done .done)) .done))
def c30272 : Cut := ⟨30272,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,14148475504056880),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f30272 : AnnotatedLeaf := [⟨⟨16118634979707761,[0, 6, 2, 1, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨1566026466247189,[6, 2, 1, 5, 0]⟩,.terminal⟩,⟨⟨54372932591972985,[0, 6, 2, 1, 4, 5]⟩,(.rotate 1 .terminal)⟩]
def t30272 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,1) .done (.branch (1,3) .done .done)) .done))
def c30295 : Cut := ⟨30295,[(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f30295 : AnnotatedLeaf := [⟨⟨18066115325586915,[0, 6, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨29312578462320783,[6, 2, 7, 1, 5, 0]⟩,.terminal⟩,⟨⟨24678900250020237,[0, 6, 2, 7, 1, 3, 5]⟩,.terminal⟩]
def t30295 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done)
def c30303 : Cut := ⟨30303,[(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f30303 : AnnotatedLeaf := [⟨⟨24585610813841440,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8394195430369955,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨39077787793716540,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t30303 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (1,1) .done (.branch (0,1) .done .done))) .done)
def c30404 : Cut := ⟨30404,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,9518938776799473),(-2152720621883098,0)]⟩
def f30404 : AnnotatedLeaf := [⟨⟨12466258412063554,[0, 9, 2, 7, 10, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26032174580200217,[0, 9, 6, 2, 10, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33559161045664164,[0, 9, 6, 2, 7, 10, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t30404 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (1,1) (.branch (1,3) .done .done) .done) .done))
def c30550 : Cut := ⟨30550,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-15069044353181680),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
def f30550 : AnnotatedLeaf := [⟨⟨23311083616499493,[0, 11, 5, 9, 1, 7]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨21959174921841720,[0, 11, 5, 3, 7]⟩,.terminal⟩,⟨⟨26787335499586722,[0, 8, 2, 9, 1, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t30550 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) .done (.branch (0,0) (.branch (1,0) .done .done) .done)))
def c30559 : Cut := ⟨30559,[(60131020892241743,61310060517579817),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f30559 : AnnotatedLeaf := [⟨⟨8715799993060474,[0, 9, 5, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37794737730472237,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25547056314395224,[0, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t30559 : CornerProof.Search := (.branch (1,1) (.branch (2,0) (.branch (0,0) (.branch (1,3) .done .done) .done) .done) .done)
def cuts : List Cut := [c30232,c30248,c30272,c30295,c30303,c30404,c30550,c30559]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30232,t30232,c30232.box),(f30248,t30248,c30248.box),(f30272,t30272,c30272.box),(f30295,t30295,c30295.box),(f30303,t30303,c30303.box),(f30404,t30404,c30404.box),(f30550,t30550,c30550.box),(f30559,t30559,c30559.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30232 : FifthStrict.CornerKernel.rawCheck f30232 t30232 c30232.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30232 : StrictCut c30232 := physical c30232 f30232 t30232 check30232
theorem check30248 : FifthStrict.CornerKernel.rawCheck f30248 t30248 c30248.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30248 : StrictCut c30248 := physical c30248 f30248 t30248 check30248
theorem check30272 : FifthStrict.CornerKernel.rawCheck f30272 t30272 c30272.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30272 : StrictCut c30272 := physical c30272 f30272 t30272 check30272
theorem check30295 : FifthStrict.CornerKernel.rawCheck f30295 t30295 c30295.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30295 : StrictCut c30295 := physical c30295 f30295 t30295 check30295
theorem check30303 : FifthStrict.CornerKernel.rawCheck f30303 t30303 c30303.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30303 : StrictCut c30303 := physical c30303 f30303 t30303 check30303
theorem check30404 : FifthStrict.CornerKernel.rawCheck f30404 t30404 c30404.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30404 : StrictCut c30404 := physical c30404 f30404 t30404 check30404
theorem check30550 : FifthStrict.CornerKernel.rawCheck f30550 t30550 c30550.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30550 : StrictCut c30550 := physical c30550 f30550 t30550 check30550
theorem check30559 : FifthStrict.CornerKernel.rawCheck f30559 t30559 c30559.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30559 : StrictCut c30559 := physical c30559 f30559 t30559 check30559
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30232
  · exact area30248
  · exact area30272
  · exact area30295
  · exact area30303
  · exact area30404
  · exact area30550
  · exact area30559
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0688
