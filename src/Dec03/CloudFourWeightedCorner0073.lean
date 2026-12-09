import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0073
def c30259 : Cut := ⟨30259,[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,14148475504056880),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-11839963420357035),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f30259 : AnnotatedLeaf := [⟨⟨16979839673532965,[0, 6, 2, 7, 1, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨43090399513333957,[0, 6, 2, 7, 1, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨11987354851061012,[0, 6, 2, 7, 1, 4]⟩,(.rotate 1 .terminal)⟩]
def t30259 : CornerProof.Search := (.branch (1,3) .done .done)
def c30326 : Cut := ⟨30326,[(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f30326 : AnnotatedLeaf := [⟨⟨15092730317767562,[0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31864315961711957,[0, 6, 2, 7, 10, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25100547758448416,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t30326 : CornerProof.Search := (.branch (2,0) .done .done)
def c30341 : Cut := ⟨30341,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f30341 : AnnotatedLeaf := [⟨⟨15504161468648728,[9, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19866599476665388,[9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36686833092613819,[9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t30341 : CornerProof.Search := (.branch (1,3) .done .done)
def c30407 : Cut := ⟨30407,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-4305441243766195),(8159090380113834,9518938776799473),(-2152720621883098,-1076360310941549)]⟩
def f30407 : AnnotatedLeaf := [⟨⟨1033105073989302,[0, 6, 2, 7, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨40470912423357691,[0, 6, 2, 10, 11, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30553576540580941,[0, 6, 2, 7, 10, 11, 4]⟩,(.rotate 6 .terminal)⟩]
def t30407 : CornerProof.Search := (.branch (1,0) .done .done)
def c30421 : Cut := ⟨30421,[(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(0,7074237752028440),(9518938776799473,10198862975142293),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f30421 : AnnotatedLeaf := [⟨⟨21540483695223587,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2461573160872523,[0, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨48055537181831825,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30421 : CornerProof.Search := (.branch (1,3) .done .done)
def c30426 : Cut := ⟨30426,[(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,215764251436867428),(-21757574346970227,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4349523918070777,16186307436802918),(-2719696793371279,0),(8610882487532388,10763603109415485)]⟩
def f30426 : AnnotatedLeaf := [⟨⟨10862821948834881,[2, 1, 9, 8, 4, 5]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24419868835951792,[2, 7, 12, 1, 9, 8, 4, 10, 11]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨36774903253141261,[0, 6, 7, 12, 1, 9, 8, 4, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal (.cut 2 4 true (.side 0 true) .terminal .terminal))⟩]
def t30426 : CornerProof.Search := (.branch (0,0) .done .done)
def c30436 : Cut := ⟨30436,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]⟩
def f30436 : AnnotatedLeaf := [⟨⟨20169691659529829,[10, 0, 6, 2, 1, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28780883778543798,[0, 6, 2, 7, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23107018599854308,[0, 6, 2, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t30436 : CornerProof.Search := (.branch (0,0) .done .done)
def c30439 : Cut := ⟨30439,[(58362461454234633,58951981266903670),(21222713256085320,28296951008113761),(0,3537118876014220),(-24477271140341506,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f30439 : AnnotatedLeaf := [⟨⟨3871511781564078,[4, 9, 2, 10, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35492992025907871,[4, 0, 2, 10, 1, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32693090230455985,[4, 9, 5, 6, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t30439 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c30259,c30326,c30341,c30407,c30421,c30426,c30436,c30439]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30259,t30259,c30259.box),(f30326,t30326,c30326.box),(f30341,t30341,c30341.box),(f30407,t30407,c30407.box),(f30421,t30421,c30421.box),(f30426,t30426,c30426.box),(f30436,t30436,c30436.box),(f30439,t30439,c30439.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30259 : FifthStrict.CornerKernel.rawCheck f30259 t30259 c30259.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30259 : StrictCut c30259 := physical c30259 f30259 t30259 check30259
theorem check30326 : FifthStrict.CornerKernel.rawCheck f30326 t30326 c30326.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30326 : StrictCut c30326 := physical c30326 f30326 t30326 check30326
theorem check30341 : FifthStrict.CornerKernel.rawCheck f30341 t30341 c30341.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30341 : StrictCut c30341 := physical c30341 f30341 t30341 check30341
theorem check30407 : FifthStrict.CornerKernel.rawCheck f30407 t30407 c30407.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30407 : StrictCut c30407 := physical c30407 f30407 t30407 check30407
theorem check30421 : FifthStrict.CornerKernel.rawCheck f30421 t30421 c30421.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30421 : StrictCut c30421 := physical c30421 f30421 t30421 check30421
theorem check30426 : FifthStrict.CornerKernel.rawCheck f30426 t30426 c30426.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30426 : StrictCut c30426 := physical c30426 f30426 t30426 check30426
theorem check30436 : FifthStrict.CornerKernel.rawCheck f30436 t30436 c30436.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30436 : StrictCut c30436 := physical c30436 f30436 t30436 check30436
theorem check30439 : FifthStrict.CornerKernel.rawCheck f30439 t30439 c30439.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30439 : StrictCut c30439 := physical c30439 f30439 t30439 check30439
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30259
  · exact area30326
  · exact area30341
  · exact area30407
  · exact area30421
  · exact area30426
  · exact area30436
  · exact area30439
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0073
