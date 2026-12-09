import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0295
def c31338 : Cut := ⟨31338,[(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f31338 : AnnotatedLeaf := [⟨⟨18310248904145612,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨38176603096760896,[0, 6, 2, 7, 1, 3, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨15570742037021427,[0, 6, 2, 1, 3, 8, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t31338 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) .done .done))
def c31467 : Cut := ⟨31467,[(66026219018932111,68384298269608258),(314803579965265592,332489174345336692),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-5381801554707744,-4305441243766195),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,0)]⟩
def f31467 : AnnotatedLeaf := [⟨⟨19044695479986933,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨42154237801905283,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨10858660756035718,[0, 9, 2, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩]
def t31467 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done .done) .done)
def c31480 : Cut := ⟨31480,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12458886992251069,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f31480 : AnnotatedLeaf := [⟨⟨17155303806125398,[9, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31076480918461239,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23825809313341298,[0, 6, 2, 7, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t31480 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done .done) .done)
def c31493 : Cut := ⟨31493,[(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-10575365615358326,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f31493 : AnnotatedLeaf := [⟨⟨11565919887434697,[4, 0, 2, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7004038636854444,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 2 4 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨53487635513638793,[4, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t31493 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done .done) .done)
def c31495 : Cut := ⟨31495,[(61310060517579817,63668139768255964),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(-8159090380113836,-2719696793371279),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f31495 : AnnotatedLeaf := [⟨⟨13071638470927783,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33120501290643835,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25865454276356317,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def t31495 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done .done))
def c31540 : Cut := ⟨31540,[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(-8159090380113836,-2719696793371279),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f31540 : AnnotatedLeaf := [⟨⟨18268192345270187,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6787172012167669,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨47002229680490078,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t31540 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c31559 : Cut := ⟨31559,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f31559 : AnnotatedLeaf := [⟨⟨30971709248787686,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16176409677743461,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24909475111396787,[2, 10, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t31559 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done .done) .done)
def c31666 : Cut := ⟨31666,[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,14148475504056880),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f31666 : AnnotatedLeaf := [⟨⟨4469241918014865,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28527158181297148,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 4 9 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨39061193938615921,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩]
def t31666 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done .done) .done)
def cuts : List Cut := [c31338,c31467,c31480,c31493,c31495,c31540,c31559,c31666]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31338,t31338,c31338.box),(f31467,t31467,c31467.box),(f31480,t31480,c31480.box),(f31493,t31493,c31493.box),(f31495,t31495,c31495.box),(f31540,t31540,c31540.box),(f31559,t31559,c31559.box),(f31666,t31666,c31666.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31338 : FifthStrict.CornerKernel.rawCheck f31338 t31338 c31338.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31338 : StrictCut c31338 := physical c31338 f31338 t31338 check31338
theorem check31467 : FifthStrict.CornerKernel.rawCheck f31467 t31467 c31467.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31467 : StrictCut c31467 := physical c31467 f31467 t31467 check31467
theorem check31480 : FifthStrict.CornerKernel.rawCheck f31480 t31480 c31480.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31480 : StrictCut c31480 := physical c31480 f31480 t31480 check31480
theorem check31493 : FifthStrict.CornerKernel.rawCheck f31493 t31493 c31493.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31493 : StrictCut c31493 := physical c31493 f31493 t31493 check31493
theorem check31495 : FifthStrict.CornerKernel.rawCheck f31495 t31495 c31495.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31495 : StrictCut c31495 := physical c31495 f31495 t31495 check31495
theorem check31540 : FifthStrict.CornerKernel.rawCheck f31540 t31540 c31540.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31540 : StrictCut c31540 := physical c31540 f31540 t31540 check31540
theorem check31559 : FifthStrict.CornerKernel.rawCheck f31559 t31559 c31559.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31559 : StrictCut c31559 := physical c31559 f31559 t31559 check31559
theorem check31666 : FifthStrict.CornerKernel.rawCheck f31666 t31666 c31666.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31666 : StrictCut c31666 := physical c31666 f31666 t31666 check31666
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31338
  · exact area31467
  · exact area31480
  · exact area31493
  · exact area31495
  · exact area31540
  · exact area31559
  · exact area31666
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0295
