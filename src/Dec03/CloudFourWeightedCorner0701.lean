import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0701
def c11841 : Cut := ⟨11841,[(61310060517579817,62489100142917890),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f11841 : AnnotatedLeaf := [⟨⟨4491511965970633,[8, 1, 4, 12, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨6338171992402897,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5550469287088111,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨55677440792466292,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t11841 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (2,3) .done .done))))
def c11843 : Cut := ⟨11843,[(61310060517579817,62489100142917890),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f11843 : AnnotatedLeaf := [⟨⟨4491511965970633,[8, 1, 4, 12, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨6338171992402897,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5550469287088111,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨55677440792466292,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t11843 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (2,3) .done .done))))
def c11905 : Cut := ⟨11905,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-2719696793371279,0),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f11905 : AnnotatedLeaf := [⟨⟨37466777645008917,[0, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13178379762876769,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6761135657886727,[9, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨14651300972155521,[0, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t11905 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done (.branch (1,3) (.branch (0,1) .done .done) .done)) .done)
def c12171 : Cut := ⟨12171,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f12171 : AnnotatedLeaf := [⟨⟨1737368400057494,[6, 2, 7, 10, 1, 4, 0]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2865326848246593,[4, 0, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨60948056398709601,[4, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6506842390914246,[4, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t12171 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (1,3) (.branch (0,1) .done .done) .done)) .done)
def c12321 : Cut := ⟨12321,[(66026219018932111,68384298269608258),(342658391113877575,343100530973379353),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-5381801554707744),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f12321 : AnnotatedLeaf := [⟨⟨177923746507323,[4, 0, 6, 2, 1, 11, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨15139815430935654,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1434542181772647,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨55305312678712310,[4, 0, 6, 2, 7, 1, 8]⟩,(.rotate 1 .terminal)⟩]
def t12321 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (0,1) (.branch (1,1) .done .done) .done) .done))
def c12485 : Cut := ⟨12485,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(13950979268538799,16318180760227669),(-14385491604619088,-12916323731298583),(10878787173485113,13086309036785936),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-4305441243766195,0)]⟩
def f12485 : AnnotatedLeaf := [⟨⟨20702632363222917,[0, 9, 2, 5, 3, 1, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨22493810708376956,[0, 9, 2, 5, 10, 1, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15080110093782896,[0, 2, 5, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13781040872545165,[0, 9, 2, 5, 11, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t12485 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done)))
def c12488 : Cut := ⟨12488,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-15069044353181680),(5439393586742556,10878787173485113),(-4305441243766195,0)]⟩
def f12488 : AnnotatedLeaf := [⟨⟨10664978950654705,[0, 9, 5, 3, 1]⟩,.terminal⟩,⟨⟨45632340841105244,[0, 5, 11, 7]⟩,.terminal⟩,⟨⟨13879015335494105,[0, 2, 11, 1, 7, 12]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨1881258910673880,[5, 10, 1, 0, 8]⟩,.terminal⟩]
def t12488 : CornerProof.Search := (.branch (2,0) (.branch (0,1) .done (.branch (0,0) (.branch (0,3) .done .done) .done)) .done)
def c12637 : Cut := ⟨12637,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f12637 : AnnotatedLeaf := [⟨⟨2955265606302627,[0, 9, 2, 10, 1, 3, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24179420643040165,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2153069020350270,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42769838768234872,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t12637 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (2,0) .done (.branch (0,0) .done .done)) .done))
def cuts : List Cut := [c11841,c11843,c11905,c12171,c12321,c12485,c12488,c12637]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11841,t11841,c11841.box),(f11843,t11843,c11843.box),(f11905,t11905,c11905.box),(f12171,t12171,c12171.box),(f12321,t12321,c12321.box),(f12485,t12485,c12485.box),(f12488,t12488,c12488.box),(f12637,t12637,c12637.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11841 : FifthStrict.CornerKernel.rawCheck f11841 t11841 c11841.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11841 : StrictCut c11841 := physical c11841 f11841 t11841 check11841
theorem check11843 : FifthStrict.CornerKernel.rawCheck f11843 t11843 c11843.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11843 : StrictCut c11843 := physical c11843 f11843 t11843 check11843
theorem check11905 : FifthStrict.CornerKernel.rawCheck f11905 t11905 c11905.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11905 : StrictCut c11905 := physical c11905 f11905 t11905 check11905
theorem check12171 : FifthStrict.CornerKernel.rawCheck f12171 t12171 c12171.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12171 : StrictCut c12171 := physical c12171 f12171 t12171 check12171
theorem check12321 : FifthStrict.CornerKernel.rawCheck f12321 t12321 c12321.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12321 : StrictCut c12321 := physical c12321 f12321 t12321 check12321
theorem check12485 : FifthStrict.CornerKernel.rawCheck f12485 t12485 c12485.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12485 : StrictCut c12485 := physical c12485 f12485 t12485 check12485
theorem check12488 : FifthStrict.CornerKernel.rawCheck f12488 t12488 c12488.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12488 : StrictCut c12488 := physical c12488 f12488 t12488 check12488
theorem check12637 : FifthStrict.CornerKernel.rawCheck f12637 t12637 c12637.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12637 : StrictCut c12637 := physical c12637 f12637 t12637 check12637
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11841
  · exact area11843
  · exact area11905
  · exact area12171
  · exact area12321
  · exact area12485
  · exact area12488
  · exact area12637
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0701
