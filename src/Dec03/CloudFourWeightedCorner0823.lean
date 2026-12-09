import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0823
def c29869 : Cut := ⟨29869,[(56593902016227524,58951981266903670),(339563412097365133,367860363105478894),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f29869 : AnnotatedLeaf := [⟨⟨46252217806406117,[2, 7, 10, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19548641864659876,[0, 9, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6256734366861942,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t29869 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) (.branch (1,3) .done .done) .done))))
def c30100 : Cut := ⟨30100,[(68384298269608258,69563337894946331),(344869090411386463,346637649849393573),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(-5439393586742557,-2719696793371279),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f30100 : AnnotatedLeaf := [⟨⟨6446259896669264,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22789129173881397,[0, 6, 2, 7, 1, 8, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨42822204967377274,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t30100 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (2,0) .done (.branch (1,3) (.branch (1,0) .done .done) .done))) .done)
def c30235 : Cut := ⟨30235,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30235 : AnnotatedLeaf := [⟨⟨23337075078899349,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8928515316412930,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨39792003642615655,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t30235 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) .done (.branch (1,1) .done (.branch (1,3) .done (.branch (2,0) .done .done)))))
def c30246 : Cut := ⟨30246,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,14148475504056880),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-385513172134497)]⟩
def f30246 : AnnotatedLeaf := [⟨⟨1396712880254745,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨58653521329074758,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12007359828598432,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t30246 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done (.branch (2,3) (.branch (0,0) .done .done) .done))) .done)
def c30289 : Cut := ⟨30289,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-3229080932824647,0)]⟩
def f30289 : AnnotatedLeaf := [⟨⟨42507555467005090,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12035781373306983,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17514257197615861,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t30289 : CornerProof.Search := (.branch (2,0) (.branch (0,0) (.branch (1,0) .done (.branch (2,1) (.branch (2,3) .done .done) .done)) .done) .done)
def c30413 : Cut := ⟨30413,[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,9518938776799473),(-2152720621883098,0)]⟩
def f30413 : AnnotatedLeaf := [⟨⟨35539620098203870,[0, 9, 6, 2, 10, 11, 8, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨8472271355191796,[0, 9, 2, 7, 10, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28045702584532268,[0, 9, 6, 2, 7, 10, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t30413 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (1,0) .done (.branch (1,3) (.branch (2,3) .done .done) .done)) .done))
def c30434 : Cut := ⟨30434,[(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5739204338832103),(-15965961078842457,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f30434 : AnnotatedLeaf := [⟨⟨33270048972791804,[2, 6, 1, 11, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30432244882875968,[0, 9, 5, 10, 1, 7, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8355300182260163,[0, 5, 6, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t30434 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) (.branch (2,1) (.branch (0,0) .done (.branch (1,3) .done .done)) .done) .done))
def c30457 : Cut := ⟨30457,[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]⟩
def f30457 : AnnotatedLeaf := [⟨⟨14498951546636169,[4, 9, 2, 10, 1, 7]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨49539646773736846,[5, 6, 10, 1, 7, 4, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8018995717554919,[5, 6, 10, 1, 7, 12, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t30457 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (1,0) (.branch (0,1) (.branch (1,1) .done .done) .done) .done)))
def cuts : List Cut := [c29869,c30100,c30235,c30246,c30289,c30413,c30434,c30457]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29869,t29869,c29869.box),(f30100,t30100,c30100.box),(f30235,t30235,c30235.box),(f30246,t30246,c30246.box),(f30289,t30289,c30289.box),(f30413,t30413,c30413.box),(f30434,t30434,c30434.box),(f30457,t30457,c30457.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29869 : FifthStrict.CornerKernel.rawCheck f29869 t29869 c29869.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29869 : StrictCut c29869 := physical c29869 f29869 t29869 check29869
theorem check30100 : FifthStrict.CornerKernel.rawCheck f30100 t30100 c30100.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30100 : StrictCut c30100 := physical c30100 f30100 t30100 check30100
theorem check30235 : FifthStrict.CornerKernel.rawCheck f30235 t30235 c30235.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30235 : StrictCut c30235 := physical c30235 f30235 t30235 check30235
theorem check30246 : FifthStrict.CornerKernel.rawCheck f30246 t30246 c30246.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30246 : StrictCut c30246 := physical c30246 f30246 t30246 check30246
theorem check30289 : FifthStrict.CornerKernel.rawCheck f30289 t30289 c30289.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30289 : StrictCut c30289 := physical c30289 f30289 t30289 check30289
theorem check30413 : FifthStrict.CornerKernel.rawCheck f30413 t30413 c30413.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30413 : StrictCut c30413 := physical c30413 f30413 t30413 check30413
theorem check30434 : FifthStrict.CornerKernel.rawCheck f30434 t30434 c30434.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30434 : StrictCut c30434 := physical c30434 f30434 t30434 check30434
theorem check30457 : FifthStrict.CornerKernel.rawCheck f30457 t30457 c30457.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30457 : StrictCut c30457 := physical c30457 f30457 t30457 check30457
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29869
  · exact area30100
  · exact area30235
  · exact area30246
  · exact area30289
  · exact area30413
  · exact area30434
  · exact area30457
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0823
