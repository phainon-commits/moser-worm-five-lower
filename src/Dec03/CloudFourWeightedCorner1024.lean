import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1024
def c20074 : Cut := ⟨20074,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]⟩
def f20074 : AnnotatedLeaf := [⟨⟨16092672628575896,[0, 8, 5, 12, 1, 3, 7, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18008873853747096,[0, 2, 12, 1, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7845840958793808,[11, 5, 12, 1, 4]⟩,.terminal⟩,⟨⟨16617667541374422,[11, 5, 1, 7]⟩,.terminal⟩,⟨⟨13492539055436712,[0, 5, 1, 7, 10]⟩,.terminal⟩]
def t20074 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (1,0) .done (.branch (0,0) .done (.branch (2,0) .done .done))) (.branch (2,0) (.branch (0,1) .done .done) (.branch (1,0) .done .done))))
def c21860 : Cut := ⟨21860,[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,14148475504056880),(-16318180760227671,-14958332363542032),(-9785642487164311,-8610882487532389),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-6354136640592377,-774500240877562)]⟩
def f21860 : AnnotatedLeaf := [⟨⟨8390481518306128,[0, 6, 2, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10633935119290199,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨35483213917937733,[2, 1, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨9210872935803829,[0, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8339090546590045,[0, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t21860 : CornerProof.Search := (.branch (0,0) (.branch (1,3) .done (.branch (1,0) .done (.branch (2,0) (.branch (1,1) .done (.branch (2,2) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)) .done))) .done)
def c26582 : Cut := ⟨26582,[(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26582 : AnnotatedLeaf := [⟨⟨27067379367489570,[2, 7, 10, 1, 8, 4, 12, 9]⟩,(.rotate 6 .terminal)⟩,⟨⟨2051919183577764,[9, 2, 7, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨5239344777398014,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8803691540331788,[0, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28895259169130797,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t26582 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done (.branch (1,3) (.branch (0,1) (.branch (0,0) .done (.branch (1,1) (.branch (2,2) (.branch (2,3) .done .done) .done) .done)) .done) .done)) .done)
def c27537 : Cut := ⟨27537,[(70742377520284405,75458536021636699),(83122293586334172,84890853024341283),(0,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-13992684042240132,-12916323731298583),(0,8159090380113834),(-4305441243766195,0)]⟩
def f27537 : AnnotatedLeaf := [⟨⟨8512056514627743,[0, 9, 5, 11, 7, 4]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨20915525825147561,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨477454555321487,[0, 9, 5, 11, 7]⟩,.terminal⟩,⟨⟨17687835960948127,[0, 9, 5, 11, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24464721181883016,[0, 5, 10, 3, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t27537 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) (.branch (1,0) (.branch (0,0) (.branch (1,1) .done (.branch (2,2) (.branch (0,3) .done .done) .done)) .done) (.branch (0,0) .done .done)) .done))
def c28644 : Cut := ⟨28644,[(0,2358079250676146),(435065621749749076,436834181187756186),(0,14148475504056880),(-19037877553598949,-17678029156913310),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(9604288655065593,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f28644 : AnnotatedLeaf := [⟨⟨34173835563236728,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8155888853054840,[8, 0, 2, 6, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15005143087322949,[2, 6, 10, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6880610816858296,[8, 9, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7842115717455119,[8, 9, 6, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t28644 : CornerProof.Search := (.branch (2,0) (.branch (0,3) (.branch (1,0) (.branch (0,0) (.branch (2,2) (.branch (1,1) .done .done) .done) (.branch (2,2) (.branch (2,3) .done .done) .done)) .done) .done) .done)
def c29310 : Cut := ⟨29310,[(14148475504056880,16506554754733027),(141484755040568805,169781706048682566),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,2719696793371278),(0,2152720621883097)]⟩
def f29310 : AnnotatedLeaf := [⟨⟨43425453721518362,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨664995901815184,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18181708713154096,[0, 9, 2, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2979177204266527,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨6806258497173764,[0, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t29310 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) (.branch (2,0) (.branch (1,3) .done (.branch (1,1) .done (.branch (2,3) (.branch (1,2) (.branch (0,0) .done .done) .done) .done))) .done) .done))
def c31134 : Cut := ⟨31134,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,14148475504056880),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f31134 : AnnotatedLeaf := [⟨⟨7119334750482801,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨8899198323990629,[0, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨12477566842641490,[4, 9, 2, 1, 8]⟩,.terminal⟩,⟨⟨18137747851877613,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25423746268935401,[0, 6, 2, 1, 4]⟩,.terminal⟩]
def t31134 : CornerProof.Search := (.branch (1,3) (.branch (2,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (2,3) (.branch (1,1) .done .done) .done) (.branch (2,3) (.branch (1,1) .done .done) .done)))) .done)
def c31136 : Cut := ⟨31136,[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(0,14148475504056880),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f31136 : AnnotatedLeaf := [⟨⟨13046090090673665,[0, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨9874476602303742,[4, 9, 2, 7, 1, 3]⟩,(.rotate 1 .terminal)⟩,⟨⟨6911355493271882,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2163906986896733,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨40061764864781912,[4, 0, 6, 2, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t31136 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (2,1) .done (.branch (1,0) (.branch (1,1) (.branch (2,0) (.branch (2,3) .done .done) .done) (.branch (0,3) .done .done)) .done)) .done) .done)
def cuts : List Cut := [c20074,c21860,c26582,c27537,c28644,c29310,c31134,c31136]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20074,t20074,c20074.box),(f21860,t21860,c21860.box),(f26582,t26582,c26582.box),(f27537,t27537,c27537.box),(f28644,t28644,c28644.box),(f29310,t29310,c29310.box),(f31134,t31134,c31134.box),(f31136,t31136,c31136.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20074 : FifthStrict.CornerKernel.rawCheck f20074 t20074 c20074.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20074 : StrictCut c20074 := physical c20074 f20074 t20074 check20074
theorem check21860 : FifthStrict.CornerKernel.rawCheck f21860 t21860 c21860.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21860 : StrictCut c21860 := physical c21860 f21860 t21860 check21860
theorem check26582 : FifthStrict.CornerKernel.rawCheck f26582 t26582 c26582.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26582 : StrictCut c26582 := physical c26582 f26582 t26582 check26582
theorem check27537 : FifthStrict.CornerKernel.rawCheck f27537 t27537 c27537.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27537 : StrictCut c27537 := physical c27537 f27537 t27537 check27537
theorem check28644 : FifthStrict.CornerKernel.rawCheck f28644 t28644 c28644.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28644 : StrictCut c28644 := physical c28644 f28644 t28644 check28644
theorem check29310 : FifthStrict.CornerKernel.rawCheck f29310 t29310 c29310.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29310 : StrictCut c29310 := physical c29310 f29310 t29310 check29310
theorem check31134 : FifthStrict.CornerKernel.rawCheck f31134 t31134 c31134.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31134 : StrictCut c31134 := physical c31134 f31134 t31134 check31134
theorem check31136 : FifthStrict.CornerKernel.rawCheck f31136 t31136 c31136.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31136 : StrictCut c31136 := physical c31136 f31136 t31136 check31136
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20074
  · exact area21860
  · exact area26582
  · exact area27537
  · exact area28644
  · exact area29310
  · exact area31134
  · exact area31136
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1024
