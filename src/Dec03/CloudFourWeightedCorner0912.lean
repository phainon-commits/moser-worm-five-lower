import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0912
def c20838 : Cut := ⟨20838,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]⟩
def f20838 : AnnotatedLeaf := [⟨⟨45434614848697511,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26622979189230424,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t20838 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (2,0) (.branch (0,1) (.branch (0,3) .done (.branch (1,3) .done .done)) .done) .done) .done))
def c21044 : Cut := ⟨21044,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f21044 : AnnotatedLeaf := [⟨⟨42767302196809549,[0, 2, 10, 1, 7]⟩,.terminal⟩,⟨⟨29290291841118386,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t21044 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (0,0) .done (.branch (0,3) .done .done)))) .done) .done)
def c21294 : Cut := ⟨21294,[(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]⟩
def f21294 : AnnotatedLeaf := [⟨⟨27055242463685601,[0, 8, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨45002351574242334,[0, 2, 1, 11, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩]
def t21294 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (1,0) .done (.branch (0,3) (.branch (2,3) (.branch (1,1) .done .done) .done) .done)) .done) .done)
def c21585 : Cut := ⟨21585,[(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-20397725950284588,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]⟩
def f21585 : AnnotatedLeaf := [⟨⟨35480363428149566,[4, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36577230609778369,[4, 2, 7, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t21585 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,0) (.branch (0,0) .done (.branch (1,0) (.branch (2,3) .done .done) .done)) .done)) .done)
def c27620 : Cut := ⟨27620,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f27620 : AnnotatedLeaf := [⟨⟨29230142557128760,[0, 2, 5, 1, 7, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨42827451480799175,[0, 5, 1, 7, 4, 10]⟩,(.rotate 1 .terminal)⟩]
def t27620 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (0,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done .done)) .done)) .done))
def c27778 : Cut := ⟨27778,[(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f27778 : AnnotatedLeaf := [⟨⟨40129425360316457,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31928168677611478,[0, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t27778 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (1,3) (.branch (2,0) .done (.branch (0,3) .done .done)) .done) .done)))
def c28475 : Cut := ⟨28475,[(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f28475 : AnnotatedLeaf := [⟨⟨44536203360306011,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨27521390677621924,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t28475 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (2,1) .done (.branch (1,3) .done .done))) .done)) .done)
def c28659 : Cut := ⟨28659,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]⟩
def f28659 : AnnotatedLeaf := [⟨⟨40466834539995897,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31590759497932038,[0, 6, 2, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩]
def t28659 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,1) (.branch (1,3) (.branch (2,0) (.branch (2,3) .done .done) .done) .done) .done) .done))
def cuts : List Cut := [c20838,c21044,c21294,c21585,c27620,c27778,c28475,c28659]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20838,t20838,c20838.box),(f21044,t21044,c21044.box),(f21294,t21294,c21294.box),(f21585,t21585,c21585.box),(f27620,t27620,c27620.box),(f27778,t27778,c27778.box),(f28475,t28475,c28475.box),(f28659,t28659,c28659.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20838 : FifthStrict.CornerKernel.rawCheck f20838 t20838 c20838.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20838 : StrictCut c20838 := physical c20838 f20838 t20838 check20838
theorem check21044 : FifthStrict.CornerKernel.rawCheck f21044 t21044 c21044.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21044 : StrictCut c21044 := physical c21044 f21044 t21044 check21044
theorem check21294 : FifthStrict.CornerKernel.rawCheck f21294 t21294 c21294.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21294 : StrictCut c21294 := physical c21294 f21294 t21294 check21294
theorem check21585 : FifthStrict.CornerKernel.rawCheck f21585 t21585 c21585.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21585 : StrictCut c21585 := physical c21585 f21585 t21585 check21585
theorem check27620 : FifthStrict.CornerKernel.rawCheck f27620 t27620 c27620.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27620 : StrictCut c27620 := physical c27620 f27620 t27620 check27620
theorem check27778 : FifthStrict.CornerKernel.rawCheck f27778 t27778 c27778.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27778 : StrictCut c27778 := physical c27778 f27778 t27778 check27778
theorem check28475 : FifthStrict.CornerKernel.rawCheck f28475 t28475 c28475.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28475 : StrictCut c28475 := physical c28475 f28475 t28475 check28475
theorem check28659 : FifthStrict.CornerKernel.rawCheck f28659 t28659 c28659.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28659 : StrictCut c28659 := physical c28659 f28659 t28659 check28659
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20838
  · exact area21044
  · exact area21294
  · exact area21585
  · exact area27620
  · exact area27778
  · exact area28475
  · exact area28659
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0912
