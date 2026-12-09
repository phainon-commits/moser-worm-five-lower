import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0659
def c29152 : Cut := ⟨29152,[(63668139768255964,66026219018932111),(148558992792597245,162707468296654125),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-13598483966856393),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]⟩
def f29152 : AnnotatedLeaf := [⟨⟨19810185226005124,[4, 7, 2, 10, 1, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨52247408811922811,[4, 9, 8, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t29152 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (1,1) (.branch (1,3) .done .done) .done)))
def c29706 : Cut := ⟨29706,[(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f29706 : AnnotatedLeaf := [⟨⟨35801489825361849,[0, 9, 2, 1, 5]⟩,.terminal⟩,⟨⟨36256104212566086,[0, 9, 6, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t29706 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done)
def c29841 : Cut := ⟨29841,[(63668139768255964,66026219018932111),(311266461089251372,339563412097365133),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]⟩
def f29841 : AnnotatedLeaf := [⟨⟨41691784455315086,[0, 6, 2, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨30365809582612849,[0, 2, 10, 11, 5]⟩,.terminal⟩]
def t29841 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (2,1) .done (.branch (0,0) .done .done))) .done)
def c29875 : Cut := ⟨29875,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f29875 : AnnotatedLeaf := [⟨⟨34113834896179844,[0, 2, 3, 5, 10]⟩,.terminal⟩,⟨⟨37943759141748091,[0, 2, 12, 3, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t29875 : CornerProof.Search := (.branch (0,0) (.branch (2,1) (.branch (2,3) .done (.branch (0,1) .done .done)) .done) .done)
def c29879 : Cut := ⟨29879,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f29879 : AnnotatedLeaf := [⟨⟨34113834896179844,[0, 2, 3, 5, 10]⟩,.terminal⟩,⟨⟨37943759141748091,[0, 2, 12, 3, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t29879 : CornerProof.Search := (.branch (0,0) (.branch (2,3) .done (.branch (2,1) (.branch (0,1) .done .done) .done)) .done)
def c29900 : Cut := ⟨29900,[(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f29900 : AnnotatedLeaf := [⟨⟨43668489776068954,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28389104261858981,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t29900 : CornerProof.Search := (.branch (2,3) (.branch (1,3) (.branch (2,1) (.branch (1,1) .done .done) .done) .done) .done)
def c30080 : Cut := ⟨30080,[(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1614540466412322,2152720621883097)]⟩
def f30080 : AnnotatedLeaf := [⟨⟨6911163892129335,[4, 12, 2, 6, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨65146430145798600,[8, 12, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t30080 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (1,1) .done (.branch (2,1) .done .done))) .done)
def c30185 : Cut := ⟨30185,[(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f30185 : AnnotatedLeaf := [⟨⟨36028797018963968,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36028797018963968,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t30185 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (0,1) .done (.branch (1,3) .done .done))) .done)
def cuts : List Cut := [c29152,c29706,c29841,c29875,c29879,c29900,c30080,c30185]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29152,t29152,c29152.box),(f29706,t29706,c29706.box),(f29841,t29841,c29841.box),(f29875,t29875,c29875.box),(f29879,t29879,c29879.box),(f29900,t29900,c29900.box),(f30080,t30080,c30080.box),(f30185,t30185,c30185.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29152 : FifthStrict.CornerKernel.rawCheck f29152 t29152 c29152.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29152 : StrictCut c29152 := physical c29152 f29152 t29152 check29152
theorem check29706 : FifthStrict.CornerKernel.rawCheck f29706 t29706 c29706.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29706 : StrictCut c29706 := physical c29706 f29706 t29706 check29706
theorem check29841 : FifthStrict.CornerKernel.rawCheck f29841 t29841 c29841.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29841 : StrictCut c29841 := physical c29841 f29841 t29841 check29841
theorem check29875 : FifthStrict.CornerKernel.rawCheck f29875 t29875 c29875.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29875 : StrictCut c29875 := physical c29875 f29875 t29875 check29875
theorem check29879 : FifthStrict.CornerKernel.rawCheck f29879 t29879 c29879.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29879 : StrictCut c29879 := physical c29879 f29879 t29879 check29879
theorem check29900 : FifthStrict.CornerKernel.rawCheck f29900 t29900 c29900.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29900 : StrictCut c29900 := physical c29900 f29900 t29900 check29900
theorem check30080 : FifthStrict.CornerKernel.rawCheck f30080 t30080 c30080.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30080 : StrictCut c30080 := physical c30080 f30080 t30080 check30080
theorem check30185 : FifthStrict.CornerKernel.rawCheck f30185 t30185 c30185.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30185 : StrictCut c30185 := physical c30185 f30185 t30185 check30185
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29152
  · exact area29706
  · exact area29841
  · exact area29875
  · exact area29879
  · exact area29900
  · exact area30080
  · exact area30185
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0659
