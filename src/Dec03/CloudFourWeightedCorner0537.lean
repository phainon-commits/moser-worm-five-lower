import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0537
def c19607 : Cut := ⟨19607,[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f19607 : AnnotatedLeaf := [⟨⟨35075665965484453,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨27204559588737208,[4, 0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9763827420621125,[2, 7, 10, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13541063085148,[4, 0, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t19607 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (2,3) .done .done)))
def c19617 : Cut := ⟨19617,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f19617 : AnnotatedLeaf := [⟨⟨47698494877491336,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2082016631831188,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10757885854489619,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11519196674115791,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t19617 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c19629 : Cut := ⟨19629,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-16318180760227671,-14958332363542032),(-10225422953944712,-9687242798473938),(-4079545190056918,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f19629 : AnnotatedLeaf := [⟨⟨8291677434007532,[4, 0, 9, 6, 2, 7, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7784469650066893,[4, 0, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18352628353099921,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 12, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨37628818600753588,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19629 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c19682 : Cut := ⟨19682,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f19682 : AnnotatedLeaf := [⟨⟨1473536797304618,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2120673078992322,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34870308704929720,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33593075456701273,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19682 : CornerProof.Search := (.branch (2,3) (.branch (0,1) (.branch (1,1) .done .done) .done) .done)
def c19747 : Cut := ⟨19747,[(0,4716158501352293),(435065621749749076,438602740625763297),(0,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,6458161865649291)]⟩
def f19747 : AnnotatedLeaf := [⟨⟨17149533866340405,[8, 9, 6, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21693344729660608,[0, 6, 10, 1, 11, 7, 8, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27616716317293046,[8, 0, 6, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5597999124633875,[9, 6, 10, 1, 7, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t19747 : CornerProof.Search := (.branch (1,1) (.branch (1,0) (.branch (1,3) .done .done) .done) .done)
def c19804 : Cut := ⟨19804,[(66026219018932111,67205258644270184),(342216251254375798,343100530973379353),(0,10611356628042660),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f19804 : AnnotatedLeaf := [⟨⟨17705562705559937,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6278519840033059,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18132071533039347,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29941439959295591,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t19804 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done (.branch (1,0) .done .done)))
def c19919 : Cut := ⟨19919,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,226375608064910089),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]⟩
def f19919 : AnnotatedLeaf := [⟨⟨886741616921869,[0, 11, 6, 2, 7, 9, 3, 1, 4, 10]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨28410794174125149,[0, 11, 6, 2, 9, 3, 8, 4, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨31991135917931145,[0, 11, 6, 2, 7, 3, 1, 8, 5, 10]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10768922328949771,[0, 6, 2, 7, 9, 3, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t19919 : CornerProof.Search := (.branch (0,0) (.branch (1,3) (.branch (2,3) .done .done) .done) .done)
def c19979 : Cut := ⟨19979,[(56593902016227524,58951981266903670),(84890853024341283,99039328528398163),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(0,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f19979 : AnnotatedLeaf := [⟨⟨3047739782862479,[0, 8, 2, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨3167881913805075,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39917615017003324,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨25924357324257057,[0, 9, 2, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩]
def t19979 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (0,0) .done .done) .done))
def cuts : List Cut := [c19607,c19617,c19629,c19682,c19747,c19804,c19919,c19979]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19607,t19607,c19607.box),(f19617,t19617,c19617.box),(f19629,t19629,c19629.box),(f19682,t19682,c19682.box),(f19747,t19747,c19747.box),(f19804,t19804,c19804.box),(f19919,t19919,c19919.box),(f19979,t19979,c19979.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19607 : FifthStrict.CornerKernel.rawCheck f19607 t19607 c19607.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19607 : StrictCut c19607 := physical c19607 f19607 t19607 check19607
theorem check19617 : FifthStrict.CornerKernel.rawCheck f19617 t19617 c19617.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19617 : StrictCut c19617 := physical c19617 f19617 t19617 check19617
theorem check19629 : FifthStrict.CornerKernel.rawCheck f19629 t19629 c19629.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19629 : StrictCut c19629 := physical c19629 f19629 t19629 check19629
theorem check19682 : FifthStrict.CornerKernel.rawCheck f19682 t19682 c19682.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19682 : StrictCut c19682 := physical c19682 f19682 t19682 check19682
theorem check19747 : FifthStrict.CornerKernel.rawCheck f19747 t19747 c19747.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19747 : StrictCut c19747 := physical c19747 f19747 t19747 check19747
theorem check19804 : FifthStrict.CornerKernel.rawCheck f19804 t19804 c19804.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19804 : StrictCut c19804 := physical c19804 f19804 t19804 check19804
theorem check19919 : FifthStrict.CornerKernel.rawCheck f19919 t19919 c19919.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19919 : StrictCut c19919 := physical c19919 f19919 t19919 check19919
theorem check19979 : FifthStrict.CornerKernel.rawCheck f19979 t19979 c19979.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19979 : StrictCut c19979 := physical c19979 f19979 t19979 check19979
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19607
  · exact area19617
  · exact area19629
  · exact area19682
  · exact area19747
  · exact area19804
  · exact area19919
  · exact area19979
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0537
