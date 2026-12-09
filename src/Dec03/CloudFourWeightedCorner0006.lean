import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0006
def c6040 : Cut := ⟨6040,[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]⟩
def f6040 : AnnotatedLeaf := [⟨⟨43479868287093166,[0, 9, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28577725750834769,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6040 : CornerProof.Search := (.branch (1,0) .done .done)
def c6041 : Cut := ⟨6041,[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]⟩
def f6041 : AnnotatedLeaf := [⟨⟨43479868287093166,[0, 9, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28577725750834769,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6041 : CornerProof.Search := (.branch (1,0) .done .done)
def c6226 : Cut := ⟨6226,[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6226 : AnnotatedLeaf := [⟨⟨30879116609543235,[4, 0, 9, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨41178477428384700,[5, 0, 9, 2, 7, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t6226 : CornerProof.Search := (.branch (1,0) .done .done)
def c6311 : Cut := ⟨6311,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7264993628395732,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6311 : AnnotatedLeaf := [⟨⟨43827474336904913,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28230119701023022,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t6311 : CornerProof.Search := (.branch (2,1) .done .done)
def c6621 : Cut := ⟨6621,[(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6621 : AnnotatedLeaf := [⟨⟨1771867126124656,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨70285726911803279,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t6621 : CornerProof.Search := (.branch (2,1) .done .done)
def c7308 : Cut := ⟨7308,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7308 : AnnotatedLeaf := [⟨⟨51960677233727088,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20096916804200847,[0, 6, 2, 10, 1, 8, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t7308 : CornerProof.Search := (.branch (1,1) .done .done)
def c7316 : Cut := ⟨7316,[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12661321994061521,-10763603109415486),(-21474466545178672,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7316 : AnnotatedLeaf := [⟨⟨39969401008398531,[2, 7, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32088193029529404,[0, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t7316 : CornerProof.Search := (.branch (2,0) .done .done)
def c7480 : Cut := ⟨7480,[(0,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f7480 : AnnotatedLeaf := [⟨⟨8407414972456966,[0, 2, 8, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨63650179065470969,[0, 2, 8, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t7480 : CornerProof.Search := (.branch (1,1) .done .done)
def cuts : List Cut := [c6040,c6041,c6226,c6311,c6621,c7308,c7316,c7480]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6040,t6040,c6040.box),(f6041,t6041,c6041.box),(f6226,t6226,c6226.box),(f6311,t6311,c6311.box),(f6621,t6621,c6621.box),(f7308,t7308,c7308.box),(f7316,t7316,c7316.box),(f7480,t7480,c7480.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6040 : FifthStrict.CornerKernel.rawCheck f6040 t6040 c6040.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6040 : StrictCut c6040 := physical c6040 f6040 t6040 check6040
theorem check6041 : FifthStrict.CornerKernel.rawCheck f6041 t6041 c6041.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6041 : StrictCut c6041 := physical c6041 f6041 t6041 check6041
theorem check6226 : FifthStrict.CornerKernel.rawCheck f6226 t6226 c6226.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6226 : StrictCut c6226 := physical c6226 f6226 t6226 check6226
theorem check6311 : FifthStrict.CornerKernel.rawCheck f6311 t6311 c6311.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6311 : StrictCut c6311 := physical c6311 f6311 t6311 check6311
theorem check6621 : FifthStrict.CornerKernel.rawCheck f6621 t6621 c6621.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6621 : StrictCut c6621 := physical c6621 f6621 t6621 check6621
theorem check7308 : FifthStrict.CornerKernel.rawCheck f7308 t7308 c7308.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7308 : StrictCut c7308 := physical c7308 f7308 t7308 check7308
theorem check7316 : FifthStrict.CornerKernel.rawCheck f7316 t7316 c7316.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7316 : StrictCut c7316 := physical c7316 f7316 t7316 check7316
theorem check7480 : FifthStrict.CornerKernel.rawCheck f7480 t7480 c7480.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7480 : StrictCut c7480 := physical c7480 f7480 t7480 check7480
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6040
  · exact area6041
  · exact area6226
  · exact area6311
  · exact area6621
  · exact area7308
  · exact area7316
  · exact area7480
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0006
