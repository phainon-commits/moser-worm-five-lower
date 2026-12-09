import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0310
def c6310 : Cut := ⟨6310,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f6310 : AnnotatedLeaf := [⟨⟨20838395571746619,[0, 6, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨28099416016464693,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2101481475569043,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21018300974147579,[2, 7, 10, 11, 4, 5, 0, 9, 6]⟩,(.cut 2 6 true (.side 11 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t6310 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c6314 : Cut := ⟨6314,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f6314 : AnnotatedLeaf := [⟨⟨3217995016097098,[0, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24252095122140652,[0, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13567034285823349,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31020469613866835,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.rotate 7 .terminal)⟩]
def t6314 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done .done) .done)
def c6377 : Cut := ⟨6377,[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f6377 : AnnotatedLeaf := [⟨⟨24459597886941796,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨814351549959402,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨248645320942839,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨46534999280083898,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t6377 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) .done .done))
def c6429 : Cut := ⟨6429,[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8681890923001124,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6429 : AnnotatedLeaf := [⟨⟨17776767606605283,[8, 9, 2, 6, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15266786300683249,[9, 2, 1, 11, 8, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33268422959913916,[9, 2, 6, 10, 1, 4, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5745617170725486,[8, 9, 2, 10, 1]⟩,.terminal⟩]
def t6429 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done .done))
def c6431 : Cut := ⟨6431,[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6431 : AnnotatedLeaf := [⟨⟨10180980568130690,[9, 2, 6, 1, 11, 8, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26180419893393545,[8, 9, 2, 6, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28139941639697188,[9, 2, 6, 10, 1, 4, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7556251936706511,[9, 2, 10, 1, 7, 8, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t6431 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c6461 : Cut := ⟨6461,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6461 : AnnotatedLeaf := [⟨⟨16825226342524130,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨53853814984774568,[6, 2, 7, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨222532585363571,[0, 6, 2, 10, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨1156020125265665,[9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t6461 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c6505 : Cut := ⟨6505,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6505 : AnnotatedLeaf := [⟨⟨591158916220091,[0, 6, 2, 10, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨23531934089387843,[9, 6, 2, 1, 3, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13373767604047906,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨34560733428272094,[0, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t6505 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done .done) .done)
def c6563 : Cut := ⟨6563,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6563 : AnnotatedLeaf := [⟨⟨25289469536519108,[9, 2, 10, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨1968045583217578,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨35552624296660275,[4, 0, 9, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9247454621530973,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t6563 : CornerProof.Search := (.branch (0,3) (.branch (2,0) .done .done) .done)
def cuts : List Cut := [c6310,c6314,c6377,c6429,c6431,c6461,c6505,c6563]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6310,t6310,c6310.box),(f6314,t6314,c6314.box),(f6377,t6377,c6377.box),(f6429,t6429,c6429.box),(f6431,t6431,c6431.box),(f6461,t6461,c6461.box),(f6505,t6505,c6505.box),(f6563,t6563,c6563.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6310 : FifthStrict.CornerKernel.rawCheck f6310 t6310 c6310.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6310 : StrictCut c6310 := physical c6310 f6310 t6310 check6310
theorem check6314 : FifthStrict.CornerKernel.rawCheck f6314 t6314 c6314.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6314 : StrictCut c6314 := physical c6314 f6314 t6314 check6314
theorem check6377 : FifthStrict.CornerKernel.rawCheck f6377 t6377 c6377.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6377 : StrictCut c6377 := physical c6377 f6377 t6377 check6377
theorem check6429 : FifthStrict.CornerKernel.rawCheck f6429 t6429 c6429.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6429 : StrictCut c6429 := physical c6429 f6429 t6429 check6429
theorem check6431 : FifthStrict.CornerKernel.rawCheck f6431 t6431 c6431.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6431 : StrictCut c6431 := physical c6431 f6431 t6431 check6431
theorem check6461 : FifthStrict.CornerKernel.rawCheck f6461 t6461 c6461.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6461 : StrictCut c6461 := physical c6461 f6461 t6461 check6461
theorem check6505 : FifthStrict.CornerKernel.rawCheck f6505 t6505 c6505.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6505 : StrictCut c6505 := physical c6505 f6505 t6505 check6505
theorem check6563 : FifthStrict.CornerKernel.rawCheck f6563 t6563 c6563.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6563 : StrictCut c6563 := physical c6563 f6563 t6563 check6563
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6310
  · exact area6314
  · exact area6377
  · exact area6429
  · exact area6431
  · exact area6461
  · exact area6505
  · exact area6563
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0310
