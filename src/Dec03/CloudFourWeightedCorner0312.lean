import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0312
def c6649 : Cut := ⟨6649,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6649 : AnnotatedLeaf := [⟨⟨14282462359626965,[7, 10, 1, 5, 12, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨1240246229323966,[0, 9, 7, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨30622775609863385,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25912109839113618,[0, 9, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t6649 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c6651 : Cut := ⟨6651,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6651 : AnnotatedLeaf := [⟨⟨14282462359626965,[7, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1240246229323966,[0, 9, 7, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨30622775609863385,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25912109839113618,[0, 9, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t6651 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c6652 : Cut := ⟨6652,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-11839963420357035,-11301783264886261),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6652 : AnnotatedLeaf := [⟨⟨14282462359626965,[7, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1240246229323966,[0, 9, 7, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨30622775609863385,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25912109839113618,[0, 9, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t6652 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c6653 : Cut := ⟨6653,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-11301783264886261,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6653 : AnnotatedLeaf := [⟨⟨14282462359626965,[7, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1240246229323966,[0, 9, 7, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨30622775609863385,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25912109839113618,[0, 9, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t6653 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c6747 : Cut := ⟨6747,[(67794778456939221,68384298269608258),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f6747 : AnnotatedLeaf := [⟨⟨6607583086719723,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19012113000562716,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7016119164552497,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨39421778786092997,[2, 7, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t6747 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c7019 : Cut := ⟨7019,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-18357953355256130),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f7019 : AnnotatedLeaf := [⟨⟨4033531552376102,[4, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17848933737156600,[4, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37640026655103030,[4, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12535102093292202,[4, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t7019 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done .done))
def c7128 : Cut := ⟨7128,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7128 : AnnotatedLeaf := [⟨⟨29671593318938960,[0, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14941140250266912,[0, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19186008799620913,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8258851669101148,[0, 7, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t7128 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def c7133 : Cut := ⟨7133,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7133 : AnnotatedLeaf := [⟨⟨15233189622078230,[9, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19809581042888697,[9, 8, 5, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨66299039419091,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 2 true (.side 8 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨36948524333541916,[0, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t7133 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done .done))
def cuts : List Cut := [c6649,c6651,c6652,c6653,c6747,c7019,c7128,c7133]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6649,t6649,c6649.box),(f6651,t6651,c6651.box),(f6652,t6652,c6652.box),(f6653,t6653,c6653.box),(f6747,t6747,c6747.box),(f7019,t7019,c7019.box),(f7128,t7128,c7128.box),(f7133,t7133,c7133.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6649 : FifthStrict.CornerKernel.rawCheck f6649 t6649 c6649.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6649 : StrictCut c6649 := physical c6649 f6649 t6649 check6649
theorem check6651 : FifthStrict.CornerKernel.rawCheck f6651 t6651 c6651.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6651 : StrictCut c6651 := physical c6651 f6651 t6651 check6651
theorem check6652 : FifthStrict.CornerKernel.rawCheck f6652 t6652 c6652.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6652 : StrictCut c6652 := physical c6652 f6652 t6652 check6652
theorem check6653 : FifthStrict.CornerKernel.rawCheck f6653 t6653 c6653.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6653 : StrictCut c6653 := physical c6653 f6653 t6653 check6653
theorem check6747 : FifthStrict.CornerKernel.rawCheck f6747 t6747 c6747.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6747 : StrictCut c6747 := physical c6747 f6747 t6747 check6747
theorem check7019 : FifthStrict.CornerKernel.rawCheck f7019 t7019 c7019.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7019 : StrictCut c7019 := physical c7019 f7019 t7019 check7019
theorem check7128 : FifthStrict.CornerKernel.rawCheck f7128 t7128 c7128.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7128 : StrictCut c7128 := physical c7128 f7128 t7128 check7128
theorem check7133 : FifthStrict.CornerKernel.rawCheck f7133 t7133 c7133.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7133 : StrictCut c7133 := physical c7133 f7133 t7133 check7133
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6649
  · exact area6651
  · exact area6652
  · exact area6653
  · exact area6747
  · exact area7019
  · exact area7128
  · exact area7133
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0312
