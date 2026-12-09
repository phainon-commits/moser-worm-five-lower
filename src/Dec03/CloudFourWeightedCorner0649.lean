import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0649
def c9259 : Cut := ⟨9259,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(0,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f9259 : AnnotatedLeaf := [⟨⟨34999378555600833,[2, 7, 10, 1, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨37058215482327102,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t9259 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (2,1) .done (.branch (0,3) .done .done))) .done)
def c9654 : Cut := ⟨9654,[(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-5434745151351169),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f9654 : AnnotatedLeaf := [⟨⟨39690312867432788,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32367281170495147,[2, 7, 1, 3, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t9654 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done .done))) .done)
def c9691 : Cut := ⟨9691,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8853022664809620),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f9691 : AnnotatedLeaf := [⟨⟨39469201329881238,[4, 6, 2, 10, 1, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨32588392708046697,[4, 6, 2, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t9691 : CornerProof.Search := (.branch (1,1) (.branch (2,0) (.branch (2,1) .done (.branch (2,3) .done .done)) .done) .done)
def c9702 : Cut := ⟨9702,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def f9702 : AnnotatedLeaf := [⟨⟨39469201329881238,[4, 6, 2, 10, 1, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨32588392708046697,[4, 6, 2, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t9702 : CornerProof.Search := (.branch (1,1) (.branch (2,0) (.branch (2,3) .done (.branch (2,1) .done .done)) .done) .done)
def c10120 : Cut := ⟨10120,[(14148475504056880,16506554754733027),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f10120 : AnnotatedLeaf := [⟨⟨42532458499447004,[0, 2, 3, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29525135538480931,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t10120 : CornerProof.Search := (.branch (0,0) (.branch (2,3) .done (.branch (1,0) .done (.branch (2,0) .done .done))) .done)
def c10463 : Cut := ⟨10463,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f10463 : AnnotatedLeaf := [⟨⟨16974950781950274,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨55082643255977661,[0, 9, 6, 2, 10, 1, 11, 3, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t10463 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) (.branch (1,1) (.branch (1,0) .done .done) .done) .done))
def c10626 : Cut := ⟨10626,[(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9248347198948322),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(4305441243766194,8451247534852644)]⟩
def f10626 : AnnotatedLeaf := [⟨⟨23730221095797502,[9, 0, 8, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨48327372942130433,[9, 0, 2, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t10626 : CornerProof.Search := (.branch (2,1) (.branch (0,3) (.branch (2,0) .done (.branch (2,3) .done .done)) .done) .done)
def c10696 : Cut := ⟨10696,[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-17111991715731456),(-7534522176590841,-6996342021120067),(-20907824360638856,-16318180760227671),(-12402955887758829,-8610882487532389),(-8159090380113836,-5439393586742557),(0,1437608088283774)]⟩
def f10696 : AnnotatedLeaf := [⟨⟨26230064044863569,[10, 11, 2, 1, 6]⟩,.terminal⟩,⟨⟨45827529993064366,[11, 8, 5, 1, 6, 10]⟩,.terminal⟩]
def t10696 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (2,1) (.branch (2,3) .done .done) .done) .done))
def cuts : List Cut := [c9259,c9654,c9691,c9702,c10120,c10463,c10626,c10696]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9259,t9259,c9259.box),(f9654,t9654,c9654.box),(f9691,t9691,c9691.box),(f9702,t9702,c9702.box),(f10120,t10120,c10120.box),(f10463,t10463,c10463.box),(f10626,t10626,c10626.box),(f10696,t10696,c10696.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9259 : FifthStrict.CornerKernel.rawCheck f9259 t9259 c9259.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9259 : StrictCut c9259 := physical c9259 f9259 t9259 check9259
theorem check9654 : FifthStrict.CornerKernel.rawCheck f9654 t9654 c9654.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9654 : StrictCut c9654 := physical c9654 f9654 t9654 check9654
theorem check9691 : FifthStrict.CornerKernel.rawCheck f9691 t9691 c9691.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9691 : StrictCut c9691 := physical c9691 f9691 t9691 check9691
theorem check9702 : FifthStrict.CornerKernel.rawCheck f9702 t9702 c9702.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9702 : StrictCut c9702 := physical c9702 f9702 t9702 check9702
theorem check10120 : FifthStrict.CornerKernel.rawCheck f10120 t10120 c10120.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10120 : StrictCut c10120 := physical c10120 f10120 t10120 check10120
theorem check10463 : FifthStrict.CornerKernel.rawCheck f10463 t10463 c10463.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10463 : StrictCut c10463 := physical c10463 f10463 t10463 check10463
theorem check10626 : FifthStrict.CornerKernel.rawCheck f10626 t10626 c10626.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10626 : StrictCut c10626 := physical c10626 f10626 t10626 check10626
theorem check10696 : FifthStrict.CornerKernel.rawCheck f10696 t10696 c10696.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10696 : StrictCut c10696 := physical c10696 f10696 t10696 check10696
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9259
  · exact area9654
  · exact area9691
  · exact area9702
  · exact area10120
  · exact area10463
  · exact area10626
  · exact area10696
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0649
