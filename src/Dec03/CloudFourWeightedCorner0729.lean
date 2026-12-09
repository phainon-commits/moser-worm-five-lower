import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0729
def c2557 : Cut := ⟨2557,[(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]⟩
def f2557 : AnnotatedLeaf := [⟨⟨15662996437919463,[0, 8, 5, 9, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1809742398990842,[0, 8, 5, 1, 4, 10]⟩,(.rotate 3 .terminal)⟩,⟨⟨26973749071823594,[0, 8, 5, 12, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17158365965641634,[0, 8, 5, 1, 6, 4, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10452740163552400,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t2557 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done (.branch (0,1) (.branch (1,3) .done .done) .done)))
def c2637 : Cut := ⟨2637,[(61310060517579817,63668139768255964),(325414936593308252,339563412097365133),(0,14148475504056880),(1359848396685639,2039772595028458),(-3229080932824647,-2690900777353873),(-5439393586742557,0),(-8092374775809909,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f2637 : AnnotatedLeaf := [⟨⟨1575494978218960,[0, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4970230843359656,[0, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9926450591961795,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30355738813270108,[0, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25229678811117414,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t2637 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) (.branch (0,1) (.branch (2,3) .done .done) .done) .done))
def c2659 : Cut := ⟨2659,[(63668139768255964,66026219018932111),(311266461089251372,321877817717294032),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-11929226206123398,-8610882487532389),(0,5439393586742556),(-1076360310941549,0)]⟩
def f2659 : AnnotatedLeaf := [⟨⟨3277018111949505,[0, 2, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5829095034472914,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7790111975852844,[0, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26113594617431493,[7, 1, 11, 4, 12, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨29047774298221177,[0, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t2659 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (1,0) .done (.branch (2,0) .done .done))) .done)
def c2696 : Cut := ⟨2696,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-20397725950284588,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f2696 : AnnotatedLeaf := [⟨⟨16089734624294187,[4, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11265920416506365,[4, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2479499649117279,[4, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33452852459567376,[2, 7, 10, 1, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8769586888442727,[4, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t2696 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) .done (.branch (2,0) .done (.branch (0,3) .done .done))))
def c2774 : Cut := ⟨2774,[(71921417145622478,73100456770960552),(346637649849393573,350174768725407793),(0,14148475504056880),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,-1076360310941549)]⟩
def f2774 : AnnotatedLeaf := [⟨⟨4213055269914499,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1996264708133382,[0, 6, 2, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22788483416512112,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33838774448271625,[4, 0, 9, 6, 2, 7, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9221016195096315,[0, 6, 2, 7, 10, 1, 11, 3, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t2774 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (2,2) (.branch (0,1) .done .done) .done)) .done)
def c2850 : Cut := ⟨2850,[(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-12916323731298583,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-4639605453813323),(0,1359848396685639),(-2152720621883098,0)]⟩
def f2850 : AnnotatedLeaf := [⟨⟨1354661365452954,[0, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1174362600826440,[0, 2, 10, 1, 11, 8, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1369437855959565,[2, 10, 1, 12, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨67741849643393973,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨417282572295002,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t2850 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (2,1) (.branch (2,3) .done .done) .done) .done))
def c2870 : Cut := ⟨2870,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,10611356628042660),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f2870 : AnnotatedLeaf := [⟨⟨24296777171512442,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5753708956051186,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨510244723298962,[0, 9, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10886159890334291,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨30610703296731052,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t2870 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done)
def c2901 : Cut := ⟨2901,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f2901 : AnnotatedLeaf := [⟨⟨20289727165522975,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨5387662148333697,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8645035634023580,[0, 6, 2, 7, 10, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27682766209168422,[0, 9, 6, 2, 7, 10, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10052402880879259,[0, 9, 6, 2, 7, 10, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t2901 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (0,1) (.branch (1,0) .done .done) .done) .done))
def cuts : List Cut := [c2557,c2637,c2659,c2696,c2774,c2850,c2870,c2901]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2557,t2557,c2557.box),(f2637,t2637,c2637.box),(f2659,t2659,c2659.box),(f2696,t2696,c2696.box),(f2774,t2774,c2774.box),(f2850,t2850,c2850.box),(f2870,t2870,c2870.box),(f2901,t2901,c2901.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2557 : FifthStrict.CornerKernel.rawCheck f2557 t2557 c2557.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2557 : StrictCut c2557 := physical c2557 f2557 t2557 check2557
theorem check2637 : FifthStrict.CornerKernel.rawCheck f2637 t2637 c2637.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2637 : StrictCut c2637 := physical c2637 f2637 t2637 check2637
theorem check2659 : FifthStrict.CornerKernel.rawCheck f2659 t2659 c2659.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2659 : StrictCut c2659 := physical c2659 f2659 t2659 check2659
theorem check2696 : FifthStrict.CornerKernel.rawCheck f2696 t2696 c2696.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2696 : StrictCut c2696 := physical c2696 f2696 t2696 check2696
theorem check2774 : FifthStrict.CornerKernel.rawCheck f2774 t2774 c2774.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2774 : StrictCut c2774 := physical c2774 f2774 t2774 check2774
theorem check2850 : FifthStrict.CornerKernel.rawCheck f2850 t2850 c2850.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2850 : StrictCut c2850 := physical c2850 f2850 t2850 check2850
theorem check2870 : FifthStrict.CornerKernel.rawCheck f2870 t2870 c2870.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2870 : StrictCut c2870 := physical c2870 f2870 t2870 check2870
theorem check2901 : FifthStrict.CornerKernel.rawCheck f2901 t2901 c2901.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2901 : StrictCut c2901 := physical c2901 f2901 t2901 check2901
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2557
  · exact area2637
  · exact area2659
  · exact area2696
  · exact area2774
  · exact area2850
  · exact area2870
  · exact area2901
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0729
