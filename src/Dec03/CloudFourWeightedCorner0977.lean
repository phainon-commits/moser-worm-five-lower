import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0977
def c13348 : Cut := ⟨13348,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,0),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f13348 : AnnotatedLeaf := [⟨⟨19734910548623779,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨52322683489304156,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13348 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) (.branch (1,0) .done (.branch (0,3) .done (.branch (2,0) (.branch (0,1) (.branch (0,0) .done .done) .done) .done))) .done))
def c15307 : Cut := ⟨15307,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f15307 : AnnotatedLeaf := [⟨⟨43799992579345164,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨28257601458582771,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩]
def t15307 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done (.branch (2,0) (.branch (0,0) .done .done) .done)) .done))) .done)
def c15646 : Cut := ⟨15646,[(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f15646 : AnnotatedLeaf := [⟨⟨52747974110672252,[7, 9, 0, 8, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19309619927255683,[7, 9, 0, 2, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t15646 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) .done (.branch (2,1) .done (.branch (0,0) (.branch (1,3) (.branch (0,1) (.branch (1,1) .done .done) .done) .done) .done))))
def c17248 : Cut := ⟨17248,[(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]⟩
def f17248 : AnnotatedLeaf := [⟨⟨44091119959007576,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨27966474078920359,[0, 9, 2, 10, 1, 6, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t17248 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) (.branch (0,1) .done (.branch (0,0) (.branch (2,0) .done (.branch (1,3) (.branch (1,0) .done .done) .done)) .done)) .done))
def c17819 : Cut := ⟨17819,[(0,4716158501352293),(435065621749749076,438602740625763297),(0,3537118876014220),(-16318180760227671,-14958332363542032),(10763603109415485,11839963420357033),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2337929535262842,4305441243766194)]⟩
def f17819 : AnnotatedLeaf := [⟨⟨30687452488659196,[0, 10, 1, 7, 4, 8, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨41370141549268739,[8, 0, 2, 6, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t17819 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (0,0) (.branch (0,1) (.branch (1,3) (.branch (1,0) .done (.branch (1,1) .done .done)) .done) .done) .done)))
def c18514 : Cut := ⟨18514,[(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f18514 : AnnotatedLeaf := [⟨⟨44887569951835408,[0, 2, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27170024086092527,[0, 9, 7, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t18514 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (1,3) .done (.branch (0,0) (.branch (2,1) .done .done) (.branch (0,3) .done (.branch (1,0) .done .done)))) .done) .done)
def c18554 : Cut := ⟨18554,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f18554 : AnnotatedLeaf := [⟨⟨20750639222041212,[0, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨51306954815886723,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t18554 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (2,0) (.branch (0,1) .done (.branch (0,0) .done (.branch (2,1) .done .done))) .done))))
def c18931 : Cut := ⟨18931,[(0,4716158501352293),(81353734148327062,83122293586334172),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15369454624453623),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f18931 : AnnotatedLeaf := [⟨⟨31897687955045464,[0, 2, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨40159906082882471,[7, 0, 2, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t18931 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (1,0) (.branch (0,3) (.branch (2,0) .done (.branch (0,1) .done (.branch (0,0) .done .done))) .done) .done)))
def cuts : List Cut := [c13348,c15307,c15646,c17248,c17819,c18514,c18554,c18931]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f13348,t13348,c13348.box),(f15307,t15307,c15307.box),(f15646,t15646,c15646.box),(f17248,t17248,c17248.box),(f17819,t17819,c17819.box),(f18514,t18514,c18514.box),(f18554,t18554,c18554.box),(f18931,t18931,c18931.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check13348 : FifthStrict.CornerKernel.rawCheck f13348 t13348 c13348.box = true := check_of_batch batchCheckOK 0 rfl
theorem area13348 : StrictCut c13348 := physical c13348 f13348 t13348 check13348
theorem check15307 : FifthStrict.CornerKernel.rawCheck f15307 t15307 c15307.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15307 : StrictCut c15307 := physical c15307 f15307 t15307 check15307
theorem check15646 : FifthStrict.CornerKernel.rawCheck f15646 t15646 c15646.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15646 : StrictCut c15646 := physical c15646 f15646 t15646 check15646
theorem check17248 : FifthStrict.CornerKernel.rawCheck f17248 t17248 c17248.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17248 : StrictCut c17248 := physical c17248 f17248 t17248 check17248
theorem check17819 : FifthStrict.CornerKernel.rawCheck f17819 t17819 c17819.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17819 : StrictCut c17819 := physical c17819 f17819 t17819 check17819
theorem check18514 : FifthStrict.CornerKernel.rawCheck f18514 t18514 c18514.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18514 : StrictCut c18514 := physical c18514 f18514 t18514 check18514
theorem check18554 : FifthStrict.CornerKernel.rawCheck f18554 t18554 c18554.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18554 : StrictCut c18554 := physical c18554 f18554 t18554 check18554
theorem check18931 : FifthStrict.CornerKernel.rawCheck f18931 t18931 c18931.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18931 : StrictCut c18931 := physical c18931 f18931 t18931 check18931
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area13348
  · exact area15307
  · exact area15646
  · exact area17248
  · exact area17819
  · exact area18514
  · exact area18554
  · exact area18931
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0977
