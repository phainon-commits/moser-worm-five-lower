import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0655
def c19162 : Cut := ⟨19162,[(0,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(0,5439393586742556),(0,4305441243766194)]⟩
def f19162 : AnnotatedLeaf := [⟨⟨42438431193505258,[0, 2, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨29619162844422677,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t19162 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (2,1) (.branch (1,1) .done .done) .done)) .done)
def c19374 : Cut := ⟨19374,[(0,4716158501352293),(311266461089251372,313035020527258482),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f19374 : AnnotatedLeaf := [⟨⟨56996212577526625,[4, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15061381460401310,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩]
def t19374 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) (.branch (0,3) (.branch (0,0) .done .done) .done) .done))
def c19768 : Cut := ⟨19768,[(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(0,2152720621883097)]⟩
def f19768 : AnnotatedLeaf := [⟨⟨7199543427500705,[9, 2, 1, 11, 8, 5, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨64858050610427230,[4, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t19768 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (1,3) (.branch (2,0) .done .done) .done) .done) .done)
def c19798 : Cut := ⟨19798,[(71921417145622478,73100456770960552),(343984810692382908,344869090411386463),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-5439393586742557,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f19798 : AnnotatedLeaf := [⟨⟨36587392964323132,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨35470201073604803,[0, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t19798 : CornerProof.Search := (.branch (0,1) (.branch (2,3) (.branch (1,1) .done (.branch (0,0) .done .done)) .done) .done)
def c19887 : Cut := ⟨19887,[(0,9432317002704587),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,19037877553598947),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f19887 : AnnotatedLeaf := [⟨⟨28198983110236075,[0, 6, 3, 11, 8, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨43858610927691860,[0, 9, 6, 3, 8, 5]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩]
def t19887 : CornerProof.Search := (.branch (0,0) (.branch (1,3) .done (.branch (2,3) (.branch (2,1) .done .done) .done)) .done)
def c19954 : Cut := ⟨19954,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(0,5439393586742556),(0,4305441243766194)]⟩
def f19954 : AnnotatedLeaf := [⟨⟨54919689330516529,[0, 2, 1, 3, 7]⟩,.terminal⟩,⟨⟨17137904707411406,[0, 5, 1, 3, 4]⟩,.terminal⟩]
def t19954 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (0,0) (.branch (0,1) .done .done) .done) .done) .done)
def c20146 : Cut := ⟨20146,[(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(4305441243766194,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]⟩
def f20146 : AnnotatedLeaf := [⟨⟨13155972084916388,[4, 0, 2, 1, 11]⟩,.terminal⟩,⟨⟨58901621953011547,[4, 0, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t20146 : CornerProof.Search := (.branch (0,3) (.branch (2,0) (.branch (0,0) .done (.branch (0,1) .done .done)) .done) .done)
def c20156 : Cut := ⟨20156,[(0,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(-2719696793371279,0),(8610882487532388,9687242798473936),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]⟩
def f20156 : AnnotatedLeaf := [⟨⟨26882117176480451,[0, 8, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨45175476861447484,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t20156 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (0,1) .done (.branch (0,0) .done .done))) .done)
def cuts : List Cut := [c19162,c19374,c19768,c19798,c19887,c19954,c20146,c20156]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19162,t19162,c19162.box),(f19374,t19374,c19374.box),(f19768,t19768,c19768.box),(f19798,t19798,c19798.box),(f19887,t19887,c19887.box),(f19954,t19954,c19954.box),(f20146,t20146,c20146.box),(f20156,t20156,c20156.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19162 : FifthStrict.CornerKernel.rawCheck f19162 t19162 c19162.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19162 : StrictCut c19162 := physical c19162 f19162 t19162 check19162
theorem check19374 : FifthStrict.CornerKernel.rawCheck f19374 t19374 c19374.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19374 : StrictCut c19374 := physical c19374 f19374 t19374 check19374
theorem check19768 : FifthStrict.CornerKernel.rawCheck f19768 t19768 c19768.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19768 : StrictCut c19768 := physical c19768 f19768 t19768 check19768
theorem check19798 : FifthStrict.CornerKernel.rawCheck f19798 t19798 c19798.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19798 : StrictCut c19798 := physical c19798 f19798 t19798 check19798
theorem check19887 : FifthStrict.CornerKernel.rawCheck f19887 t19887 c19887.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19887 : StrictCut c19887 := physical c19887 f19887 t19887 check19887
theorem check19954 : FifthStrict.CornerKernel.rawCheck f19954 t19954 c19954.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19954 : StrictCut c19954 := physical c19954 f19954 t19954 check19954
theorem check20146 : FifthStrict.CornerKernel.rawCheck f20146 t20146 c20146.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20146 : StrictCut c20146 := physical c20146 f20146 t20146 check20146
theorem check20156 : FifthStrict.CornerKernel.rawCheck f20156 t20156 c20156.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20156 : StrictCut c20156 := physical c20156 f20156 t20156 check20156
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19162
  · exact area19374
  · exact area19768
  · exact area19798
  · exact area19887
  · exact area19954
  · exact area20146
  · exact area20156
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0655
