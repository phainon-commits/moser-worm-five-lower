import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0305
def c3649 : Cut := ⟨3649,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3649 : AnnotatedLeaf := [⟨⟨2708027858650370,[0, 9, 8, 5, 10, 11, 7, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨46883113793801771,[0, 9, 8, 5, 10, 1, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨6418700028677578,[0, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16047752356798216,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t3649 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c3744 : Cut := ⟨3744,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f3744 : AnnotatedLeaf := [⟨⟨23380330820254753,[0, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9729397283619659,[0, 9, 6, 2, 1, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨22908352354327227,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨16039513579726295,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3744 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done .done))
def c3875 : Cut := ⟨3875,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3875 : AnnotatedLeaf := [⟨⟨3337272816199209,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14076955398467487,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27402061068109701,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27241304755151538,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t3875 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done .done) .done)
def c3984 : Cut := ⟨3984,[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(0,2719696793371278),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f3984 : AnnotatedLeaf := [⟨⟨21547601112017089,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14061193520347631,[0, 9, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10092819903265136,[0, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26355979502298077,[0, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t3984 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def c3992 : Cut := ⟨3992,[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f3992 : AnnotatedLeaf := [⟨⟨22330886398586974,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13085050190618092,[0, 9, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6990122369890681,[0, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨29651535078832186,[0, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t3992 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def c4005 : Cut := ⟨4005,[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f4005 : AnnotatedLeaf := [⟨⟨13411335335102738,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨6089439554077512,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨16470512603694076,[0, 9, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨36086306545053608,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t4005 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done .done) .done)
def c4022 : Cut := ⟨4022,[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f4022 : AnnotatedLeaf := [⟨⟨19373369857161790,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1537752291325804,[0, 2, 5, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨49085284732226930,[0, 9, 8, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2061187157213409,[0, 9, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t4022 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def c4154 : Cut := ⟨4154,[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f4154 : AnnotatedLeaf := [⟨⟨8570698769012904,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨10129345887553616,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨13505698343869408,[2, 7, 10, 1, 11, 3, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨39851851037492005,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t4154 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def cuts : List Cut := [c3649,c3744,c3875,c3984,c3992,c4005,c4022,c4154]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3649,t3649,c3649.box),(f3744,t3744,c3744.box),(f3875,t3875,c3875.box),(f3984,t3984,c3984.box),(f3992,t3992,c3992.box),(f4005,t4005,c4005.box),(f4022,t4022,c4022.box),(f4154,t4154,c4154.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3649 : FifthStrict.CornerKernel.rawCheck f3649 t3649 c3649.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3649 : StrictCut c3649 := physical c3649 f3649 t3649 check3649
theorem check3744 : FifthStrict.CornerKernel.rawCheck f3744 t3744 c3744.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3744 : StrictCut c3744 := physical c3744 f3744 t3744 check3744
theorem check3875 : FifthStrict.CornerKernel.rawCheck f3875 t3875 c3875.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3875 : StrictCut c3875 := physical c3875 f3875 t3875 check3875
theorem check3984 : FifthStrict.CornerKernel.rawCheck f3984 t3984 c3984.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3984 : StrictCut c3984 := physical c3984 f3984 t3984 check3984
theorem check3992 : FifthStrict.CornerKernel.rawCheck f3992 t3992 c3992.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3992 : StrictCut c3992 := physical c3992 f3992 t3992 check3992
theorem check4005 : FifthStrict.CornerKernel.rawCheck f4005 t4005 c4005.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4005 : StrictCut c4005 := physical c4005 f4005 t4005 check4005
theorem check4022 : FifthStrict.CornerKernel.rawCheck f4022 t4022 c4022.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4022 : StrictCut c4022 := physical c4022 f4022 t4022 check4022
theorem check4154 : FifthStrict.CornerKernel.rawCheck f4154 t4154 c4154.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4154 : StrictCut c4154 := physical c4154 f4154 t4154 check4154
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3649
  · exact area3744
  · exact area3875
  · exact area3984
  · exact area3992
  · exact area4005
  · exact area4022
  · exact area4154
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0305
