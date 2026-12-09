import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0730
def c3231 : Cut := ⟨3231,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f3231 : AnnotatedLeaf := [⟨⟨10568289332882729,[0, 9, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4371907092077277,[0, 9, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13140555925992170,[0, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16134912485835641,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27841929201140117,[0, 9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t3231 : CornerProof.Search := (.branch (0,1) (.branch (1,0) .done (.branch (2,0) (.branch (0,0) .done .done) .done)) .done)
def c3616 : Cut := ⟨3616,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f3616 : AnnotatedLeaf := [⟨⟨8801394407487761,[9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5460122899222605,[12, 0, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨95042453326552,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨50832028185556729,[9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6869006092334287,[0, 6, 2, 7, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t3616 : CornerProof.Search := (.branch (1,1) (.branch (2,0) .done (.branch (0,1) .done (.branch (0,3) .done .done))) .done)
def c3706 : Cut := ⟨3706,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f3706 : AnnotatedLeaf := [⟨⟨5238604164207147,[0, 6, 2, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨14896291243449736,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4720195747849252,[0, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34902221788350020,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12300281094071778,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩]
def t3706 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) (.branch (0,3) .done .done) .done)) .done)
def c4084 : Cut := ⟨4084,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f4084 : AnnotatedLeaf := [⟨⟨3824016891951423,[4, 0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2593266484427368,[4, 0, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨32497380796242656,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨19016920611179333,[4, 0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14126009254127153,[4, 0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4084 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (0,0) .done (.branch (2,0) .done .done)) .done) .done)
def c4428 : Cut := ⟨4428,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f4428 : AnnotatedLeaf := [⟨⟨17128292728769905,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7066195661586749,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23826632139007617,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2517858716669835,[0, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21518614791893828,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t4428 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (0,1) (.branch (1,0) .done .done) .done) .done) .done)
def c4847 : Cut := ⟨4847,[(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f4847 : AnnotatedLeaf := [⟨⟨5842973116754810,[0, 8, 10, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15517040410005761,[8, 3, 6, 12, 0]⟩,.terminal⟩,⟨⟨18085639564949913,[0, 9, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2499185570134844,[0, 7, 8, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30112755376082606,[0, 9, 8, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t4847 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) (.branch (0,0) (.branch (1,1) .done .done) .done) .done))
def c4853 : Cut := ⟨4853,[(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f4853 : AnnotatedLeaf := [⟨⟨6983877721660044,[0, 2, 10, 3, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7793106913426950,[0, 8, 10, 3, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11079459369394481,[0, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29275327237494292,[0, 9, 8, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16925822795952166,[0, 9, 8, 3, 6, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t4853 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) (.branch (1,0) (.branch (0,1) .done .done) .done) .done))
def c5174 : Cut := ⟨5174,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f5174 : AnnotatedLeaf := [⟨⟨9059167921196253,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10300859843271095,[0, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9679519459051689,[0, 2, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15910804753512117,[0, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27107242060896779,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t5174 : CornerProof.Search := (.branch (0,3) (.branch (2,3) .done (.branch (1,1) (.branch (1,0) .done .done) .done)) .done)
def cuts : List Cut := [c3231,c3616,c3706,c4084,c4428,c4847,c4853,c5174]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3231,t3231,c3231.box),(f3616,t3616,c3616.box),(f3706,t3706,c3706.box),(f4084,t4084,c4084.box),(f4428,t4428,c4428.box),(f4847,t4847,c4847.box),(f4853,t4853,c4853.box),(f5174,t5174,c5174.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3231 : FifthStrict.CornerKernel.rawCheck f3231 t3231 c3231.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3231 : StrictCut c3231 := physical c3231 f3231 t3231 check3231
theorem check3616 : FifthStrict.CornerKernel.rawCheck f3616 t3616 c3616.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3616 : StrictCut c3616 := physical c3616 f3616 t3616 check3616
theorem check3706 : FifthStrict.CornerKernel.rawCheck f3706 t3706 c3706.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3706 : StrictCut c3706 := physical c3706 f3706 t3706 check3706
theorem check4084 : FifthStrict.CornerKernel.rawCheck f4084 t4084 c4084.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4084 : StrictCut c4084 := physical c4084 f4084 t4084 check4084
theorem check4428 : FifthStrict.CornerKernel.rawCheck f4428 t4428 c4428.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4428 : StrictCut c4428 := physical c4428 f4428 t4428 check4428
theorem check4847 : FifthStrict.CornerKernel.rawCheck f4847 t4847 c4847.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4847 : StrictCut c4847 := physical c4847 f4847 t4847 check4847
theorem check4853 : FifthStrict.CornerKernel.rawCheck f4853 t4853 c4853.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4853 : StrictCut c4853 := physical c4853 f4853 t4853 check4853
theorem check5174 : FifthStrict.CornerKernel.rawCheck f5174 t5174 c5174.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5174 : StrictCut c5174 := physical c5174 f5174 t5174 check5174
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3231
  · exact area3616
  · exact area3706
  · exact area4084
  · exact area4428
  · exact area4847
  · exact area4853
  · exact area5174
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0730
