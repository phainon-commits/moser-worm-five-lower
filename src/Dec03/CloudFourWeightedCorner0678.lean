import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0678
def c18611 : Cut := ⟨18611,[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1515838856402930),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f18611 : AnnotatedLeaf := [⟨⟨492637522253388,[0, 2, 1, 9, 8, 5, 10]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30221627669204914,[2, 7, 1, 3, 10, 0]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨41343328846469632,[0, 6, 2, 12, 1, 9, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t18611 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (0,3) (.branch (2,3) .done .done) .done)) .done)
def c18909 : Cut := ⟨18909,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f18909 : AnnotatedLeaf := [⟨⟨9406151898145654,[2, 7, 10, 11, 1, 8, 4, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨12512672450278312,[0, 6, 2, 7, 10, 1, 3, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨50138769689503968,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18909 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (1,3) .done (.branch (2,0) .done .done)) .done))
def c18954 : Cut := ⟨18954,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f18954 : AnnotatedLeaf := [⟨⟨43716273544576108,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1228356293962144,[0, 8, 2, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨27112964199389683,[0, 9, 2, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩]
def t18954 : CornerProof.Search := (.branch (2,0) (.branch (0,1) .done (.branch (1,1) (.branch (0,0) .done .done) .done)) .done)
def c19345 : Cut := ⟨19345,[(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(10763603109415485,11301783264886259),(-5439393586742557,0),(0,4305441243766194)]⟩
def f19345 : AnnotatedLeaf := [⟨⟨19128375027110777,[5, 0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨26974666914481782,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25954552096335376,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t19345 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (0,1) .done (.branch (2,1) .done .done)) .done))
def c19351 : Cut := ⟨19351,[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,3537118876014220),(-19717801751941769,-19037877553598949),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19351 : AnnotatedLeaf := [⟨⟨5213107593363143,[4, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18502772095665772,[2, 7, 10, 1, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨48341714348899020,[5, 12, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t19351 : CornerProof.Search := (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done (.branch (2,0) .done .done)) .done))
def c19439 : Cut := ⟨19439,[(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19439 : AnnotatedLeaf := [⟨⟨42157923055691732,[0, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4044233262056473,[0, 9, 2, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25855437720179730,[0, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t19439 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (0,3) .done (.branch (0,1) .done .done)) .done) .done)
def c19699 : Cut := ⟨19699,[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8072702332061615,-7534522176590841),(-9518938776799475,-8159090380113836),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f19699 : AnnotatedLeaf := [⟨⟨11629549841446731,[6, 2, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨3131475751166134,[2, 7, 1, 8, 5, 12, 9, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨57296568445315069,[6, 2, 7, 1, 8, 4, 12, 0]⟩,.terminal⟩]
def t19699 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (2,3) .done (.branch (2,0) .done .done))) .done)
def c19837 : Cut := ⟨19837,[(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]⟩
def f19837 : AnnotatedLeaf := [⟨⟨2610119098348177,[0, 2, 10, 1, 8, 4, 12]⟩,(.cut 3 5 true (.side 8 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨41748202669143022,[0, 6, 3, 8, 4]⟩,.terminal⟩,⟨⟨27699272270436735,[0, 2, 3, 8, 4, 5]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩]
def t19837 : CornerProof.Search := (.branch (0,3) (.branch (1,0) (.branch (1,3) .done (.branch (0,0) .done .done)) .done) .done)
def cuts : List Cut := [c18611,c18909,c18954,c19345,c19351,c19439,c19699,c19837]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18611,t18611,c18611.box),(f18909,t18909,c18909.box),(f18954,t18954,c18954.box),(f19345,t19345,c19345.box),(f19351,t19351,c19351.box),(f19439,t19439,c19439.box),(f19699,t19699,c19699.box),(f19837,t19837,c19837.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18611 : FifthStrict.CornerKernel.rawCheck f18611 t18611 c18611.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18611 : StrictCut c18611 := physical c18611 f18611 t18611 check18611
theorem check18909 : FifthStrict.CornerKernel.rawCheck f18909 t18909 c18909.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18909 : StrictCut c18909 := physical c18909 f18909 t18909 check18909
theorem check18954 : FifthStrict.CornerKernel.rawCheck f18954 t18954 c18954.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18954 : StrictCut c18954 := physical c18954 f18954 t18954 check18954
theorem check19345 : FifthStrict.CornerKernel.rawCheck f19345 t19345 c19345.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19345 : StrictCut c19345 := physical c19345 f19345 t19345 check19345
theorem check19351 : FifthStrict.CornerKernel.rawCheck f19351 t19351 c19351.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19351 : StrictCut c19351 := physical c19351 f19351 t19351 check19351
theorem check19439 : FifthStrict.CornerKernel.rawCheck f19439 t19439 c19439.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19439 : StrictCut c19439 := physical c19439 f19439 t19439 check19439
theorem check19699 : FifthStrict.CornerKernel.rawCheck f19699 t19699 c19699.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19699 : StrictCut c19699 := physical c19699 f19699 t19699 check19699
theorem check19837 : FifthStrict.CornerKernel.rawCheck f19837 t19837 c19837.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19837 : StrictCut c19837 := physical c19837 f19837 t19837 check19837
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18611
  · exact area18909
  · exact area18954
  · exact area19345
  · exact area19351
  · exact area19439
  · exact area19699
  · exact area19837
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0678
