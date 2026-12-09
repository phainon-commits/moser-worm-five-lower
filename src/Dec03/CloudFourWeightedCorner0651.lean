import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0651
def c11431 : Cut := ⟨11431,[(61310060517579817,66026219018932111),(311266461089251372,339563412097365133),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-14124438470634721,-4305441243766195),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f11431 : AnnotatedLeaf := [⟨⟨60126670154889004,[0, 9, 2, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨11930923883038931,[0, 9, 2, 1, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩]
def t11431 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,0) .done (.branch (0,0) .done .done))) .done)
def c11655 : Cut := ⟨11655,[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,10611356628042660),(-10878787173485114,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-5439393586742557),(-10763603109415486,-10225422953944712),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f11655 : AnnotatedLeaf := [⟨⟨53090236297252552,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18967357740675383,[0, 6, 2, 7, 1, 4]⟩,(.rotate 5 .terminal)⟩]
def t11655 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done (.branch (0,0) .done .done))) .done)
def c12108 : Cut := ⟨12108,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f12108 : AnnotatedLeaf := [⟨⟨35567810290488580,[2, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36489783747439355,[2, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t12108 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (2,1) .done (.branch (2,3) .done .done))) .done)
def c12184 : Cut := ⟨12184,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f12184 : AnnotatedLeaf := [⟨⟨29897574580753187,[2, 10, 1, 8, 4, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨42160019457174748,[4, 9, 6, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def t12184 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (0,0) (.branch (0,1) .done .done) .done) .done) .done)
def c12322 : Cut := ⟨12322,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f12322 : AnnotatedLeaf := [⟨⟨33970210276204198,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38087383761723737,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t12322 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (2,3) .done (.branch (0,3) .done .done))) .done)
def c12557 : Cut := ⟨12557,[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f12557 : AnnotatedLeaf := [⟨⟨41786584867183265,[4, 7, 12, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨30271009170744670,[9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t12557 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (0,3) (.branch (0,0) .done .done) .done)) .done)
def c12594 : Cut := ⟨12594,[(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]⟩
def f12594 : AnnotatedLeaf := [⟨⟨9825846805584989,[11, 0, 2, 3, 12, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨62231747232342946,[11, 0, 2, 5, 12, 1, 9, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t12594 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (1,1) (.branch (1,0) .done .done) .done)))
def c12721 : Cut := ⟨12721,[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4725215640137904),(4079545190056917,5439393586742556),(-1076360310941549,0)]⟩
def f12721 : AnnotatedLeaf := [⟨⟨34018424300605352,[0, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨38039169737322583,[2, 10, 1, 3, 4, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t12721 : CornerProof.Search := (.branch (2,0) (.branch (0,1) (.branch (0,0) .done (.branch (0,3) .done .done)) .done) .done)
def cuts : List Cut := [c11431,c11655,c12108,c12184,c12322,c12557,c12594,c12721]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11431,t11431,c11431.box),(f11655,t11655,c11655.box),(f12108,t12108,c12108.box),(f12184,t12184,c12184.box),(f12322,t12322,c12322.box),(f12557,t12557,c12557.box),(f12594,t12594,c12594.box),(f12721,t12721,c12721.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11431 : FifthStrict.CornerKernel.rawCheck f11431 t11431 c11431.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11431 : StrictCut c11431 := physical c11431 f11431 t11431 check11431
theorem check11655 : FifthStrict.CornerKernel.rawCheck f11655 t11655 c11655.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11655 : StrictCut c11655 := physical c11655 f11655 t11655 check11655
theorem check12108 : FifthStrict.CornerKernel.rawCheck f12108 t12108 c12108.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12108 : StrictCut c12108 := physical c12108 f12108 t12108 check12108
theorem check12184 : FifthStrict.CornerKernel.rawCheck f12184 t12184 c12184.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12184 : StrictCut c12184 := physical c12184 f12184 t12184 check12184
theorem check12322 : FifthStrict.CornerKernel.rawCheck f12322 t12322 c12322.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12322 : StrictCut c12322 := physical c12322 f12322 t12322 check12322
theorem check12557 : FifthStrict.CornerKernel.rawCheck f12557 t12557 c12557.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12557 : StrictCut c12557 := physical c12557 f12557 t12557 check12557
theorem check12594 : FifthStrict.CornerKernel.rawCheck f12594 t12594 c12594.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12594 : StrictCut c12594 := physical c12594 f12594 t12594 check12594
theorem check12721 : FifthStrict.CornerKernel.rawCheck f12721 t12721 c12721.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12721 : StrictCut c12721 := physical c12721 f12721 t12721 check12721
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11431
  · exact area11655
  · exact area12108
  · exact area12184
  · exact area12322
  · exact area12557
  · exact area12594
  · exact area12721
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0651
