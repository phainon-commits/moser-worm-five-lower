import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0187
def c1987 : Cut := ⟨1987,[(71331897332953441,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8363361049132404,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-8341792409797002),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f1987 : AnnotatedLeaf := [⟨⟨28187404787477248,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨944794427122688,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨16716929028802304,[6, 2, 1, 8, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26208465794525696,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t1987 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (1,1) (.branch (0,0) (.branch (1,0) .done .done) .done) .done) .done))
def c1988 : Cut := ⟨1988,[(71331897332953441,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7925616209383575,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-8341792409797002),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f1988 : AnnotatedLeaf := [⟨⟨28187404787477248,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨944794427122688,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨16716929028802304,[6, 2, 1, 8, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26208465794525696,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t1988 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (1,1) (.branch (0,0) (.branch (1,0) .done .done) .done) .done) .done))
def c2003 : Cut := ⟨2003,[(71921417145622478,73100456770960552),(345532300200639129,345753370130390018),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-10225422953944712,-9956332876209325),(-3399620991714099,-2719696793371279),(-2152720621883098,-1180102349653893)]⟩
def f2003 : AnnotatedLeaf := [⟨⟨30241944680480256,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27218829404216064,[6, 2, 7, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8651384032367360,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨5945435920864256,[9, 6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t2003 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (0,3) (.branch (1,0) (.branch (1,1) .done .done) .done) .done)))
def c2025 : Cut := ⟨2025,[(73100456770960552,73395216677295070),(345753370130390018,346637649849393573),(6189958033024885,7074237752028440),(-11558711371827934,-11218749272656524),(-8879972565267777,-8610882487532389),(-12578597669342164,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098)]⟩
def f2025 : AnnotatedLeaf := [⟨⟨12328325021040384,[2, 1, 11, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3364204220279808,[12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨42753845868647936,[6, 2, 10, 1, 11, 3, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13611218927959808,[9, 6, 2, 7, 10, 1, 11, 3, 5, 4, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t2025 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done (.branch (0,0) (.branch (0,3) (.branch (2,0) .done .done) .done) .done)))
def c2218 : Cut := ⟨2218,[(74279496396298625,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-679924198342820,0),(-8610882487532389,-8072702332061615),(2719696793371278,3059658892542687),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f2218 : AnnotatedLeaf := [⟨⟨39625251559410944,[2, 7, 1, 8, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15164525029630464,[7, 1, 3, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨9575697342455040,[3, 4, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7692120106431488,[3, 4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩]
def t2218 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,0) .done .done)) .done)))
def c2673 : Cut := ⟨2673,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-5111146025741881),(5439393586742556,8159090380113834),(-2152720621883098,0)]⟩
def f2673 : AnnotatedLeaf := [⟨⟨12450153991219712,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨9213766377568000,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨33218027647594752,[0, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨17175646021545472,[0, 2, 7, 10, 11, 5]⟩,.terminal⟩]
def t2673 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (1,1) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)) .done)
def c4383 : Cut := ⟨4383,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15298294462713442,-14958332363542032),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f4383 : AnnotatedLeaf := [⟨⟨14358550350640128,[2, 1, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨26917066064101632,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨6173566158279168,[6, 2, 10, 1, 12, 4, 0]⟩,.terminal⟩,⟨⟨24608411464907008,[6, 2, 10, 1, 11, 4, 0]⟩,.terminal⟩]
def t4383 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (2,1) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done))
def c4545 : Cut := ⟨4545,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f4545 : AnnotatedLeaf := [⟨⟨18766378331125248,[0, 6, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨21379644935523072,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨15908052791438848,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨16003517979840768,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩]
def t4545 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done)) .done) .done)
def cuts : List Cut := [c1987,c1988,c2003,c2025,c2218,c2673,c4383,c4545]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1987,t1987,c1987.box),(f1988,t1988,c1988.box),(f2003,t2003,c2003.box),(f2025,t2025,c2025.box),(f2218,t2218,c2218.box),(f2673,t2673,c2673.box),(f4383,t4383,c4383.box),(f4545,t4545,c4545.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1987 : FifthStrict.CornerKernel.rawCheck f1987 t1987 c1987.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1987 : StrictCut c1987 := physical c1987 f1987 t1987 check1987
theorem check1988 : FifthStrict.CornerKernel.rawCheck f1988 t1988 c1988.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1988 : StrictCut c1988 := physical c1988 f1988 t1988 check1988
theorem check2003 : FifthStrict.CornerKernel.rawCheck f2003 t2003 c2003.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2003 : StrictCut c2003 := physical c2003 f2003 t2003 check2003
theorem check2025 : FifthStrict.CornerKernel.rawCheck f2025 t2025 c2025.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2025 : StrictCut c2025 := physical c2025 f2025 t2025 check2025
theorem check2218 : FifthStrict.CornerKernel.rawCheck f2218 t2218 c2218.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2218 : StrictCut c2218 := physical c2218 f2218 t2218 check2218
theorem check2673 : FifthStrict.CornerKernel.rawCheck f2673 t2673 c2673.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2673 : StrictCut c2673 := physical c2673 f2673 t2673 check2673
theorem check4383 : FifthStrict.CornerKernel.rawCheck f4383 t4383 c4383.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4383 : StrictCut c4383 := physical c4383 f4383 t4383 check4383
theorem check4545 : FifthStrict.CornerKernel.rawCheck f4545 t4545 c4545.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4545 : StrictCut c4545 := physical c4545 f4545 t4545 check4545
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1987
  · exact area1988
  · exact area2003
  · exact area2025
  · exact area2218
  · exact area2673
  · exact area4383
  · exact area4545
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0187
