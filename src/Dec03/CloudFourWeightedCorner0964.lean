import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0964
def c12267 : Cut := ⟨12267,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f12267 : AnnotatedLeaf := [⟨⟨11167635887018900,[4, 0, 6, 2, 7, 1, 11]⟩,(.rotate 2 .terminal)⟩,⟨⟨30572543498998554,[2, 7, 10, 1, 8, 4, 9, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨9122450701783495,[0, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨16022582511108,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨779131311167917,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨20399810056447959,[0, 6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩]
def t12267 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (0,1) (.branch (0,0) .done (.branch (1,0) (.branch (1,1) .done .done) .done)) .done) .done))
def c12269 : Cut := ⟨12269,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f12269 : AnnotatedLeaf := [⟨⟨11167635887018900,[4, 0, 6, 2, 7, 1, 11]⟩,(.rotate 2 .terminal)⟩,⟨⟨30572543498998554,[2, 7, 10, 1, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9122450701783495,[0, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨16022582511108,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨779131311167917,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨20399810056447959,[0, 6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩]
def t12269 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (0,1) (.branch (0,0) .done (.branch (1,0) (.branch (1,1) .done .done) .done)) .done) .done))
def c12668 : Cut := ⟨12668,[(0,2358079250676146),(313035020527258482,314803579965265592),(0,10611356628042660),(-19037877553598949,-18357953355256130),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,6458161865649291)]⟩
def f12668 : AnnotatedLeaf := [⟨⟨2647092642482572,[2, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18248844160695063,[2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13735986357469792,[2, 7, 10, 1, 11, 5, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22790671782854561,[5, 9, 7, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12125128898803936,[2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2509870195622008,[5, 9, 7, 10, 1, 11]⟩,(.cut 0 2 true (.side 9 true) .terminal .terminal)⟩]
def t12668 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done (.branch (0,3) (.branch (2,2) (.branch (2,3) .done (.branch (1,3) .done .done)) .done) .done)) .done)
def c13000 : Cut := ⟨13000,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f13000 : AnnotatedLeaf := [⟨⟨2720574310751472,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8754875321813567,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5258807023905155,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25084131982763213,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15231653410997745,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15007551987696780,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13000 : CornerProof.Search := (.branch (2,3) (.branch (1,1) (.branch (0,3) .done (.branch (1,3) (.branch (1,0) .done .done) .done)) .done) (.branch (1,1) .done .done))
def c13437 : Cut := ⟨13437,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,-870375752048787),(0,5439393586742556),(-4305441243766195,0)]⟩
def f13437 : AnnotatedLeaf := [⟨⟨18659963070928532,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨2458039744691279,[0, 9, 2, 7, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨6498000203549852,[0, 6, 2, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7880514136296136,[0, 6, 2, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13415447445821701,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨23145629436640433,[0, 2, 1, 3, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t13437 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (1,0) (.branch (2,3) .done (.branch (0,0) (.branch (1,3) .done .done) .done)) .done) .done) .done)
def c15721 : Cut := ⟨15721,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f15721 : AnnotatedLeaf := [⟨⟨11765600331832262,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨2826878282335363,[0, 2, 10, 1, 3, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6280694813892285,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10947517713343604,[0, 9, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26015938969441216,[0, 9, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14220963927083203,[0, 9, 7, 8, 1, 3, 6, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t15721 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done .done)) (.branch (0,0) .done .done))) .done)
def c16252 : Cut := ⟨16252,[(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(0,7074237752028440),(10878787173485113,19037877553598947),(-8610882487532389,-6458161865649292),(2719696793371278,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f16252 : AnnotatedLeaf := [⟨⟨14470558981087781,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1222188884488438,[0, 2, 3, 8, 5]⟩,.terminal⟩,⟨⟨26412192135810223,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4113927435023317,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2683863920950503,[0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23154862680567671,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t16252 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) (.branch (1,0) .done (.branch (2,0) .done .done)) (.branch (1,3) .done .done))))
def c16558 : Cut := ⟨16558,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,-272694038301194),(-5439393586742557,0),(0,2152720621883097)]⟩
def f16558 : AnnotatedLeaf := [⟨⟨9975504231448678,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8079981157865761,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21142727217286106,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3852997303351973,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4446861405767437,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨24559522722207978,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t16558 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done (.branch (2,0) (.branch (1,1) (.branch (2,1) .done .done) .done) (.branch (2,1) .done .done))))
def cuts : List Cut := [c12267,c12269,c12668,c13000,c13437,c15721,c16252,c16558]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12267,t12267,c12267.box),(f12269,t12269,c12269.box),(f12668,t12668,c12668.box),(f13000,t13000,c13000.box),(f13437,t13437,c13437.box),(f15721,t15721,c15721.box),(f16252,t16252,c16252.box),(f16558,t16558,c16558.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12267 : FifthStrict.CornerKernel.rawCheck f12267 t12267 c12267.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12267 : StrictCut c12267 := physical c12267 f12267 t12267 check12267
theorem check12269 : FifthStrict.CornerKernel.rawCheck f12269 t12269 c12269.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12269 : StrictCut c12269 := physical c12269 f12269 t12269 check12269
theorem check12668 : FifthStrict.CornerKernel.rawCheck f12668 t12668 c12668.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12668 : StrictCut c12668 := physical c12668 f12668 t12668 check12668
theorem check13000 : FifthStrict.CornerKernel.rawCheck f13000 t13000 c13000.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13000 : StrictCut c13000 := physical c13000 f13000 t13000 check13000
theorem check13437 : FifthStrict.CornerKernel.rawCheck f13437 t13437 c13437.box = true := check_of_batch batchCheckOK 4 rfl
theorem area13437 : StrictCut c13437 := physical c13437 f13437 t13437 check13437
theorem check15721 : FifthStrict.CornerKernel.rawCheck f15721 t15721 c15721.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15721 : StrictCut c15721 := physical c15721 f15721 t15721 check15721
theorem check16252 : FifthStrict.CornerKernel.rawCheck f16252 t16252 c16252.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16252 : StrictCut c16252 := physical c16252 f16252 t16252 check16252
theorem check16558 : FifthStrict.CornerKernel.rawCheck f16558 t16558 c16558.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16558 : StrictCut c16558 := physical c16558 f16558 t16558 check16558
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12267
  · exact area12269
  · exact area12668
  · exact area13000
  · exact area13437
  · exact area15721
  · exact area16252
  · exact area16558
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0964
