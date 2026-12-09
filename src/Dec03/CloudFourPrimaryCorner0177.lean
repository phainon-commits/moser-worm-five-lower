import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0177
def c1400 : Cut := ⟨1400,[(66026219018932111,70742377520284405),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-10763603109415486,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]⟩
def f1400 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t1400 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (1,0) (.branch (2,0) .done (.branch (2,3) .done .done)) .done) .done))
def c1411 : Cut := ⟨1411,[(67205258644270184,68384298269608258),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-10763603109415486,-8758334662788140),(-5779355685913967,-5439393586742557),(-2152720621883098,-352845141301462)]⟩
def f1411 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t1411 : CornerProof.Search := (.branch (2,1) (.branch (1,1) (.branch (1,0) .done (.branch (0,1) .done (.branch (1,3) .done .done))) .done) .done)
def c1493 : Cut := ⟨1493,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9727177837665696),(-2719696793371279,0),(-2152720621883098,-1165136707948156)]⟩
def f1493 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4]⟩,.terminal⟩]
def t1493 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (1,0) .done (.branch (1,1) .done (.branch (0,3) .done .done))) .done) .done)
def c1510 : Cut := ⟨1510,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19207858603184654,-19037877553598949),(-9687242798473938,-9149062643003164),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]⟩
def f1510 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t1510 : CornerProof.Search := (.branch (1,1) (.branch (2,0) .done (.branch (1,0) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)) .done)
def c1535 : Cut := ⟨1535,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-7876698470519047,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-5205014732919149),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]⟩
def f1535 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 1, 11, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t1535 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,3) (.branch (2,0) .done (.branch (1,3) .done .done)) .done)) .done)
def c1991 : Cut := ⟨1991,[(71331897332953441,71921417145622478),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-8610882487532389,-8341792409797002),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f1991 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t1991 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,0) .done .done)) .done)))
def c2060 : Cut := ⟨2060,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(21222713256085320,28296951008113761),(-19037877553598949,-17326612377269663),(-11350742076579390,-10763603109415486),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-7683466664619117)]⟩
def f2060 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 6, 2, 1, 11]⟩,.terminal⟩]
def t2060 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (1,0) .done (.branch (1,1) .done (.branch (1,3) .done .done))) .done) .done)
def c2070 : Cut := ⟨2070,[(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-16998104958570491,-16318180760227671),(-10763603109415486,-9882549863082157),(-5439393586742557,-2719696793371279),(-2152720621883098,-872640522229399)]⟩
def f2070 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t2070 : CornerProof.Search := (.branch (2,1) (.branch (1,3) (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done) .done) .done)
def cuts : List Cut := [c1400,c1411,c1493,c1510,c1535,c1991,c2060,c2070]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1400,t1400,c1400.box),(f1411,t1411,c1411.box),(f1493,t1493,c1493.box),(f1510,t1510,c1510.box),(f1535,t1535,c1535.box),(f1991,t1991,c1991.box),(f2060,t2060,c2060.box),(f2070,t2070,c2070.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1400 : FifthStrict.CornerKernel.rawCheck f1400 t1400 c1400.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1400 : StrictCut c1400 := physical c1400 f1400 t1400 check1400
theorem check1411 : FifthStrict.CornerKernel.rawCheck f1411 t1411 c1411.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1411 : StrictCut c1411 := physical c1411 f1411 t1411 check1411
theorem check1493 : FifthStrict.CornerKernel.rawCheck f1493 t1493 c1493.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1493 : StrictCut c1493 := physical c1493 f1493 t1493 check1493
theorem check1510 : FifthStrict.CornerKernel.rawCheck f1510 t1510 c1510.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1510 : StrictCut c1510 := physical c1510 f1510 t1510 check1510
theorem check1535 : FifthStrict.CornerKernel.rawCheck f1535 t1535 c1535.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1535 : StrictCut c1535 := physical c1535 f1535 t1535 check1535
theorem check1991 : FifthStrict.CornerKernel.rawCheck f1991 t1991 c1991.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1991 : StrictCut c1991 := physical c1991 f1991 t1991 check1991
theorem check2060 : FifthStrict.CornerKernel.rawCheck f2060 t2060 c2060.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2060 : StrictCut c2060 := physical c2060 f2060 t2060 check2060
theorem check2070 : FifthStrict.CornerKernel.rawCheck f2070 t2070 c2070.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2070 : StrictCut c2070 := physical c2070 f2070 t2070 check2070
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1400
  · exact area1411
  · exact area1493
  · exact area1510
  · exact area1535
  · exact area1991
  · exact area2060
  · exact area2070
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0177
