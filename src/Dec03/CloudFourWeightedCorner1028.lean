import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1028
def c29170 : Cut := ⟨29170,[(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(10763603109415485,11301783264886259),(-5439393586742557,-1359848396685640),(2152720621883097,4305441243766194)]⟩
def f29170 : AnnotatedLeaf := [⟨⟨2414873280280015,[4, 7, 0, 2, 3, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15226800821215648,[9, 5, 10, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨8942551262097838,[4, 12, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨20589823873323708,[4, 7, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5268225090292875,[9, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19615319710717848,[4, 7, 12, 0, 2, 8, 3, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t29170 : CornerProof.Search := (.branch (0,0) .done (.branch (1,3) (.branch (1,0) (.branch (2,0) .done (.branch (2,1) .done (.branch (0,1) .done (.branch (1,1) .done (.branch (2,3) .done .done))))) .done) .done))
def c29469 : Cut := ⟨29469,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f29469 : AnnotatedLeaf := [⟨⟨14845837467698938,[9, 2, 7, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨25381972417383360,[2, 10, 1, 11, 4, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15014504695844817,[9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8578634993396793,[9, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨329533284980627,[9, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7907111178623399,[9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t29469 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (0,0) .done (.branch (1,3) .done (.branch (2,0) .done (.branch (2,2) (.branch (1,2) (.branch (1,0) .done .done) .done) .done))))))
def c29656 : Cut := ⟨29656,[(56593902016227524,66026219018932111),(332489174345336692,333373454064340247),(0,7074237752028440),(4079545190056917,4759469388399736),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29656 : AnnotatedLeaf := [⟨⟨18185179295120280,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19490585768191677,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17024170764412539,[0, 9, 2, 7, 1, 3, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3138796736940387,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6548981757063184,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7669879716199867,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t29656 : CornerProof.Search := (.branch (2,0) (.branch (0,3) (.branch (2,3) .done (.branch (1,3) .done .done)) (.branch (1,3) .done (.branch (1,0) .done (.branch (0,2) (.branch (0,0) .done .done) .done)))) .done)
def c30151 : Cut := ⟨30151,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12434510628763978,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]⟩
def f30151 : AnnotatedLeaf := [⟨⟨13092276833631879,[0, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2903313519249848,[0, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7623202513201392,[4, 9, 2, 7, 10, 1, 3]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5679229932943977,[4, 9, 2, 7, 10, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32278695477661262,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10480875761239574,[4, 9, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t30151 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (1,3) (.branch (0,3) .done (.branch (0,1) (.branch (2,0) .done .done) .done)) (.branch (0,3) .done (.branch (2,0) .done .done)))) .done)
def c30590 : Cut := ⟨30590,[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-12842619621236888,-8905631193640771),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f30590 : AnnotatedLeaf := [⟨⟨11162758945829183,[5, 3, 7, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨14240407602191391,[0, 9, 8, 5, 10, 3, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨14193821070609178,[0, 9, 8, 5, 3, 1, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4643450735261563,[2, 10, 3, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14930014918035426,[0, 9, 2, 10, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12887140766001191,[0, 8, 5, 3, 7, 12]⟩,(.rotate 3 .terminal)⟩]
def t30590 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (0,1) .done (.branch (2,0) .done (.branch (1,3) (.branch (2,3) .done .done) (.branch (0,3) (.branch (1,1) .done .done) .done))))) .done)
def c32711 : Cut := ⟨32711,[(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f32711 : AnnotatedLeaf := [⟨⟨19762687506383614,[0, 9, 7, 2, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨2806565606884354,[0, 7, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1645595342242035,[2, 10, 1, 5, 6, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5932063961326762,[0, 9, 7, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30610106989530281,[0, 9, 7, 2, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11300574631560886,[2, 10, 1, 6, 12, 0, 9, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t32711 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,1) .done (.branch (0,3) (.branch (2,0) .done (.branch (1,1) (.branch (2,1) (.branch (1,3) .done .done) .done) .done)) .done)) .done))
def c2636 : Cut := ⟨2636,[(61310060517579817,63668139768255964),(328952055469322472,339563412097365133),(0,14148475504056880),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-2152720621883098,0)]⟩
def f2636 : AnnotatedLeaf := [⟨⟨4138427593456965,[0, 6, 2, 10, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨23851493522160177,[0, 2, 10, 1, 11, 3, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7003177188317721,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6261787123670210,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9845093100722144,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13474140229663038,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7483475279937678,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t2636 : CornerProof.Search := (.branch (2,0) (.branch (0,1) (.branch (2,3) (.branch (2,2) (.branch (1,3) (.branch (1,2) (.branch (1,0) .done .done) .done) .done) .done) (.branch (1,3) .done .done)) .done) .done)
def c2921 : Cut := ⟨2921,[(0,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]⟩
def f2921 : AnnotatedLeaf := [⟨⟨7893868418190129,[0, 9, 6, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1117104699912437,[0, 9, 6, 1, 7, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12109056440344720,[0, 9, 6, 10, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2430602876582013,[0, 6, 3, 8, 12]⟩,.terminal⟩,⟨⟨25915028506045096,[0, 9, 6, 3, 8, 5, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨16899871651979276,[0, 9, 6, 3, 8, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5692061444874262,[0, 9, 6, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t2921 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (1,3) (.branch (2,3) (.branch (1,0) .done .done) (.branch (1,0) .done .done)) (.branch (2,3) (.branch (1,0) .done .done) .done))) .done)
def cuts : List Cut := [c29170,c29469,c29656,c30151,c30590,c32711,c2636,c2921]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29170,t29170,c29170.box),(f29469,t29469,c29469.box),(f29656,t29656,c29656.box),(f30151,t30151,c30151.box),(f30590,t30590,c30590.box),(f32711,t32711,c32711.box),(f2636,t2636,c2636.box),(f2921,t2921,c2921.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29170 : FifthStrict.CornerKernel.rawCheck f29170 t29170 c29170.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29170 : StrictCut c29170 := physical c29170 f29170 t29170 check29170
theorem check29469 : FifthStrict.CornerKernel.rawCheck f29469 t29469 c29469.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29469 : StrictCut c29469 := physical c29469 f29469 t29469 check29469
theorem check29656 : FifthStrict.CornerKernel.rawCheck f29656 t29656 c29656.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29656 : StrictCut c29656 := physical c29656 f29656 t29656 check29656
theorem check30151 : FifthStrict.CornerKernel.rawCheck f30151 t30151 c30151.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30151 : StrictCut c30151 := physical c30151 f30151 t30151 check30151
theorem check30590 : FifthStrict.CornerKernel.rawCheck f30590 t30590 c30590.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30590 : StrictCut c30590 := physical c30590 f30590 t30590 check30590
theorem check32711 : FifthStrict.CornerKernel.rawCheck f32711 t32711 c32711.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32711 : StrictCut c32711 := physical c32711 f32711 t32711 check32711
theorem check2636 : FifthStrict.CornerKernel.rawCheck f2636 t2636 c2636.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2636 : StrictCut c2636 := physical c2636 f2636 t2636 check2636
theorem check2921 : FifthStrict.CornerKernel.rawCheck f2921 t2921 c2921.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2921 : StrictCut c2921 := physical c2921 f2921 t2921 check2921
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29170
  · exact area29469
  · exact area29656
  · exact area30151
  · exact area30590
  · exact area32711
  · exact area2636
  · exact area2921
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1028
