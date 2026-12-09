import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0936
def c13356 : Cut := ⟨13356,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(2652839157010665,3537118876014220),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f13356 : AnnotatedLeaf := [⟨⟨24409040236892555,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18757969901616211,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5149957614984996,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23740626284434173,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13356 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (0,3) .done (.branch (2,0) (.branch (1,3) (.branch (0,0) .done .done) .done) .done))))
def c13413 : Cut := ⟨13413,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f13413 : AnnotatedLeaf := [⟨⟨31055451774332398,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22054136886835731,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5706226964747863,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13241778412011941,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t13413 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done (.branch (0,3) .done .done)) .done)) .done))
def c15235 : Cut := ⟨15235,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15235 : AnnotatedLeaf := [⟨⟨6981450317487261,[0, 2, 3, 5, 12]⟩,.terminal⟩,⟨⟨26989538574991506,[0, 2, 10, 3, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10785788860772017,[0, 7, 3, 4, 12]⟩,.terminal⟩,⟨⟨27300816284677150,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t15235 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (1,1) (.branch (2,0) (.branch (0,1) (.branch (1,0) .done .done) .done) .done) .done) .done))
def c15376 : Cut := ⟨15376,[(68384298269608258,70742377520284405),(343542670832881130,343984810692382908),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-7803612254326228,-7534522176590841),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f15376 : AnnotatedLeaf := [⟨⟨24893191583460499,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8470943821193620,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2555331473260394,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36138127160013421,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t15376 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done (.branch (0,3) .done (.branch (0,1) .done (.branch (2,3) .done .done)))) .done))
def c15766 : Cut := ⟨15766,[(70742377520284405,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f15766 : AnnotatedLeaf := [⟨⟨9127665635729092,[0, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2470930341390576,[0, 9, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34064824313069371,[0, 9, 7, 8, 10, 11, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨26394173747738895,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t15766 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) (.branch (0,1) .done (.branch (1,0) .done (.branch (0,3) (.branch (2,3) .done .done) .done))) .done))
def c16394 : Cut := ⟨16394,[(0,2358079250676146),(125567720098504814,127336279536511924),(0,14148475504056880),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-1359848396685640),(29960106449089,6458161865649291)]⟩
def f16394 : AnnotatedLeaf := [⟨⟨13984767362613560,[0, 2, 8, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1166322055370080,[4, 7, 9, 1, 6]⟩,.terminal⟩,⟨⟨44668333280823132,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12238171339121163,[0, 2, 8, 3, 10, 1, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t16394 : CornerProof.Search := (.branch (2,0) (.branch (1,3) (.branch (0,0) .done (.branch (0,3) .done (.branch (2,2) (.branch (2,3) .done .done) .done))) .done) .done)
def c16448 : Cut := ⟨16448,[(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(9149062643003162,9687242798473936),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f16448 : AnnotatedLeaf := [⟨⟨49475041326599280,[9, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨5721426139394451,[4, 7, 12, 9, 1, 11, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨936677744826258,[4, 7, 12, 9, 10, 1, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15924448827107945,[4, 7, 0, 8, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩]
def t16448 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (1,3) .done (.branch (1,0) .done (.branch (0,1) .done (.branch (0,0) .done .done)))) .done) .done)
def c16799 : Cut := ⟨16799,[(73100456770960552,75458536021636699),(351943328163414903,353711887601422013),(3537118876014220,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-6458161865649292,0)]⟩
def f16799 : AnnotatedLeaf := [⟨⟨23200785849939171,[0, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24186199028853719,[2, 7, 10, 1, 8, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨15457373968436743,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9213235190698302,[4, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t16799 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) (.branch (2,1) .done (.branch (1,0) .done (.branch (0,0) .done (.branch (1,1) .done .done)))) .done))
def cuts : List Cut := [c13356,c13413,c15235,c15376,c15766,c16394,c16448,c16799]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f13356,t13356,c13356.box),(f13413,t13413,c13413.box),(f15235,t15235,c15235.box),(f15376,t15376,c15376.box),(f15766,t15766,c15766.box),(f16394,t16394,c16394.box),(f16448,t16448,c16448.box),(f16799,t16799,c16799.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check13356 : FifthStrict.CornerKernel.rawCheck f13356 t13356 c13356.box = true := check_of_batch batchCheckOK 0 rfl
theorem area13356 : StrictCut c13356 := physical c13356 f13356 t13356 check13356
theorem check13413 : FifthStrict.CornerKernel.rawCheck f13413 t13413 c13413.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13413 : StrictCut c13413 := physical c13413 f13413 t13413 check13413
theorem check15235 : FifthStrict.CornerKernel.rawCheck f15235 t15235 c15235.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15235 : StrictCut c15235 := physical c15235 f15235 t15235 check15235
theorem check15376 : FifthStrict.CornerKernel.rawCheck f15376 t15376 c15376.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15376 : StrictCut c15376 := physical c15376 f15376 t15376 check15376
theorem check15766 : FifthStrict.CornerKernel.rawCheck f15766 t15766 c15766.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15766 : StrictCut c15766 := physical c15766 f15766 t15766 check15766
theorem check16394 : FifthStrict.CornerKernel.rawCheck f16394 t16394 c16394.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16394 : StrictCut c16394 := physical c16394 f16394 t16394 check16394
theorem check16448 : FifthStrict.CornerKernel.rawCheck f16448 t16448 c16448.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16448 : StrictCut c16448 := physical c16448 f16448 t16448 check16448
theorem check16799 : FifthStrict.CornerKernel.rawCheck f16799 t16799 c16799.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16799 : StrictCut c16799 := physical c16799 f16799 t16799 check16799
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area13356
  · exact area13413
  · exact area15235
  · exact area15376
  · exact area15766
  · exact area16394
  · exact area16448
  · exact area16799
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0936
