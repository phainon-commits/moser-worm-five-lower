import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0558
def c32117 : Cut := ⟨32117,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-6458161865649292,-703845608195553),(-1359848396685640,0),(0,2152720621883097)]⟩
def f32117 : AnnotatedLeaf := [⟨⟨1376092377514498,[0, 2, 12, 1, 8, 5, 10, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨38167057881618531,[0, 6, 2, 7, 12, 1, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27727001285328630,[0, 6, 2, 7, 12, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4787442493466274,[0, 2, 7, 12, 1, 8, 5, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t32117 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (2,1) .done .done) .done))
def c32142 : Cut := ⟨32142,[(7074237752028440,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]⟩
def f32142 : AnnotatedLeaf := [⟨⟨15019863243810942,[2, 5, 6, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29146242441625887,[8, 2, 6, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20392601826686159,[8, 0, 2, 6, 10, 1, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7498886525804946,[8, 12, 2, 6, 1, 7]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t32142 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (1,3) .done .done) .done))
def c32153 : Cut := ⟨32153,[(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9266259275674269),(-5439393586742557,0),(0,4243529358968807)]⟩
def f32153 : AnnotatedLeaf := [⟨⟨22681352702536462,[4, 0, 2, 1, 11]⟩,.terminal⟩,⟨⟨6229442199088841,[5, 1, 4, 8]⟩,.terminal⟩,⟨⟨27146649251104969,[4, 0, 2, 1, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16000149885197662,[4, 0, 5, 6, 1, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t32153 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,0) .done .done)) .done)
def c32322 : Cut := ⟨32322,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f32322 : AnnotatedLeaf := [⟨⟨18184658066172245,[4, 7, 0, 2, 3, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨20096749846755461,[2, 8, 5, 10, 1, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨28045964702013675,[4, 7, 0, 2, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5730221422986553,[9, 10, 1, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩]
def t32322 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (1,0) .done .done)) .done)
def c32385 : Cut := ⟨32385,[(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,5984451639564252),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]⟩
def f32385 : AnnotatedLeaf := [⟨⟨5346304969732037,[9, 2, 10, 1, 6, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28261139025843330,[9, 2, 8, 1, 6, 4, 0]⟩,(.cut 3 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2667230791793903,[9, 2, 5, 10, 1, 6, 4, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨35782919250558663,[9, 2, 5, 1, 11, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t32385 : CornerProof.Search := (.branch (1,0) (.branch (2,3) (.branch (0,0) .done .done) .done) .done)
def c32526 : Cut := ⟨32526,[(9432317002704587,14148475504056880),(130873398412526144,134410517288540364),(3537118876014220,14148475504056880),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(-1359848396685640,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]⟩
def f32526 : AnnotatedLeaf := [⟨⟨24406899477831282,[0, 9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12369994798690841,[0, 9, 8, 2, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17583681230706891,[0, 9, 8, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17697018530698921,[0, 8, 2, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t32526 : CornerProof.Search := (.branch (0,3) (.branch (2,1) (.branch (0,0) .done .done) .done) .done)
def c32552 : Cut := ⟨32552,[(56593902016227524,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-6458161865649292,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f32552 : AnnotatedLeaf := [⟨⟨30316447968969047,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15808837333314933,[0, 9, 7, 8, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2645368088084462,[0, 9, 2, 1, 5, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23286940647559491,[0, 2, 1, 6, 12]⟩,.terminal⟩]
def t32552 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) (.branch (2,3) .done .done) .done))
def c32630 : Cut := ⟨32630,[(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f32630 : AnnotatedLeaf := [⟨⟨31635448320717669,[0, 9, 2, 8, 10, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨10112908911964564,[0, 8, 3, 6, 12]⟩,.terminal⟩,⟨⟨10483035986332113,[0, 7, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19826200818913588,[0, 9, 7, 8, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32630 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) (.branch (1,0) .done .done) .done))
def cuts : List Cut := [c32117,c32142,c32153,c32322,c32385,c32526,c32552,c32630]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32117,t32117,c32117.box),(f32142,t32142,c32142.box),(f32153,t32153,c32153.box),(f32322,t32322,c32322.box),(f32385,t32385,c32385.box),(f32526,t32526,c32526.box),(f32552,t32552,c32552.box),(f32630,t32630,c32630.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32117 : FifthStrict.CornerKernel.rawCheck f32117 t32117 c32117.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32117 : StrictCut c32117 := physical c32117 f32117 t32117 check32117
theorem check32142 : FifthStrict.CornerKernel.rawCheck f32142 t32142 c32142.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32142 : StrictCut c32142 := physical c32142 f32142 t32142 check32142
theorem check32153 : FifthStrict.CornerKernel.rawCheck f32153 t32153 c32153.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32153 : StrictCut c32153 := physical c32153 f32153 t32153 check32153
theorem check32322 : FifthStrict.CornerKernel.rawCheck f32322 t32322 c32322.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32322 : StrictCut c32322 := physical c32322 f32322 t32322 check32322
theorem check32385 : FifthStrict.CornerKernel.rawCheck f32385 t32385 c32385.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32385 : StrictCut c32385 := physical c32385 f32385 t32385 check32385
theorem check32526 : FifthStrict.CornerKernel.rawCheck f32526 t32526 c32526.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32526 : StrictCut c32526 := physical c32526 f32526 t32526 check32526
theorem check32552 : FifthStrict.CornerKernel.rawCheck f32552 t32552 c32552.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32552 : StrictCut c32552 := physical c32552 f32552 t32552 check32552
theorem check32630 : FifthStrict.CornerKernel.rawCheck f32630 t32630 c32630.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32630 : StrictCut c32630 := physical c32630 f32630 t32630 check32630
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32117
  · exact area32142
  · exact area32153
  · exact area32322
  · exact area32385
  · exact area32526
  · exact area32552
  · exact area32630
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0558
