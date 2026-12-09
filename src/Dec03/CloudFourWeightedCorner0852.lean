import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0852
def c30449 : Cut := ⟨30449,[(61310060517579817,63668139768255964),(28296951008113761,42445426512170641),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-10806823974895374),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f30449 : AnnotatedLeaf := [⟨⟨39217374843365677,[4, 2, 10, 1, 11, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8883086092965474,[4, 5, 6, 10, 1]⟩,.terminal⟩,⟨⟨6699895991684223,[4, 0, 9, 5, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17257237109912560,[4, 9, 5, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t30449 : CornerProof.Search := (.branch (0,0) .done (.branch (2,0) (.branch (2,1) .done (.branch (2,3) (.branch (1,0) .done .done) .done)) .done))
def c30474 : Cut := ⟨30474,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(13598483966856391,19037877553598947),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]⟩
def f30474 : AnnotatedLeaf := [⟨⟨4213136906955489,[0, 11, 6, 2, 7, 12, 9, 1, 4]⟩,(.rotate 8 .terminal)⟩,⟨⟨46571229647715981,[0, 2, 7, 12, 3, 1, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4432236812654281,[0, 6, 2, 12, 3, 1, 5, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16840990670602183,[0, 11, 6, 2, 7, 12, 3, 1, 5]⟩,(.cut 0 5 true (.side 11 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t30474 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (2,1) .done (.branch (1,0) (.branch (1,1) .done .done) .done)) .done))
def c30478 : Cut := ⟨30478,[(70742377520284405,75458536021636699),(339563412097365133,367860363105478894),(222838489188895868,226375608064910089),(0,2719696793371278),(-12087636179704498,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195)]⟩
def f30478 : AnnotatedLeaf := [⟨⟨27658402211904739,[11, 6, 2, 7, 1, 3, 8, 4, 10, 0]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨19985022169299051,[11, 6, 2, 7, 12, 1, 5, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8831716747462079,[11, 6, 2, 7, 1, 10, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15582452909262065,[11, 2, 1, 8, 10, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩]
def t30478 : CornerProof.Search := (.branch (1,3) (.branch (0,1) .done (.branch (1,2) (.branch (2,0) .done (.branch (2,1) .done .done)) .done)) .done)
def c30533 : Cut := ⟨30533,[(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(0,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-13992684042240132,-12916323731298583),(2719696793371278,8159090380113834),(-4305441243766195,0)]⟩
def f30533 : AnnotatedLeaf := [⟨⟨10192106260650146,[0, 9, 5, 11, 4]⟩,.terminal⟩,⟨⟨14667060544432369,[5, 10, 3, 4, 0]⟩,.terminal⟩,⟨⟨11829360145394352,[0, 9, 5, 1, 4]⟩,.terminal⟩,⟨⟨35369067087451067,[0, 2, 5, 3, 7, 4, 12]⟩,(.cut 1 3 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t30533 : CornerProof.Search := (.branch (1,0) (.branch (0,1) (.branch (0,3) .done (.branch (1,1) .done (.branch (0,0) .done .done))) .done) .done)
def c30568 : Cut := ⟨30568,[(61310060517579817,63668139768255964),(84890853024341283,91965090776369723),(1768559438007110,3537118876014220),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,3399620991714097),(-4305441243766195,-2152720621883098)]⟩
def f30568 : AnnotatedLeaf := [⟨⟨21980667612473006,[0, 9, 2, 10, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨17651383303473196,[0, 2, 10, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21282557860820466,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11142985261161265,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t30568 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (1,0) .done (.branch (2,0) (.branch (2,1) .done .done) .done))))
def c30571 : Cut := ⟨30571,[(61310060517579817,66026219018932111),(91965090776369723,92849370495373278),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f30571 : AnnotatedLeaf := [⟨⟨13029021303970743,[0, 8, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨13044419723586272,[0, 8, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29488642618498769,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16495510391872150,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t30571 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (0,1) (.branch (1,1) (.branch (0,3) .done .done) .done) .done)) .done)
def c30654 : Cut := ⟨30654,[(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-6104047790116822,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f30654 : AnnotatedLeaf := [⟨⟨4433292893185794,[4, 9, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6642715277738789,[4, 9, 2, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨41886616341977243,[2, 3, 10, 1, 11, 4, 9]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨19094969525026108,[2, 10, 1, 4, 7]⟩,.terminal⟩]
def t30654 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (1,0) .done (.branch (2,3) .done (.branch (1,1) .done .done)))) .done)
def c30765 : Cut := ⟨30765,[(2358079250676146,4716158501352293),(127336279536511924,129104838974519034),(3537118876014220,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(-1359848396685640,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,4305441243766194)]⟩
def f30765 : AnnotatedLeaf := [⟨⟨9169903284466000,[0, 9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨28583120054382042,[0, 9, 2, 3, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19312557859479797,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14992012839600095,[0, 9, 8, 3, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t30765 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,1) .done (.branch (1,1) (.branch (0,3) .done .done) .done)) .done))
def cuts : List Cut := [c30449,c30474,c30478,c30533,c30568,c30571,c30654,c30765]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30449,t30449,c30449.box),(f30474,t30474,c30474.box),(f30478,t30478,c30478.box),(f30533,t30533,c30533.box),(f30568,t30568,c30568.box),(f30571,t30571,c30571.box),(f30654,t30654,c30654.box),(f30765,t30765,c30765.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30449 : FifthStrict.CornerKernel.rawCheck f30449 t30449 c30449.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30449 : StrictCut c30449 := physical c30449 f30449 t30449 check30449
theorem check30474 : FifthStrict.CornerKernel.rawCheck f30474 t30474 c30474.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30474 : StrictCut c30474 := physical c30474 f30474 t30474 check30474
theorem check30478 : FifthStrict.CornerKernel.rawCheck f30478 t30478 c30478.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30478 : StrictCut c30478 := physical c30478 f30478 t30478 check30478
theorem check30533 : FifthStrict.CornerKernel.rawCheck f30533 t30533 c30533.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30533 : StrictCut c30533 := physical c30533 f30533 t30533 check30533
theorem check30568 : FifthStrict.CornerKernel.rawCheck f30568 t30568 c30568.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30568 : StrictCut c30568 := physical c30568 f30568 t30568 check30568
theorem check30571 : FifthStrict.CornerKernel.rawCheck f30571 t30571 c30571.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30571 : StrictCut c30571 := physical c30571 f30571 t30571 check30571
theorem check30654 : FifthStrict.CornerKernel.rawCheck f30654 t30654 c30654.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30654 : StrictCut c30654 := physical c30654 f30654 t30654 check30654
theorem check30765 : FifthStrict.CornerKernel.rawCheck f30765 t30765 c30765.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30765 : StrictCut c30765 := physical c30765 f30765 t30765 check30765
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30449
  · exact area30474
  · exact area30478
  · exact area30533
  · exact area30568
  · exact area30571
  · exact area30654
  · exact area30765
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0852
