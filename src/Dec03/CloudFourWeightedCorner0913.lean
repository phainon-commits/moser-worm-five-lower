import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0913
def c29070 : Cut := ⟨29070,[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f29070 : AnnotatedLeaf := [⟨⟨20452080614763262,[0, 9, 8, 2, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨51605513423164673,[0, 9, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t29070 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) (.branch (0,3) (.branch (2,3) (.branch (0,1) (.branch (1,3) .done .done) .done) .done) .done) .done))
def c29329 : Cut := ⟨29329,[(2358079250676146,4716158501352293),(127336279536511924,141484755040568805),(21222713256085320,24759832132099540),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]⟩
def f29329 : AnnotatedLeaf := [⟨⟨44792351461806622,[0, 9, 3, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27265242576121313,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t29329 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,1) .done (.branch (2,3) (.branch (0,3) .done (.branch (0,0) .done .done)) .done))) .done)
def c29840 : Cut := ⟨29840,[(63668139768255964,66026219018932111),(318340698841279812,321877817717294032),(7074237752028440,8842797190035550),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]⟩
def f29840 : AnnotatedLeaf := [⟨⟨38394610321103697,[2, 10, 11, 5, 0]⟩,.terminal⟩,⟨⟨33662983716824238,[7, 3, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩]
def t29840 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done (.branch (0,0) (.branch (2,3) (.branch (0,3) .done (.branch (1,0) .done .done)) .done) .done)) .done)
def c29849 : Cut := ⟨29849,[(64847179393594037,66026219018932111),(311266461089251372,318340698841279812),(7958517471031995,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-11839963420357035,-9687242798473938),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]⟩
def f29849 : AnnotatedLeaf := [⟨⟨38783091041133458,[0, 9, 2, 10, 3, 5]⟩,.terminal⟩,⟨⟨33274502996794477,[0, 9, 6, 7, 10, 3, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29849 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (2,3) (.branch (0,1) (.branch (0,0) (.branch (2,0) .done .done) .done) .done) .done)))
def c29892 : Cut := ⟨29892,[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(219301370312881648,226375608064910089),(-12238635570170754,-10878787173485114),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f29892 : AnnotatedLeaf := [⟨⟨45000364946374709,[0, 2, 7, 12, 1, 8, 5, 4, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27057229091553226,[0, 6, 2, 7, 1, 9, 5, 4, 11]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t29892 : CornerProof.Search := (.branch (1,1) (.branch (1,0) (.branch (0,0) .done (.branch (0,1) .done (.branch (2,1) (.branch (0,3) .done .done) .done))) .done) .done)
def c30176 : Cut := ⟨30176,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,1359848396685639),(0,2152720621883097)]⟩
def f30176 : AnnotatedLeaf := [⟨⟨29646947892395732,[0, 2, 10, 1, 11, 8, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42410646145532203,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t30176 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done (.branch (0,0) .done (.branch (1,3) (.branch (0,1) (.branch (2,0) .done .done) .done) .done))) .done)
def c30179 : Cut := ⟨30179,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-8159090380113836,-2719696793371279),(-6458161865649292,-2152720621883098),(0,1359848396685639),(1076360310941548,2152720621883097)]⟩
def f30179 : AnnotatedLeaf := [⟨⟨49970491954741356,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22087102083186579,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t30179 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (1,0) .done (.branch (0,3) .done (.branch (2,1) (.branch (2,0) .done .done) .done))) .done) .done)
def c30441 : Cut := ⟨30441,[(58951981266903670,61310060517579817),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f30441 : AnnotatedLeaf := [⟨⟨39118825242039486,[4, 9, 2, 10, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32938768795888449,[4, 5, 6, 1, 11]⟩,.terminal⟩]
def t30441 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (2,3) (.branch (0,1) (.branch (2,1) .done (.branch (1,3) .done .done)) .done) .done) .done))
def cuts : List Cut := [c29070,c29329,c29840,c29849,c29892,c30176,c30179,c30441]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29070,t29070,c29070.box),(f29329,t29329,c29329.box),(f29840,t29840,c29840.box),(f29849,t29849,c29849.box),(f29892,t29892,c29892.box),(f30176,t30176,c30176.box),(f30179,t30179,c30179.box),(f30441,t30441,c30441.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29070 : FifthStrict.CornerKernel.rawCheck f29070 t29070 c29070.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29070 : StrictCut c29070 := physical c29070 f29070 t29070 check29070
theorem check29329 : FifthStrict.CornerKernel.rawCheck f29329 t29329 c29329.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29329 : StrictCut c29329 := physical c29329 f29329 t29329 check29329
theorem check29840 : FifthStrict.CornerKernel.rawCheck f29840 t29840 c29840.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29840 : StrictCut c29840 := physical c29840 f29840 t29840 check29840
theorem check29849 : FifthStrict.CornerKernel.rawCheck f29849 t29849 c29849.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29849 : StrictCut c29849 := physical c29849 f29849 t29849 check29849
theorem check29892 : FifthStrict.CornerKernel.rawCheck f29892 t29892 c29892.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29892 : StrictCut c29892 := physical c29892 f29892 t29892 check29892
theorem check30176 : FifthStrict.CornerKernel.rawCheck f30176 t30176 c30176.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30176 : StrictCut c30176 := physical c30176 f30176 t30176 check30176
theorem check30179 : FifthStrict.CornerKernel.rawCheck f30179 t30179 c30179.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30179 : StrictCut c30179 := physical c30179 f30179 t30179 check30179
theorem check30441 : FifthStrict.CornerKernel.rawCheck f30441 t30441 c30441.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30441 : StrictCut c30441 := physical c30441 f30441 t30441 check30441
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29070
  · exact area29329
  · exact area29840
  · exact area29849
  · exact area29892
  · exact area30176
  · exact area30179
  · exact area30441
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0913
