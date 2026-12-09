import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0191
def c6484 : Cut := ⟨6484,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-7534522176590841,-6996342021120067),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6484 : AnnotatedLeaf := [⟨⟨17223405455474049,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨59401110050131,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨2516832186702003,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6165226278887317,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨29594632739624542,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16498096267189891,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t6484 : CornerProof.Search := (.branch (0,0) .done .done)
def c6567 : Cut := ⟨6567,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,14910534219544867),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6567 : AnnotatedLeaf := [⟨⟨2266916560165682,[9, 2, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12408104835198402,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12784040328106160,[0, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12464435210819206,[9, 8, 10, 1, 4, 7]⟩,(.cut 3 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22992549130944754,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9141547972693729,[9, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t6567 : CornerProof.Search := (.branch (0,0) .done .done)
def c6595 : Cut := ⟨6595,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6595 : AnnotatedLeaf := [⟨⟨9137336791920301,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4570763290364913,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9520766347049027,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17662313593459935,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 3 9 true (.side 7 true) (.cut 1 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9772768326898292,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21393645688235466,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t6595 : CornerProof.Search := (.branch (2,3) .done .done)
def c6596 : Cut := ⟨6596,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6596 : AnnotatedLeaf := [⟨⟨9137336791920301,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4570763290364913,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨9520766347049027,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17662313593459935,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9772768326898292,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21393645688235466,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t6596 : CornerProof.Search := (.branch (2,3) .done .done)
def c6694 : Cut := ⟨6694,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6694 : AnnotatedLeaf := [⟨⟨5004519089194633,[4, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15590594336524440,[2, 7, 10, 1, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2388634878920263,[4, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1472369103993234,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 1 6 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨32612370160693193,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14989106468602169,[4, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t6694 : CornerProof.Search := (.branch (1,3) .done .done)
def c6979 : Cut := ⟨6979,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-8610882487532389,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6979 : AnnotatedLeaf := [⟨⟨3865449644369812,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16097533185426597,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8034587315545476,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16826628350304697,[0, 6, 2, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14769780863749069,[0, 6, 2, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12463614678532281,[0, 9, 6, 2, 1, 4]⟩,(.rotate 4 .terminal)⟩]
def t6979 : CornerProof.Search := (.branch (2,0) .done .done)
def c7082 : Cut := ⟨7082,[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12640920327461563),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f7082 : AnnotatedLeaf := [⟨⟨130963236012053,[8, 0, 2, 1, 11, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨8252091441801292,[2, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨16015154510061774,[9, 6, 1, 11, 7, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22766161896645718,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨417218297338403,[4, 0, 2, 6, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨24476004656068694,[2, 6, 10, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t7082 : CornerProof.Search := (.branch (0,0) .done .done)
def c7087 : Cut := ⟨7087,[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f7087 : AnnotatedLeaf := [⟨⟨130963236012053,[8, 0, 2, 1, 11, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨8252091441801292,[2, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨16015154510061774,[9, 6, 1, 11, 7, 8]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22766161896645718,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨417218297338403,[4, 0, 2, 6, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨24476004656068694,[2, 6, 10, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t7087 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c6484,c6567,c6595,c6596,c6694,c6979,c7082,c7087]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6484,t6484,c6484.box),(f6567,t6567,c6567.box),(f6595,t6595,c6595.box),(f6596,t6596,c6596.box),(f6694,t6694,c6694.box),(f6979,t6979,c6979.box),(f7082,t7082,c7082.box),(f7087,t7087,c7087.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6484 : FifthStrict.CornerKernel.rawCheck f6484 t6484 c6484.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6484 : StrictCut c6484 := physical c6484 f6484 t6484 check6484
theorem check6567 : FifthStrict.CornerKernel.rawCheck f6567 t6567 c6567.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6567 : StrictCut c6567 := physical c6567 f6567 t6567 check6567
theorem check6595 : FifthStrict.CornerKernel.rawCheck f6595 t6595 c6595.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6595 : StrictCut c6595 := physical c6595 f6595 t6595 check6595
theorem check6596 : FifthStrict.CornerKernel.rawCheck f6596 t6596 c6596.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6596 : StrictCut c6596 := physical c6596 f6596 t6596 check6596
theorem check6694 : FifthStrict.CornerKernel.rawCheck f6694 t6694 c6694.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6694 : StrictCut c6694 := physical c6694 f6694 t6694 check6694
theorem check6979 : FifthStrict.CornerKernel.rawCheck f6979 t6979 c6979.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6979 : StrictCut c6979 := physical c6979 f6979 t6979 check6979
theorem check7082 : FifthStrict.CornerKernel.rawCheck f7082 t7082 c7082.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7082 : StrictCut c7082 := physical c7082 f7082 t7082 check7082
theorem check7087 : FifthStrict.CornerKernel.rawCheck f7087 t7087 c7087.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7087 : StrictCut c7087 := physical c7087 f7087 t7087 check7087
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6484
  · exact area6567
  · exact area6595
  · exact area6596
  · exact area6694
  · exact area6979
  · exact area7082
  · exact area7087
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0191
