import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0345
def c26174 : Cut := ⟨26174,[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,2152720621883097)]⟩
def f26174 : AnnotatedLeaf := [⟨⟨774448288126709,[4, 8, 2, 1, 11, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17159717062689562,[0, 2, 5, 1, 11, 4]⟩,.terminal⟩,⟨⟨5645881977978712,[2, 1, 6, 7, 12]⟩,.terminal⟩,⟨⟨48477546709132950,[7, 9, 5, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t26174 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done .done) .done)
def c26267 : Cut := ⟨26267,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,226375608064910089),(10878787173485113,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,21757574346970226),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389)]⟩
def f26267 : AnnotatedLeaf := [⟨⟨12459117792724771,[0, 11, 5, 1, 4]⟩,.terminal⟩,⟨⟨22678053977939000,[0, 5, 9, 1, 7, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17471746027379651,[0, 11, 5, 3, 7, 10]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19448676239884512,[5, 9, 1, 7, 0, 2]⟩,(.cut 2 4 true (.side 7 true) .terminal .terminal)⟩]
def t26267 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) .done .done))
def c26272 : Cut := ⟨26272,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(-8610882487532389,-751933243576764),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]⟩
def f26272 : AnnotatedLeaf := [⟨⟨27185720680032185,[0, 5, 1, 7, 10]⟩,.terminal⟩,⟨⟨5088773728060173,[0, 5, 6, 1, 7]⟩,.terminal⟩,⟨⟨22559870084171979,[0, 5, 12, 1, 7]⟩,.terminal⟩,⟨⟨17223229545663597,[0, 11, 5, 1, 7]⟩,.terminal⟩]
def t26272 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done .done))
def c26331 : Cut := ⟨26331,[(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(165392354443375,2152720621883097)]⟩
def f26331 : AnnotatedLeaf := [⟨⟨11507093376205919,[4, 7, 0, 2, 8, 5, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨31466670443742686,[0, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22897834058165750,[7, 0, 2, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨6185996159813579,[4, 7, 9, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩]
def t26331 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done .done))
def c26336 : Cut := ⟨26336,[(1179039625338073,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9418152720738549,9687242798473936),(-5439393586742557,-4079545190056918),(588923113192283,2152720621883097)]⟩
def f26336 : AnnotatedLeaf := [⟨⟨11507093376205919,[4, 7, 0, 2, 8, 5, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨31466670443742686,[0, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22897834058165750,[7, 0, 2, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨6185996159813579,[4, 7, 9, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩]
def t26336 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) .done .done))
def c26566 : Cut := ⟨26566,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-6799241983428197),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,-538180155470775)]⟩
def f26566 : AnnotatedLeaf := [⟨⟨7676338655359291,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22741321626368211,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19513198627198706,[2, 10, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22126735129001726,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26566 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c26663 : Cut := ⟨26663,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,-42452010951504),(-1359848396685640,-679924198342820),(0,2152720621883097)]⟩
def f26663 : AnnotatedLeaf := [⟨⟨11873634276726294,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25019198290702251,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5003957184076326,[0, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨30160804286423063,[0, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t26663 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c26721 : Cut := ⟨26721,[(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f26721 : AnnotatedLeaf := [⟨⟨10656616389301206,[0, 2, 10, 1, 8, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30786504586805988,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2233931331803692,[4, 9, 7, 10, 1]⟩,.terminal⟩,⟨⟨28380541730017048,[9, 7, 10, 1, 8, 5, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t26721 : CornerProof.Search := (.branch (1,0) (.branch (2,3) .done .done) .done)
def cuts : List Cut := [c26174,c26267,c26272,c26331,c26336,c26566,c26663,c26721]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26174,t26174,c26174.box),(f26267,t26267,c26267.box),(f26272,t26272,c26272.box),(f26331,t26331,c26331.box),(f26336,t26336,c26336.box),(f26566,t26566,c26566.box),(f26663,t26663,c26663.box),(f26721,t26721,c26721.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26174 : FifthStrict.CornerKernel.rawCheck f26174 t26174 c26174.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26174 : StrictCut c26174 := physical c26174 f26174 t26174 check26174
theorem check26267 : FifthStrict.CornerKernel.rawCheck f26267 t26267 c26267.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26267 : StrictCut c26267 := physical c26267 f26267 t26267 check26267
theorem check26272 : FifthStrict.CornerKernel.rawCheck f26272 t26272 c26272.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26272 : StrictCut c26272 := physical c26272 f26272 t26272 check26272
theorem check26331 : FifthStrict.CornerKernel.rawCheck f26331 t26331 c26331.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26331 : StrictCut c26331 := physical c26331 f26331 t26331 check26331
theorem check26336 : FifthStrict.CornerKernel.rawCheck f26336 t26336 c26336.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26336 : StrictCut c26336 := physical c26336 f26336 t26336 check26336
theorem check26566 : FifthStrict.CornerKernel.rawCheck f26566 t26566 c26566.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26566 : StrictCut c26566 := physical c26566 f26566 t26566 check26566
theorem check26663 : FifthStrict.CornerKernel.rawCheck f26663 t26663 c26663.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26663 : StrictCut c26663 := physical c26663 f26663 t26663 check26663
theorem check26721 : FifthStrict.CornerKernel.rawCheck f26721 t26721 c26721.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26721 : StrictCut c26721 := physical c26721 f26721 t26721 check26721
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26174
  · exact area26267
  · exact area26272
  · exact area26331
  · exact area26336
  · exact area26566
  · exact area26663
  · exact area26721
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0345
