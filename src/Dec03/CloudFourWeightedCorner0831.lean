import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0831
def c6176 : Cut := ⟨6176,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(0,2719696793371278),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6176 : AnnotatedLeaf := [⟨⟨12516141782229642,[0, 9, 2, 7, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19730140099995546,[0, 9, 2, 7, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨31394457935074042,[0, 9, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨8416854220628704,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t6176 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done (.branch (2,3) (.branch (0,3) .done .done) .done))) .done)
def c6224 : Cut := ⟨6224,[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6224 : AnnotatedLeaf := [⟨⟨12669192845058283,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13361391928444674,[4, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9019948044566152,[5, 0, 9, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨37007061219858825,[5, 0, 9, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t6224 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done (.branch (2,3) (.branch (2,1) (.branch (1,3) .done .done) .done) .done)) .done)
def c6493 : Cut := ⟨6493,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6493 : AnnotatedLeaf := [⟨⟨26152237041596043,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14363561899043522,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5732731410892408,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25809063686395961,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t6493 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (1,3) .done (.branch (1,1) .done (.branch (2,0) .done .done)))) .done)
def c6578 : Cut := ⟨6578,[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6578 : AnnotatedLeaf := [⟨⟨15345811807273837,[4, 0, 9, 8, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨428928665175883,[4, 0, 9, 2, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨37555187412977060,[4, 0, 9, 2, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18727666152501154,[4, 0, 9, 2, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t6578 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (0,3) (.branch (2,3) (.branch (0,1) .done .done) .done) .done)) .done)
def c6604 : Cut := ⟨6604,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6604 : AnnotatedLeaf := [⟨⟨22999285291008202,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4227770074922335,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11504023783250404,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨33326514888746993,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t6604 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) (.branch (0,0) (.branch (0,3) .done (.branch (2,0) .done .done)) .done) .done))
def c6753 : Cut := ⟨6753,[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8340642730884127,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6753 : AnnotatedLeaf := [⟨⟨3838153006634596,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5809882894635333,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨26653134139413793,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨35756423997244212,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩]
def t6753 : CornerProof.Search := (.branch (2,0) (.branch (0,1) .done (.branch (0,3) .done (.branch (0,0) .done (.branch (1,3) .done .done)))) .done)
def c6847 : Cut := ⟨6847,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6847 : AnnotatedLeaf := [⟨⟨364526830216514,[0, 9, 6, 2, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9734729617636059,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11574895597520843,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨50383441992554517,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6847 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (2,0) .done (.branch (0,0) (.branch (1,0) .done .done) .done))))
def c7371 : Cut := ⟨7371,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f7371 : AnnotatedLeaf := [⟨⟨10224060344841453,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨4805025694545591,[2, 7, 10, 1, 12, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨24816735186430123,[6, 2, 7, 1, 8, 12, 0]⟩,.terminal⟩,⟨⟨32211772812110766,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t7371 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (1,3) (.branch (2,1) (.branch (1,1) .done .done) .done) .done)))
def cuts : List Cut := [c6176,c6224,c6493,c6578,c6604,c6753,c6847,c7371]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6176,t6176,c6176.box),(f6224,t6224,c6224.box),(f6493,t6493,c6493.box),(f6578,t6578,c6578.box),(f6604,t6604,c6604.box),(f6753,t6753,c6753.box),(f6847,t6847,c6847.box),(f7371,t7371,c7371.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6176 : FifthStrict.CornerKernel.rawCheck f6176 t6176 c6176.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6176 : StrictCut c6176 := physical c6176 f6176 t6176 check6176
theorem check6224 : FifthStrict.CornerKernel.rawCheck f6224 t6224 c6224.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6224 : StrictCut c6224 := physical c6224 f6224 t6224 check6224
theorem check6493 : FifthStrict.CornerKernel.rawCheck f6493 t6493 c6493.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6493 : StrictCut c6493 := physical c6493 f6493 t6493 check6493
theorem check6578 : FifthStrict.CornerKernel.rawCheck f6578 t6578 c6578.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6578 : StrictCut c6578 := physical c6578 f6578 t6578 check6578
theorem check6604 : FifthStrict.CornerKernel.rawCheck f6604 t6604 c6604.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6604 : StrictCut c6604 := physical c6604 f6604 t6604 check6604
theorem check6753 : FifthStrict.CornerKernel.rawCheck f6753 t6753 c6753.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6753 : StrictCut c6753 := physical c6753 f6753 t6753 check6753
theorem check6847 : FifthStrict.CornerKernel.rawCheck f6847 t6847 c6847.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6847 : StrictCut c6847 := physical c6847 f6847 t6847 check6847
theorem check7371 : FifthStrict.CornerKernel.rawCheck f7371 t7371 c7371.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7371 : StrictCut c7371 := physical c7371 f7371 t7371 check7371
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6176
  · exact area6224
  · exact area6493
  · exact area6578
  · exact area6604
  · exact area6753
  · exact area6847
  · exact area7371
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0831
