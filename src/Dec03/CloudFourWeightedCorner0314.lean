import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0314
def c7899 : Cut := ⟨7899,[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f7899 : AnnotatedLeaf := [⟨⟨16941937451126609,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨34484756837867225,[2, 7, 1, 8, 5, 12, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨14101468383152874,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6529431365781226,[0, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t7899 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c7928 : Cut := ⟨7928,[(58951981266903670,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12752059078201901,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f7928 : AnnotatedLeaf := [⟨⟨13429678329670712,[0, 6, 2, 10, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1440251522561306,[0, 2, 10, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30039517910926663,[0, 9, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨27148146274769253,[0, 9, 2, 10, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t7928 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c7964 : Cut := ⟨7964,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f7964 : AnnotatedLeaf := [⟨⟨13853141989369892,[4, 0, 9, 6, 2, 10, 1, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17547791216614044,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨358780669437554,[4, 0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨40297880162506444,[4, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t7964 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def c7967 : Cut := ⟨7967,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f7967 : AnnotatedLeaf := [⟨⟨2456498576869996,[0, 6, 2, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨34572970248891615,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11077799079290794,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23950326132875530,[4, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t7967 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c8137 : Cut := ⟨8137,[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f8137 : AnnotatedLeaf := [⟨⟨6745194860760874,[4, 0, 8, 5, 10, 1]⟩,.terminal⟩,⟨⟨11013583152924043,[4, 12, 0, 10, 1, 6]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10640961804938872,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨43657854219304144,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩]
def t8137 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done .done) .done)
def c8140 : Cut := ⟨8140,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f8140 : AnnotatedLeaf := [⟨⟨18957736826892221,[0, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32204423802210026,[9, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨87102138809136,[9, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨20808331270016550,[9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t8140 : CornerProof.Search := (.branch (0,3) (.branch (0,0) .done .done) .done)
def c8142 : Cut := ⟨8142,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,6650886386087193),(-21757574346970227,-16318180760227671),(320010657426199,4305441243766194),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f8142 : AnnotatedLeaf := [⟨⟨1035991269896889,[8, 1, 11, 4, 7, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2976934552785865,[8, 1, 4, 7, 9]⟩,.terminal⟩,⟨⟨11894769717701111,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨56149898497544069,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t8142 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c8155 : Cut := ⟨8155,[(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f8155 : AnnotatedLeaf := [⟨⟨50386472857403819,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨320040345474983,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2002114775968795,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19348966059080337,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t8155 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def cuts : List Cut := [c7899,c7928,c7964,c7967,c8137,c8140,c8142,c8155]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7899,t7899,c7899.box),(f7928,t7928,c7928.box),(f7964,t7964,c7964.box),(f7967,t7967,c7967.box),(f8137,t8137,c8137.box),(f8140,t8140,c8140.box),(f8142,t8142,c8142.box),(f8155,t8155,c8155.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7899 : FifthStrict.CornerKernel.rawCheck f7899 t7899 c7899.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7899 : StrictCut c7899 := physical c7899 f7899 t7899 check7899
theorem check7928 : FifthStrict.CornerKernel.rawCheck f7928 t7928 c7928.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7928 : StrictCut c7928 := physical c7928 f7928 t7928 check7928
theorem check7964 : FifthStrict.CornerKernel.rawCheck f7964 t7964 c7964.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7964 : StrictCut c7964 := physical c7964 f7964 t7964 check7964
theorem check7967 : FifthStrict.CornerKernel.rawCheck f7967 t7967 c7967.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7967 : StrictCut c7967 := physical c7967 f7967 t7967 check7967
theorem check8137 : FifthStrict.CornerKernel.rawCheck f8137 t8137 c8137.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8137 : StrictCut c8137 := physical c8137 f8137 t8137 check8137
theorem check8140 : FifthStrict.CornerKernel.rawCheck f8140 t8140 c8140.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8140 : StrictCut c8140 := physical c8140 f8140 t8140 check8140
theorem check8142 : FifthStrict.CornerKernel.rawCheck f8142 t8142 c8142.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8142 : StrictCut c8142 := physical c8142 f8142 t8142 check8142
theorem check8155 : FifthStrict.CornerKernel.rawCheck f8155 t8155 c8155.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8155 : StrictCut c8155 := physical c8155 f8155 t8155 check8155
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7899
  · exact area7928
  · exact area7964
  · exact area7967
  · exact area8137
  · exact area8140
  · exact area8142
  · exact area8155
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0314
