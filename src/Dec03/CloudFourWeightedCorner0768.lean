import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0768
def c15397 : Cut := ⟨15397,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,10611356628042660),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-8839014578456656,-8159090380113836),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-1076360310941549)]⟩
def f15397 : AnnotatedLeaf := [⟨⟨6836372295694792,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20077581105667073,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17848666349273792,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2502378298014669,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20955479167008160,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨3837116822269447,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t15397 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (1,3) (.branch (2,0) .done .done) .done)) .done)
def c15451 : Cut := ⟨15451,[(0,9432317002704587),(431528502873734856,433297062311741966),(0,14148475504056880),(-16318180760227671,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,6458161865649291)]⟩
def f15451 : AnnotatedLeaf := [⟨⟨12361017647452813,[4, 0, 6, 10, 1]⟩,.terminal⟩,⟨⟨9315653603465764,[8, 0, 6, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9962480181614293,[8, 9, 6, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3290915283650848,[8, 0, 6, 1, 11]⟩,.terminal⟩,⟨⟨17781149734905874,[9, 6, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19346377586838340,[0, 6, 10, 1, 11, 7, 8, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t15451 : CornerProof.Search := (.branch (2,3) .done (.branch (2,2) (.branch (0,1) (.branch (2,0) .done .done) .done) .done))
def c15781 : Cut := ⟨15781,[(61899580330248853,62489100142917890),(332489174345336692,336026293221350912),(1768559438007110,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f15781 : AnnotatedLeaf := [⟨⟨6857300552355608,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15492816216640238,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17631423926385443,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨1997267387558155,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨18570903775807731,[0, 9, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11507882179180759,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t15781 : CornerProof.Search := (.branch (0,1) (.branch (0,3) (.branch (1,3) (.branch (2,3) .done .done) .done) .done) .done)
def c15889 : Cut := ⟨15889,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]⟩
def f15889 : AnnotatedLeaf := [⟨⟨8712480308418946,[2, 7, 10, 1, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17332915110904973,[2, 7, 10, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10342250291446373,[0, 9, 6, 2, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10536287196844488,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14376772851913280,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10756888278399873,[0, 9, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩]
def t15889 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done) .done)
def c15955 : Cut := ⟨15955,[(56593902016227524,61310060517579817),(318340698841279812,325414936593308252),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f15955 : AnnotatedLeaf := [⟨⟨17964306303892231,[0, 6, 2, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨16099349413181856,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7415417170599232,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3974120930782959,[0, 2, 10, 11, 5]⟩,.terminal⟩,⟨⟨9982021480541439,[0, 9, 2, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨16622378738930216,[0, 2, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t15955 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done)
def c16023 : Cut := ⟨16023,[(56593902016227524,58951981266903670),(367860363105478894,389083076361564214),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-12916323731298583,-10763603109415486),(-21757574346970227,-10878787173485114),(-17221764975064777,-10482419965960683),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f16023 : AnnotatedLeaf := [⟨⟨7043791154160506,[0, 9, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15123660046294756,[6, 7, 10, 1, 11, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9370664460424546,[2, 1, 4, 0, 5]⟩,.terminal⟩,⟨⟨16252894490359080,[0, 9, 2, 1, 11, 8, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10266631611111091,[2, 10, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13999952275577954,[6, 7, 10, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t16023 : CornerProof.Search := (.branch (1,3) (.branch (0,0) .done .done) (.branch (1,0) (.branch (0,0) .done .done) .done))
def c16178 : Cut := ⟨16178,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-7534522176590841,-6996342021120067),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f16178 : AnnotatedLeaf := [⟨⟨2531622291060209,[0, 6, 2, 7, 1, 11, 3, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4316035939559148,[9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨42295019893770539,[0, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11913190136945037,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4886776975649882,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6114948800943118,[0, 6, 2, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t16178 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) (.branch (2,0) .done .done) (.branch (0,3) .done .done)))
def c16619 : Cut := ⟨16619,[(61310060517579817,62489100142917890),(332489174345336692,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2039772595028460,0),(-538180155470775,0)]⟩
def f16619 : AnnotatedLeaf := [⟨⟨19812621565317141,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨3035158599001051,[2, 10, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9202984493543248,[2, 7, 1, 11, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5055732078602052,[2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25004467052349919,[0, 6, 2, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨9946630249114522,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t16619 : CornerProof.Search := (.branch (2,1) (.branch (0,3) (.branch (1,1) (.branch (0,0) .done .done) .done) .done) .done)
def cuts : List Cut := [c15397,c15451,c15781,c15889,c15955,c16023,c16178,c16619]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15397,t15397,c15397.box),(f15451,t15451,c15451.box),(f15781,t15781,c15781.box),(f15889,t15889,c15889.box),(f15955,t15955,c15955.box),(f16023,t16023,c16023.box),(f16178,t16178,c16178.box),(f16619,t16619,c16619.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15397 : FifthStrict.CornerKernel.rawCheck f15397 t15397 c15397.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15397 : StrictCut c15397 := physical c15397 f15397 t15397 check15397
theorem check15451 : FifthStrict.CornerKernel.rawCheck f15451 t15451 c15451.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15451 : StrictCut c15451 := physical c15451 f15451 t15451 check15451
theorem check15781 : FifthStrict.CornerKernel.rawCheck f15781 t15781 c15781.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15781 : StrictCut c15781 := physical c15781 f15781 t15781 check15781
theorem check15889 : FifthStrict.CornerKernel.rawCheck f15889 t15889 c15889.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15889 : StrictCut c15889 := physical c15889 f15889 t15889 check15889
theorem check15955 : FifthStrict.CornerKernel.rawCheck f15955 t15955 c15955.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15955 : StrictCut c15955 := physical c15955 f15955 t15955 check15955
theorem check16023 : FifthStrict.CornerKernel.rawCheck f16023 t16023 c16023.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16023 : StrictCut c16023 := physical c16023 f16023 t16023 check16023
theorem check16178 : FifthStrict.CornerKernel.rawCheck f16178 t16178 c16178.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16178 : StrictCut c16178 := physical c16178 f16178 t16178 check16178
theorem check16619 : FifthStrict.CornerKernel.rawCheck f16619 t16619 c16619.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16619 : StrictCut c16619 := physical c16619 f16619 t16619 check16619
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15397
  · exact area15451
  · exact area15781
  · exact area15889
  · exact area15955
  · exact area16023
  · exact area16178
  · exact area16619
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0768
