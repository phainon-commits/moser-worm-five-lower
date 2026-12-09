import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0528
def c13401 : Cut := ⟨13401,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f13401 : AnnotatedLeaf := [⟨⟨25837599836920203,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26049923878821233,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3128870436796099,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17041199885390399,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13401 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (0,3) .done .done) .done))
def c15282 : Cut := ⟨15282,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15282 : AnnotatedLeaf := [⟨⟨14788792986475381,[0, 2, 3, 5, 12]⟩,.terminal⟩,⟨⟨9213899417600143,[0, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20309123680453972,[0, 9, 2, 7, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27745777953398438,[0, 2, 7, 10, 3, 4, 5, 12]⟩,.terminal⟩]
def t15282 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (1,0) .done .done)))
def c15368 : Cut := ⟨15368,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f15368 : AnnotatedLeaf := [⟨⟨24893191583460499,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8470943821193620,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2555331473260394,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36138127160013421,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t15368 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (2,1) .done .done)))
def c15441 : Cut := ⟨15441,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f15441 : AnnotatedLeaf := [⟨⟨47182580013659208,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1959559218212102,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9183698575913072,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13731756230143552,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t15441 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,1) .done .done) .done))
def c15443 : Cut := ⟨15443,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f15443 : AnnotatedLeaf := [⟨⟨1859567773450304,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32296458611322571,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨34913527661998637,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2988039991156422,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t15443 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def c15509 : Cut := ⟨15509,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,10611356628042660),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,13598483966856391),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f15509 : AnnotatedLeaf := [⟨⟨42513448769391076,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24043817690605,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨16670757198760964,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12849344252085289,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t15509 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
def c15544 : Cut := ⟨15544,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f15544 : AnnotatedLeaf := [⟨⟨766332295654249,[0, 2, 12, 3, 7, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9577809929637042,[0, 2, 12, 1, 7, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4370669142612944,[0, 5, 12, 3, 4, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨57342782670023700,[0, 5, 1, 7, 10]⟩,.terminal⟩]
def t15544 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (2,0) .done .done) .done))
def c15696 : Cut := ⟨15696,[(0,4716158501352293),(127336279536511924,134410517288540364),(219301370312881648,226375608064910089),(19037877553598947,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,6799241983428195),(-2152720621883098,0)]⟩
def f15696 : AnnotatedLeaf := [⟨⟨602635529222512,[0, 2, 12, 9, 4, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨30991151108235059,[0, 2, 12, 3, 1, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37521588686259431,[0, 2, 12, 9, 4]⟩,.terminal⟩,⟨⟨2942218714210932,[0, 8, 3, 1, 4, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t15696 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (0,1) .done .done) .done))
def cuts : List Cut := [c13401,c15282,c15368,c15441,c15443,c15509,c15544,c15696]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f13401,t13401,c13401.box),(f15282,t15282,c15282.box),(f15368,t15368,c15368.box),(f15441,t15441,c15441.box),(f15443,t15443,c15443.box),(f15509,t15509,c15509.box),(f15544,t15544,c15544.box),(f15696,t15696,c15696.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check13401 : FifthStrict.CornerKernel.rawCheck f13401 t13401 c13401.box = true := check_of_batch batchCheckOK 0 rfl
theorem area13401 : StrictCut c13401 := physical c13401 f13401 t13401 check13401
theorem check15282 : FifthStrict.CornerKernel.rawCheck f15282 t15282 c15282.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15282 : StrictCut c15282 := physical c15282 f15282 t15282 check15282
theorem check15368 : FifthStrict.CornerKernel.rawCheck f15368 t15368 c15368.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15368 : StrictCut c15368 := physical c15368 f15368 t15368 check15368
theorem check15441 : FifthStrict.CornerKernel.rawCheck f15441 t15441 c15441.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15441 : StrictCut c15441 := physical c15441 f15441 t15441 check15441
theorem check15443 : FifthStrict.CornerKernel.rawCheck f15443 t15443 c15443.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15443 : StrictCut c15443 := physical c15443 f15443 t15443 check15443
theorem check15509 : FifthStrict.CornerKernel.rawCheck f15509 t15509 c15509.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15509 : StrictCut c15509 := physical c15509 f15509 t15509 check15509
theorem check15544 : FifthStrict.CornerKernel.rawCheck f15544 t15544 c15544.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15544 : StrictCut c15544 := physical c15544 f15544 t15544 check15544
theorem check15696 : FifthStrict.CornerKernel.rawCheck f15696 t15696 c15696.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15696 : StrictCut c15696 := physical c15696 f15696 t15696 check15696
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area13401
  · exact area15282
  · exact area15368
  · exact area15441
  · exact area15443
  · exact area15509
  · exact area15544
  · exact area15696
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0528
