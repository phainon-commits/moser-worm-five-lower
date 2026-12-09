import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0910
def c12462 : Cut := ⟨12462,[(0,4716158501352293),(367860363105478894,382008838609535774),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(591296690339892,8610882487532388),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f12462 : AnnotatedLeaf := [⟨⟨40600863682519076,[0, 6, 12, 1, 4, 10]⟩,(.rotate 3 .terminal)⟩,⟨⟨31456730355408859,[0, 2, 12, 1, 8, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t12462 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (2,0) .done (.branch (0,3) (.branch (2,1) (.branch (1,1) .done .done) .done) .done))))
def c12593 : Cut := ⟨12593,[(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]⟩
def f12593 : AnnotatedLeaf := [⟨⟨21630972685067694,[11, 0, 2, 3, 12, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨50426621352860241,[11, 0, 2, 5, 12, 1, 9, 4, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12593 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done (.branch (0,1) .done (.branch (0,0) (.branch (2,1) (.branch (1,1) .done .done) .done) .done))))
def c12754 : Cut := ⟨12754,[(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-17678029156913310,-16318180760227671),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]⟩
def f12754 : AnnotatedLeaf := [⟨⟨29361555720757986,[2, 7, 10, 1, 4, 9, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42696038317169949,[4, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t12754 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) (.branch (1,3) .done (.branch (2,0) .done (.branch (2,1) .done .done))) .done)) .done)
def c13252 : Cut := ⟨13252,[(14148475504056880,15327515129394953),(141484755040568805,155633230544625685),(10611356628042660,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]⟩
def f13252 : AnnotatedLeaf := [⟨⟨32396573303047505,[2, 1, 11, 6, 7, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨39661020734880430,[8, 1, 11, 4, 7, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t13252 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (2,3) (.branch (2,1) (.branch (1,3) (.branch (1,1) .done .done) .done) .done) .done) .done))
def c13343 : Cut := ⟨13343,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,0),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f13343 : AnnotatedLeaf := [⟨⟨33515968498818732,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨38541625539109203,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t13343 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) .done (.branch (2,0) (.branch (1,1) .done (.branch (1,3) .done (.branch (2,3) .done .done))) .done)))
def c15245 : Cut := ⟨15245,[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,14148475504056880),(0,5439393586742556),(-3767261088295421,-3229080932824647),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15245 : AnnotatedLeaf := [⟨⟨50213290089909748,[2, 1, 5, 0, 6]⟩,.terminal⟩,⟨⟨21844303948018187,[0, 6, 7, 1, 4]⟩,.terminal⟩]
def t15245 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done (.branch (0,1) .done (.branch (1,2) (.branch (1,1) .done .done) .done))) .done))
def c15612 : Cut := ⟨15612,[(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]⟩
def f15612 : AnnotatedLeaf := [⟨⟨47808697047983469,[4, 7, 0, 9, 8, 5, 10, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨24248896989944466,[4, 7, 0, 9, 2, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩]
def t15612 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (2,1) .done (.branch (0,0) (.branch (0,1) (.branch (1,1) .done .done) .done) .done)) .done))
def c15759 : Cut := ⟨15759,[(66026219018932111,70742377520284405),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f15759 : AnnotatedLeaf := [⟨⟨71854248084013655,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨203345953914280,[0, 9, 2, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t15759 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done (.branch (1,3) .done (.branch (0,3) (.branch (2,3) .done .done) .done)))) .done)
def cuts : List Cut := [c12462,c12593,c12754,c13252,c13343,c15245,c15612,c15759]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12462,t12462,c12462.box),(f12593,t12593,c12593.box),(f12754,t12754,c12754.box),(f13252,t13252,c13252.box),(f13343,t13343,c13343.box),(f15245,t15245,c15245.box),(f15612,t15612,c15612.box),(f15759,t15759,c15759.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12462 : FifthStrict.CornerKernel.rawCheck f12462 t12462 c12462.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12462 : StrictCut c12462 := physical c12462 f12462 t12462 check12462
theorem check12593 : FifthStrict.CornerKernel.rawCheck f12593 t12593 c12593.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12593 : StrictCut c12593 := physical c12593 f12593 t12593 check12593
theorem check12754 : FifthStrict.CornerKernel.rawCheck f12754 t12754 c12754.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12754 : StrictCut c12754 := physical c12754 f12754 t12754 check12754
theorem check13252 : FifthStrict.CornerKernel.rawCheck f13252 t13252 c13252.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13252 : StrictCut c13252 := physical c13252 f13252 t13252 check13252
theorem check13343 : FifthStrict.CornerKernel.rawCheck f13343 t13343 c13343.box = true := check_of_batch batchCheckOK 4 rfl
theorem area13343 : StrictCut c13343 := physical c13343 f13343 t13343 check13343
theorem check15245 : FifthStrict.CornerKernel.rawCheck f15245 t15245 c15245.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15245 : StrictCut c15245 := physical c15245 f15245 t15245 check15245
theorem check15612 : FifthStrict.CornerKernel.rawCheck f15612 t15612 c15612.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15612 : StrictCut c15612 := physical c15612 f15612 t15612 check15612
theorem check15759 : FifthStrict.CornerKernel.rawCheck f15759 t15759 c15759.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15759 : StrictCut c15759 := physical c15759 f15759 t15759 check15759
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12462
  · exact area12593
  · exact area12754
  · exact area13252
  · exact area13343
  · exact area15245
  · exact area15612
  · exact area15759
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0910
