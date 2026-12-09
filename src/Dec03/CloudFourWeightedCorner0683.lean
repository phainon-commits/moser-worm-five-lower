import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0683
def c27524 : Cut := ⟨27524,[(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,0),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]⟩
def f27524 : AnnotatedLeaf := [⟨⟨29006139751667893,[0, 5, 6, 10, 1, 11, 4]⟩,(.cut 0 2 true (.side 5 true) .terminal (.cut 1 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1728591062799142,[0, 9, 2, 6, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal (.cut 1 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨41322863223460899,[0, 9, 2, 10, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t27524 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (2,0) (.branch (0,0) .done .done) .done) .done))
def c27532 : Cut := ⟨27532,[(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f27532 : AnnotatedLeaf := [⟨⟨5679903311159589,[0, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨34757808463249821,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨31619882263518525,[5, 10, 11, 7, 12, 0]⟩,.terminal⟩]
def t27532 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (1,3) .done (.branch (2,3) .done .done))) .done)
def c27551 : Cut := ⟨27551,[(57772941641565597,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f27551 : AnnotatedLeaf := [⟨⟨42864670236926081,[0, 2, 10, 1, 7]⟩,.terminal⟩,⟨⟨28388196984692449,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨804726816309404,[0, 8, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t27551 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (2,3) .done (.branch (0,1) .done .done)) .done) .done)
def c27705 : Cut := ⟨27705,[(63668139768255964,66026219018932111),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-12916323731298583,-11839963420357035),(-17678029156913310,-13598483966856393),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f27705 : AnnotatedLeaf := [⟨⟨3055025165907684,[4, 9, 2, 1, 11, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15173636599446078,[4, 7, 2, 10, 1, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨53828932272574173,[4, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t27705 : CornerProof.Search := (.branch (2,3) (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done) .done)
def c27723 : Cut := ⟨27723,[(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f27723 : AnnotatedLeaf := [⟨⟨43693572231920023,[4, 7, 2, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨24061108991158915,[2, 0, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4302912814848997,[7, 2, 8, 5, 10, 1, 4]⟩,.terminal⟩]
def t27723 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) .done (.branch (1,3) .done .done))) .done)
def c27895 : Cut := ⟨27895,[(0,9432317002704587),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,19037877553598947),(8610882487532388,10763603109415485),(0,5439393586742556),(1076360310941548,2152720621883097)]⟩
def f27895 : AnnotatedLeaf := [⟨⟨22157942768576394,[0, 9, 5, 3, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨21554173413111695,[0, 2, 10, 3, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28345477856239846,[0, 8, 5, 3, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t27895 : CornerProof.Search := (.branch (0,3) (.branch (0,0) (.branch (1,3) .done (.branch (1,0) .done .done)) .done) .done)
def c27949 : Cut := ⟨27949,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12302919050531914),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194)]⟩
def f27949 : AnnotatedLeaf := [⟨⟨10743910273368078,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29325482752433877,[0, 2, 10, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31988201012125980,[0, 8, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t27949 : CornerProof.Search := (.branch (1,1) (.branch (2,0) (.branch (0,3) (.branch (1,0) .done .done) .done) .done) .done)
def c28107 : Cut := ⟨28107,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f28107 : AnnotatedLeaf := [⟨⟨29620238448128881,[4, 9, 2, 1, 11, 8]⟩,(.rotate 2 .terminal)⟩,⟨⟨14166494020703828,[4, 0, 2, 7, 10, 1, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨28270861569095225,[2, 7, 1, 4, 9, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩]
def t28107 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (2,3) (.branch (0,0) .done .done) .done) .done))
def cuts : List Cut := [c27524,c27532,c27551,c27705,c27723,c27895,c27949,c28107]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27524,t27524,c27524.box),(f27532,t27532,c27532.box),(f27551,t27551,c27551.box),(f27705,t27705,c27705.box),(f27723,t27723,c27723.box),(f27895,t27895,c27895.box),(f27949,t27949,c27949.box),(f28107,t28107,c28107.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27524 : FifthStrict.CornerKernel.rawCheck f27524 t27524 c27524.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27524 : StrictCut c27524 := physical c27524 f27524 t27524 check27524
theorem check27532 : FifthStrict.CornerKernel.rawCheck f27532 t27532 c27532.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27532 : StrictCut c27532 := physical c27532 f27532 t27532 check27532
theorem check27551 : FifthStrict.CornerKernel.rawCheck f27551 t27551 c27551.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27551 : StrictCut c27551 := physical c27551 f27551 t27551 check27551
theorem check27705 : FifthStrict.CornerKernel.rawCheck f27705 t27705 c27705.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27705 : StrictCut c27705 := physical c27705 f27705 t27705 check27705
theorem check27723 : FifthStrict.CornerKernel.rawCheck f27723 t27723 c27723.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27723 : StrictCut c27723 := physical c27723 f27723 t27723 check27723
theorem check27895 : FifthStrict.CornerKernel.rawCheck f27895 t27895 c27895.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27895 : StrictCut c27895 := physical c27895 f27895 t27895 check27895
theorem check27949 : FifthStrict.CornerKernel.rawCheck f27949 t27949 c27949.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27949 : StrictCut c27949 := physical c27949 f27949 t27949 check27949
theorem check28107 : FifthStrict.CornerKernel.rawCheck f28107 t28107 c28107.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28107 : StrictCut c28107 := physical c28107 f28107 t28107 check28107
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27524
  · exact area27532
  · exact area27551
  · exact area27705
  · exact area27723
  · exact area27895
  · exact area27949
  · exact area28107
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0683
