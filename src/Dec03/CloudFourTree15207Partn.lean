import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15207
def cn000 : Cut := ⟨15207,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def fn000 : AnnotatedLeaf := [⟨⟨11984078248144919,[0, 6, 2, 10, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨2978925429074604,[0, 6, 2, 7, 10, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨24408986481927402,[0, 6, 2, 7, 10, 11, 5]⟩,.terminal⟩,⟨⟨22379898100554128,[0, 6, 2, 7, 10, 1, 3, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10305705778226880,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩]
def tn000 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done (.branch (1,1) .done .done))) .done)
theorem checkn000 : CornerKernel.rawCheck fn000 tn000 cn000.box = true := by decide +kernel
theorem arean000 : StrictCut cn000 := physical cn000 fn000 tn000 checkn000
def cn0010 : Cut := ⟨15207,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def fn0010 : AnnotatedLeaf := [⟨⟨8649926886211912,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8326828561204286,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6768226406602209,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨47956150256146981,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨356461927762545,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn0010 : CornerProof.Search := .done
theorem checkn0010 : CornerKernel.rawCheck fn0010 tn0010 cn0010.box = true := by decide +kernel
theorem arean0010 : StrictCut cn0010 := physical cn0010 fn0010 tn0010 checkn0010
def cn0011 : Cut := ⟨15207,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def fn0011 : AnnotatedLeaf := [⟨⟨5002426536663772,[0, 6, 2, 10, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨30788032279857186,[0, 6, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨14908821626707367,[0, 9, 6, 2, 7, 10, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨21358313594699609,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def tn0011 : CornerProof.Search := .done
theorem checkn0011 : CornerKernel.rawCheck fn0011 tn0011 cn0011.box = true := by decide +kernel
theorem arean0011 : StrictCut cn0011 := physical cn0011 fn0011 tn0011 checkn0011
def cn001 : Cut := ⟨15207,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
theorem splitn001 : WormCoverage.split cn001.box 7 (4079545190056917) = some (cn0010.box,cn0011.box) := by decide +kernel
theorem arean001 : StrictCut cn001 :=
  CloudFourSplit.join cn001 cn0010 cn0011 7 (4079545190056917) splitn001 arean0010 arean0011
def cn00 : Cut := ⟨15207,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
theorem splitn00 : WormCoverage.split cn00.box 5 (1359848396685639) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 5 (1359848396685639) splitn00 arean000 arean001
def cn01 : Cut := ⟨15207,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨5698833999714760,[0, 9, 6, 2, 7, 10, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨298728302911909,[0, 6, 2, 7, 10, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24464859147710877,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1655504415989350,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨31496725130346077,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8442943041254960,[0, 9, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn01 : CornerProof.Search := (.branch (2,0) (.branch (1,0) (.branch (1,3) (.branch (2,1) .done .done) .done) (.branch (1,3) (.branch (0,3) .done (.branch (2,3) .done (.branch (1,1) .done .done))) (.branch (0,0) (.branch (0,3) .done .done) .done))) .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨15207,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
theorem splitn0 : WormCoverage.split cn0.box 3 (6799241983428195) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 3 (6799241983428195) splitn0 arean00 arean01
def cn1 : Cut := ⟨15207,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨15207,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
theorem splitn : WormCoverage.split cn.box 2 (10611356628042660) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (10611356628042660) splitn arean0 arean1
end FifthStrict.CloudFourTree15207
