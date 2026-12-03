import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14133
def cn00 : Cut := ⟨14133,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨14370212296206503,[0, 9, 2, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9537643955434200,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨33504552918598461,[0, 9, 7, 10, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14645184867688770,[7, 10, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := (.branch (0,0) (.branch (2,1) .done (.branch (2,0) .done (.branch (2,3) .done (.branch (1,1) (.branch (1,3) .done (.branch (1,0) (.branch (0,3) .done .done) .done)) .done)))) .done)
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨14133,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨8653876875994216,[0, 7, 10, 3, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6383911559024789,[0, 7, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9870641841264232,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11098011378533621,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨36051152383111076,[0, 9, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨14133,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 7 (2719696793371278) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 7 (2719696793371278) splitn0 arean00 arean01
def cn1 : Cut := ⟨14133,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨3552119810640289,[0, 7, 10, 3, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨603134456003631,[0, 9, 7, 10, 3, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8023740133661564,[0, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨756112800203746,[0, 7, 10, 3, 4]⟩,.terminal⟩,⟨⟨30925001948677865,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27153440535227856,[0, 9, 7, 3, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1044044353512982,[0, 2, 8, 11, 4]⟩,.terminal⟩]
def tn1 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (1,3) .done (.branch (2,0) (.branch (1,1) (.branch (2,1) .done .done) .done) (.branch (2,1) .done .done))) .done))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨14133,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 5 (8159090380113834) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (8159090380113834) splitn arean0 arean1
end FifthStrict.CloudFourTree14133
