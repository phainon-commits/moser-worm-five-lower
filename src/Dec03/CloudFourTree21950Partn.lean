import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21950
def cn00 : Cut := ⟨21950,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨4670821596184088,[0, 9, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16266344616747011,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3559996858590139,[0, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9996442150663467,[0, 9, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7951643628522856,[0, 7, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9209733551916029,[0, 9, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20402611635304343,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨21950,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨10797994974070689,[7, 10, 1, 3, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨5066985673350925,[0, 2, 10, 11, 5]⟩,.terminal⟩,⟨⟨6319604695974362,[0, 7, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨49873008694531957,[0, 7, 10, 11, 5]⟩,.terminal⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨21950,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 7 (2719696793371278) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 7 (2719696793371278) splitn0 arean00 arean01
def cn10 : Cut := ⟨21950,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨4670821596184088,[0, 9, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16266344616747011,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3559996858590139,[0, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9996442150663467,[0, 9, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7951643628522856,[0, 7, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9209733551916029,[0, 9, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20402611635304343,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨21950,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨10797994974070689,[7, 10, 1, 3, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨5066985673350925,[0, 2, 10, 11, 5]⟩,.terminal⟩,⟨⟨6319604695974362,[0, 7, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨49873008694531957,[0, 7, 10, 11, 5]⟩,.terminal⟩]
def tn11 : CornerProof.Search := (.branch (2,0) (.branch (0,1) .done .done) .done)
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨21950,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 7 (2719696793371278) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 7 (2719696793371278) splitn1 arean10 arean11
def cn : Cut := ⟨21950,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 5 (2719696793371278) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (2719696793371278) splitn arean0 arean1
end FifthStrict.CloudFourTree21950
