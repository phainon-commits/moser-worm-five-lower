import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35448
def cn0 : Cut := ⟨35448,[(56593902016227524,61310060517579817),(307729342213237151,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨7643769639304234,[0, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15320400856171951,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5200985133346346,[0, 6, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1358575248443955,[0, 7, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26377676430528544,[0, 9, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16156186730132904,[0, 9, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨35448,[(56593902016227524,61310060517579817),(307729342213237151,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨32314111529179223,[0, 7, 10, 11, 4]⟩,.terminal⟩,⟨⟨31034786232823073,[0, 2, 10, 11, 5]⟩,.terminal⟩,⟨⟨8708696275925639,[0, 2, 10, 1, 5]⟩,.terminal⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨35448,[(56593902016227524,61310060517579817),(307729342213237151,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 7 (2719696793371278) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (2719696793371278) splitn arean0 arean1
end FifthStrict.CloudFourTree35448
