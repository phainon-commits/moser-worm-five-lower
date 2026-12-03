import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree27897
def cn0 : Cut := ⟨27897,[(0,4716158501352293),(113187804032455044,127336279536511924),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨4008373684490373,[0, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨53011786191618399,[0, 2, 5, 10, 11, 6, 4, 7]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩,⟨⟨15037434161819162,[0, 8, 5, 10, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (1,0) .done (.branch (1,1) .done .done))))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨27897,[(0,4716158501352293),(113187804032455044,127336279536511924),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨16614221242824370,[0, 8, 10, 11, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3084168427470760,[0, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨40788930904481524,[0, 2, 5, 10, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11570273463151281,[0, 8, 5, 10, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨27897,[(0,4716158501352293),(113187804032455044,127336279536511924),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,12916323731298582),(0,10878787173485113),(8610882487532388,12916323731298582),(6799241983428195,8159090380113834),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 5 (5439393586742556) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (5439393586742556) splitn arean0 arean1
end FifthStrict.CloudFourTree27897
