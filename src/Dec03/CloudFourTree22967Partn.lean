import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22967
def cn00 : Cut := ⟨22967,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(1610453359678491,5439393586742556),(-6716060318166678,-4305441243766195),(-2719696793371279,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨72057594037927936,[5, 0, 9, 7, 10, 1]⟩,.terminal⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn010 : Cut := ⟨22967,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(1610453359678491,5439393586742556),(-6716060318166678,-4305441243766195),(-2719696793371279,0),(-8072702332061615,-7803612254326228),(0,2719696793371278),(-2152720621883098,0)]⟩
def fn010 : AnnotatedLeaf := [⟨⟨22553955259885577,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18395476200435644,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10146658615923198,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 4 7 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9734740104898980,[0, 6, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5988179556474233,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4884723120648618,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨353861179661686,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def tn010 : CornerProof.Search := .done
theorem checkn010 : CornerKernel.rawCheck fn010 tn010 cn010.box = true := by decide +kernel
theorem arean010 : StrictCut cn010 := physical cn010 fn010 tn010 checkn010
def cn011 : Cut := ⟨22967,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(1610453359678491,5439393586742556),(-6716060318166678,-4305441243766195),(-2719696793371279,0),(-7803612254326228,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def fn011 : AnnotatedLeaf := [⟨⟨35561831316514227,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17407761963780030,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7199284065135271,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5367160125730072,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3591635430905365,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 4 7 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2929921135862971,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn011 : CornerProof.Search := .done
theorem checkn011 : CornerKernel.rawCheck fn011 tn011 cn011.box = true := by decide +kernel
theorem arean011 : StrictCut cn011 := physical cn011 fn011 tn011 checkn011
def cn01 : Cut := ⟨22967,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(1610453359678491,5439393586742556),(-6716060318166678,-4305441243766195),(-2719696793371279,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
theorem splitn01 : WormCoverage.split cn01.box 6 (-7803612254326228) = some (cn010.box,cn011.box) := by decide +kernel
theorem arean01 : StrictCut cn01 :=
  CloudFourSplit.join cn01 cn010 cn011 6 (-7803612254326228) splitn01 arean010 arean011
def cn0 : Cut := ⟨22967,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(1610453359678491,5439393586742556),(-6716060318166678,-4305441243766195),(-2719696793371279,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 8 (-2152720621883098) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 8 (-2152720621883098) splitn0 arean00 arean01
def cn1 : Cut := ⟨22967,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(1610453359678491,5439393586742556),(-6716060318166678,-4305441243766195),(-2719696793371279,0),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 1, 5]⟩,.terminal⟩]
def tn1 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) .done (.branch (2,3) .done .done)))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨22967,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(1610453359678491,5439393586742556),(-6716060318166678,-4305441243766195),(-2719696793371279,0),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 7 (2719696793371278) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (2719696793371278) splitn arean0 arean1
end FifthStrict.CloudFourTree22967
