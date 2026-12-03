import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35423
def cn00 : Cut := ⟨35423,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨35423,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨17937783849081909,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15528947263385142,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7189571305004202,[0, 2, 7, 1, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17193138222335764,[0, 2, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14208153398120916,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done .done))
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨35423,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 7 (-2719696793371279) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 7 (-2719696793371279) splitn0 arean00 arean01
def cn10 : Cut := ⟨35423,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨35423,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨162624334026002,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1744150532865937,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27979050795210957,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨41498318462234534,[0, 9, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨673449913590504,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done .done))
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨35423,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 7 (-2719696793371279) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 7 (-2719696793371279) splitn1 arean10 arean11
def cn : Cut := ⟨35423,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 3 (8159090380113834) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (8159090380113834) splitn arean0 arean1
end FifthStrict.CloudFourTree35423
