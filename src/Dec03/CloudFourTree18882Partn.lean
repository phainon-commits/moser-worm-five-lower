import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree18882
def cn0 : Cut := ⟨18882,[(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,13598483966856391),(12916323731298582,16349484020229627),(5439393586742556,8159090380113834),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 10, 3, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (1,1) (.branch (2,0) (.branch (1,3) .done .done) .done) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨18882,[(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(13598483966856391,16318180760227669),(12916323731298582,16349484020229627),(5439393586742556,8159090380113834),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨24324103933187416,[0, 9, 6, 1, 11, 8]⟩,(.rotate 5 .terminal)⟩,⟨⟨17822050562030524,[0, 2, 6, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18391392528446159,[0, 6, 10, 11, 4]⟩,.terminal⟩,⟨⟨11520047014263836,[0, 2, 6, 10, 3, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,0) (.branch (1,3) (.branch (0,3) (.branch (1,1) (.branch (1,0) .done (.branch (2,1) .done .done)) .done) .done) .done) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨18882,[(4716158501352293,9432317002704587),(382008838609535774,389083076361564214),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,16349484020229627),(5439393586742556,8159090380113834),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 5 (13598483966856391) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (13598483966856391) splitn arean0 arean1
end FifthStrict.CloudFourTree18882
