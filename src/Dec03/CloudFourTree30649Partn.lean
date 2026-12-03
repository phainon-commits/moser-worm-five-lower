import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree30649
def cn0 : Cut := ⟨30649,[(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-13598483966856392),(-2152720621883098,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨2854895070357722,[0, 8, 1, 11, 4, 12]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9555736176145243,[0, 2, 3, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨4038420804246764,[2, 5, 1, 6, 4, 0]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5361338422980069,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19307942354408886,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4987338397048170,[0, 8, 10, 1, 4]⟩,.terminal⟩,⟨⟨4466455378795824,[2, 1, 6, 4, 7, 9]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21485467433945253,[8, 1, 6, 4, 7, 9]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (2,1) .done .done)) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨30649,[(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-13598483966856392,-5439393586742557),(-2152720621883098,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨2854895070357722,[0, 8, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9555736176145243,[0, 2, 3, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨4038420804246764,[2, 5, 1, 6, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨5361338422980069,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19307942354408886,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4987338397048170,[0, 8, 10, 1, 4]⟩,.terminal⟩,⟨⟨4466455378795824,[2, 1, 6, 4, 7, 9]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21485467433945253,[8, 1, 6, 4, 7, 9]⟩,.terminal⟩]
def tn1 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (2,1) .done .done)) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨30649,[(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-5439393586742557),(-2152720621883098,0),(-5439393586742557,0),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-13598483966856392) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-13598483966856392) splitn arean0 arean1
end FifthStrict.CloudFourTree30649
