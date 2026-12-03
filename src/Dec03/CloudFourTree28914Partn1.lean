import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree28914
def cn1 : Cut := ⟨28914,[(14148475504056880,18864634005409174),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,15791405880741219),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨26554954992463814,[0, 5, 10, 1, 11, 7, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22011963068242844,[0, 1, 4, 8]⟩,.terminal⟩,⟨⟨194564438849501,[0, 5, 6, 10, 1, 11, 7, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12912105827119466,[0, 1, 7, 4, 8]⟩,.terminal⟩,⟨⟨10384005711252308,[0, 5, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (0,1) (.branch (1,3) (.branch (2,0) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
end FifthStrict.CloudFourTree28914
