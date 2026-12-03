import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree20025
def cn1 : Cut := ⟨20025,[(61310060517579817,66026219018932111),(84890853024341283,113187804032455044),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4478698324310839,-346514161089289),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨3204118239898986,[0, 2, 5, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨14630956966261750,[0, 8, 2, 5, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11998490859814906,[0, 2, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14547568819881128,[0, 8, 2, 5, 11, 7]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20967733929980851,[0, 9, 2, 5, 1, 3, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6708725222090311,[0, 8, 2, 10, 1, 3, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
end FifthStrict.CloudFourTree20025
